// SPDX-FileCopyrightText: 2026 Jeremy Chen
// SPDX-License-Identifier: Apache-2.0

use crate::checker::cache::memo;
use crate::checker::env::Declar;
use crate::checker::tc::TypeChecker;
use crate::checker::value::{
    Closure, Codomain, ConstKind, E, Fibre, RigidHead, Spine, Type, V, VT, Value,
};
use crate::outcome::{ensure, reject};
use crate::term::expr::{Expr, NEAR_VARS, SPINE, SpineArgs, under_binder, var_mask};
use crate::term::id::{ExprId, LevelId, LevelsId, NameId, ZERO};

mod environment;
mod reduction;
mod substitution;
mod whnf_cache;

pub(super) use substitution::Substitution;

#[derive(Clone, Copy)]
pub(crate) enum Evaluation {
    Term(V),
    Value(V),
    Deferred,
    Reduced(V),
}

pub(super) enum Projection {
    Expr(E, ExprId),
    Value(V),
}

impl Type {
    #[inline]
    pub(super) fn force(self, tc: &mut TypeChecker<'_, '_>, depth: u32) -> V {
        match self {
            Self::Known(ty) => ty,
            Self::Delayed(env, e) => tc.eval(depth, env, e),
        }
    }

    #[inline]
    pub(super) fn binder(self, tc: &mut TypeChecker<'_, '_>, depth: u32) -> (Self, Codomain) {
        if let Self::Delayed(env, e) = self
            && let Expr::Pi { binder_type, body } = tc.ctx.ex(e)
        {
            let domain = Self::Delayed(env, binder_type);
            return (domain, Codomain::Eval(Closure { env, body }));
        }
        let ty = self.force(tc, depth);
        let (domain, body) = tc.pi(depth, ty);
        (Self::Known(domain), body)
    }
}

impl TypeChecker<'_, '_> {
    #[inline(always)]
    pub(crate) fn eval(&mut self, depth: u32, env: E, e: ExprId) -> V {
        self.eval_typed(depth, env, e, None)
    }

    #[inline]
    pub(super) fn eval_typed(&mut self, depth: u32, env: E, e: ExprId, ty: Option<V>) -> V {
        let node = *self.ctx.stored(e);
        match node.expr {
            Expr::Var { dbj_idx } => {
                return self
                    .vals()
                    .env_lookup(env, dbj_idx)
                    .expect("eval: loose bvar");
            }
            Expr::Const { name, levels } => {
                return self.eval_const(env, e, name, levels);
            }
            Expr::Lambda { binder_type, body } => {
                let env = self.prune_env(env, node.mask);
                return self.vals_mut().mk_lam(binder_type, Closure { env, body });
            }
            Expr::App { .. } | Expr::Let { .. } | Expr::Proj { .. }
                if let Some(domain) = ty
                    && self.fibre(depth, domain) == Some(Fibre::Proof) =>
            {
                let env = self.prune_env(env, node.mask);
                return self.vals_mut().mk_proof(domain, env, e);
            }
            _ => {}
        }
        let key = (self.cache_env(env, node.mask), e);
        match memo!(
            self.tc_cache.eval_cache,
            key,
            Evaluation::Value(self.eval_no_cache(depth, env, e, node.expr, ty))
        ) {
            Evaluation::Term(v) | Evaluation::Value(v) | Evaluation::Reduced(v) => v,
            Evaluation::Deferred => {
                let v = self.eval_no_cache(depth, env, e, node.expr, ty);
                self.tc_cache.eval_cache.insert(key, Evaluation::Reduced(v));
                v
            }
        }
    }

    pub(crate) fn representative(&mut self, depth: u32, mut v: V) -> V {
        if self.vals().kind(v) != VT::Proof {
            return v;
        }
        while let Value::Proof { env, term, .. } = self.val(v) {
            v = if let Some(r) = self.vals().step(v) {
                r
            } else {
                let r = self.eval(depth, env, term);
                self.vals_mut().set_step(v, r);
                r
            };
        }
        v
    }

    #[inline(never)]
    fn eval_no_cache(&mut self, depth: u32, env: E, e: ExprId, first: Expr, ty: Option<V>) -> V {
        match first {
            Expr::Var { .. } | Expr::Const { .. } | Expr::Lambda { .. } => unreachable!(),
            Expr::Sort { level } => {
                let level = match self.vals().env_lsub(env) {
                    Some(ls) => {
                        let ls = self.vals().lsub(ls);
                        self.ctx.subst_level(level, ls.ks, ls.vs)
                    }
                    None => level,
                };
                let level = self.ctx.simplify(level);
                self.mk_sort_hc(level)
            }
            Expr::App {
                fun,
                arg,
                head,
                right_depth,
                ..
            } => self.eval_app(depth, env, e, fun, arg, head, right_depth, ty),
            Expr::Pi { binder_type, body } => {
                let dom = self.eval(depth, env, binder_type);
                let mask = under_binder(self.ctx.mask(body), self.ctx.loose(body));
                let ce = self.prune_env(env, mask);
                self.vals_mut().mk_pi(dom, Closure { env: ce, body })
            }
            Expr::Let { .. } => {
                let mut env = env;
                let mut cursor = e;
                while let Expr::Let { val, body, .. } = self.ctx.ex(cursor) {
                    env = self.bind_argument(depth, env, body, env, val, None);
                    cursor = body;
                }
                self.eval(depth, env, cursor)
            }
            Expr::Proj {
                ty_name,
                idx,
                structure,
            } => {
                let vs = self.eval(depth, env, structure);
                self.do_proj(depth, ty_name, idx, vs)
            }
            Expr::NatLit { lit } => self.mk_natlit_hc(lit),
            Expr::StringLit { lit } => self.mk_head_hc(RigidHead::StrLit(lit)),
            Expr::ByteArrayLit { lit } => self.mk_head_hc(RigidHead::ByteArrayLit(lit)),
        }
    }

    fn eval_app(
        &mut self,
        depth: u32,
        env: E,
        e: ExprId,
        fun: ExprId,
        arg: ExprId,
        head: ExprId,
        right_depth: u8,
        ty: Option<V>,
    ) -> V {
        if usize::from(right_depth) > SPINE {
            let mut functions = SpineArgs::new();
            let mut cursor = e;
            while let Expr::App { fun, arg, .. } = self.ctx.ex(cursor) {
                functions.push(fun);
                cursor = arg;
            }
            let mut value = self.eval(depth, env, cursor);
            for run in functions.chunk_by(|a, b| a == b).rev() {
                let f = self.eval(depth, env, run[0]);
                value = self.apply_repeated(depth, f, run.len(), value);
            }
            return value;
        }
        let f = self.eval(depth, env, head);
        if !self.vals().is_inert_neutral(f) {
            let (_, args) = self.ctx.peel_apps(e, false);
            return self.eval_spine(depth, env, f, &args);
        }
        let last = self.eval(depth, env, arg);
        let mut rest;
        let args = if fun == head {
            std::slice::from_ref(&last)
        } else {
            rest = smallvec::SmallVec::<[V; SPINE]>::new();
            rest.push(last);
            let mut cursor = fun;
            while let Expr::App { fun, arg, .. } = self.ctx.ex(cursor) {
                rest.push(self.eval(depth, env, arg));
                cursor = fun;
            }
            rest.reverse();
            rest.as_slice()
        };
        if let Value::Rigid {
            head: RigidHead::Const(ConstKind::Recursor, name, levels),
            spine,
        } = self.val(f)
            && self.vals().is_head(spine)
            && let Some(rec) = self.env.get_recursor(name)
            && let Some(&major) = args.get(rec.major_idx())
            && matches!(
                self.val(major),
                Value::Rigid {
                    head: RigidHead::Const(ConstKind::Ctor, ..)
                        | RigidHead::StrLit(_)
                        | RigidHead::ByteArrayLit(_),
                    ..
                } | Value::NatLit { .. }
            )
            && let Some(r) = self.fire_recursor(depth, rec, levels, args, major)
        {
            return r;
        }
        let v = self.vals_mut().apply_args(f, args);
        if let Some(ty) = ty
            && self.vals().kind(f) != VT::Const(ConstKind::Recursor)
            && self.vals().ty(v).is_none()
        {
            self.vals_mut().set_ty(v, Type::Known(ty));
        }
        v
    }

    fn apply_repeated(&mut self, depth: u32, f: V, count: usize, mut value: V) -> V {
        if self.vals().is_inert_neutral(f) {
            for _ in 0..count {
                value = self.vals_mut().apply_args(f, &[value]);
            }
        } else {
            for _ in 0..count {
                value = self.apply(depth, f, value);
            }
        }
        value
    }

    pub(super) fn bind_argument(
        &mut self,
        depth: u32,
        body_env: E,
        body: ExprId,
        arg_env: E,
        arg: ExprId,
        domain: Option<V>,
    ) -> E {
        self.bind_with(body_env, body, |tc| {
            tc.eval_typed(depth, arg_env, arg, domain)
        })
    }

    fn bind_with(&mut self, body_env: E, body: ExprId, value: impl FnOnce(&mut Self) -> V) -> E {
        let mask = self.ctx.mask(body);
        let parent = if mask <= 1 {
            let base = self.lsub_base(self.vals().env_lsub(body_env));
            if mask == 0 {
                return base;
            }
            base
        } else {
            body_env
        };
        if mask & 1 == 0 {
            let ignored = self.placeholder();
            return self.env_extend(parent, ignored);
        }
        let value = value(self);
        self.env_extend(parent, value)
    }

    pub(crate) fn placeholder(&mut self) -> V {
        if let Some(v) = self.tc_cache.placeholder {
            return v;
        }
        let v = self.mk_sort_hc(ZERO);
        self.tc_cache.placeholder = Some(v);
        v
    }

    fn eval_spine(&mut self, depth: u32, env: E, mut f: V, rev_args: &[ExprId]) -> V {
        let mut i = rev_args.len();
        while i > 0 {
            if self.vals().is_neutral(f) {
                let mut args = smallvec::SmallVec::<[V; SPINE]>::with_capacity(i);
                for &arg in rev_args[..i].iter().rev() {
                    args.push(self.eval(depth, env, arg));
                }
                return self.apply_many(depth, f, &args);
            }
            if let Value::Lam { body: clo, .. } = self.val(f) {
                let mut benv = clo.env;
                let mut body = clo.body;
                loop {
                    i -= 1;
                    benv = self.bind_argument(depth, benv, body, env, rev_args[i], None);
                    match self.ctx.ex(body) {
                        Expr::Lambda { body: inner, .. } if i > 0 => body = inner,
                        _ => break,
                    }
                }
                f = self.eval(depth, benv, body);
            } else {
                i -= 1;
                let a = self.eval(depth, env, rev_args[i]);
                f = self.apply(depth, f, a);
            }
        }
        f
    }

    fn declar_val(&mut self, name: NameId) -> Option<(LevelsId, ExprId)> {
        self.env.get_declar_val(name)
    }

    pub(super) fn eval_const(&mut self, env: E, e: ExprId, name: NameId, levels: LevelsId) -> V {
        let sub = self
            .vals()
            .env_lsub(env)
            .filter(|_| !self.ctx.levels(levels).is_empty());
        let key = (e, sub.map_or(0, |ls| ls.raw() + 1));
        memo!(self.tc_cache.const_head_value_cache, key, {
            let levels = match sub {
                Some(ls) => {
                    let ls = self.vals().lsub(ls);
                    self.ctx.subst_levels(levels, ls.ks, ls.vs)
                }
                None => levels,
            };
            let kind = match self.env.get_declar(name) {
                Some(Declar::Theorem { .. })
                    if self.ctx.export_file.format
                        == crate::checker::context::ExportFormat::V32 =>
                {
                    Some(ConstKind::Axiom)
                }
                Some(Declar::Definition { .. } | Declar::Theorem { .. }) => None,
                Some(Declar::Constructor(_)) => Some(ConstKind::Ctor),
                Some(Declar::Recursor(_)) => Some(ConstKind::Recursor),
                Some(Declar::Quot { .. }) => Some(ConstKind::Quot),
                Some(Declar::Inductive(_)) => Some(ConstKind::Inductive),
                Some(Declar::Axiom { .. } | Declar::Opaque { .. }) | None => Some(ConstKind::Axiom),
            };
            match kind {
                Some(k) => self.mk_head_hc(RigidHead::Const(k, name, levels)),
                None => self.mk_unfold_head(name, levels),
            }
        })
    }

    pub(crate) fn const_head_type(&mut self, name: NameId, levels: LevelsId) -> V {
        memo!(self.tc_cache.const_head_type_cache, (name, levels), {
            let Some(d) = self.env.get_declar(name) else {
                reject!("const_head_type: unknown const {}", self.ctx.display(name))
            };
            let info = *d.info();
            ensure!(
                self.ctx.levels(info.uparams).len() == self.ctx.levels(levels).len(),
                "wrong number of universe levels for {}",
                self.ctx.display(name)
            );
            self.eval_inst(info.ty, info.uparams, levels)
        })
    }

    pub(crate) fn lam_domain(&mut self, depth: u32, v: V) -> V {
        match self.val(v) {
            Value::Lam { binder_type, body } => {
                if let Some(d) = self.vals().step(v) {
                    return d;
                }
                let d = self.eval(depth, body.env, binder_type);
                self.vals_mut().set_step(v, d);
                d
            }
            Value::Pi { domain, .. } => domain,
            _ => panic!("lam_domain: not a Lam/Pi"),
        }
    }

    pub(crate) fn apply(&mut self, depth: u32, f: V, a: V) -> V {
        match self.val(f) {
            Value::Proof { .. } => {
                let fun = self.representative(depth, f);
                self.apply(depth, fun, a)
            }
            Value::Lam { body, .. } => self.apply_closure(depth, body, a),
            Value::Rigid {
                head: RigidHead::Const(ConstKind::Ctor, name, _),
                ..
            } if self.nat_extension
                && Some(name) == self.ctx.export_file.name_cache.nat_succ
                && self.vals().is_head(f)
                && let Some(n) = self.value_to_bignum_at(depth, a, false)
                && let Some(p) = self.ctx.alloc_bignum(n + 1u8) =>
            {
                self.mk_natlit_hc(p)
            }
            Value::Rigid { .. } | Value::Unfold { .. } => self.vals_mut().apply_args(f, &[a]),
            _ => reject!("apply: ill-typed application"),
        }
    }

    pub(crate) fn apply_many(&mut self, depth: u32, f0: V, args: &[V]) -> V {
        let mut f = f0;
        let mut i = 0usize;
        while i < args.len() {
            let Value::Lam { body: clo, .. } = self.val(f) else {
                if self.vals().is_inert_neutral(f) {
                    return self.vals_mut().apply_args(f, &args[i..]);
                }
                f = self.apply(depth, f, args[i]);
                i += 1;
                continue;
            };
            let mut env = self.env_extend(clo.env, args[i]);
            let mut body = clo.body;
            i += 1;
            while i < args.len() {
                let Expr::Lambda { body: inner, .. } = self.ctx.ex(body) else {
                    break;
                };
                env = self.env_extend(env, args[i]);
                body = inner;
                i += 1;
            }
            f = self.eval(depth, env, body);
        }
        f
    }

    pub(crate) fn apply_closure(&mut self, depth: u32, clo: Closure, v: V) -> V {
        let env = self.env_extend(clo.env, v);
        self.eval(depth, env, clo.body)
    }

    #[inline]
    pub(super) fn instantiate(&mut self, depth: u32, body: Codomain, arg: V) -> Type {
        match body {
            Codomain::Eval(clo) => {
                Type::Delayed(self.bind_with(clo.env, clo.body, |_| arg), clo.body)
            }
            Codomain::Abstract { local, ty } if ty < local => Type::Known(ty),
            Codomain::Abstract { local, ty } => {
                let mut subst = Substitution::new(local, arg);
                Type::Known(self.replace(depth, ty, &mut subst))
            }
        }
    }

    pub(crate) fn apply_codomain(&mut self, depth: u32, body: Codomain, arg: V) -> V {
        self.instantiate(depth, body, arg).force(self, depth)
    }

    pub(super) fn ignores_argument(&self, body: Codomain) -> bool {
        match body {
            Codomain::Eval(clo) => self.ctx.ignores_binder(clo.body),
            Codomain::Abstract { local, ty } => ty < local,
        }
    }

    fn codomain_level(&mut self, mut depth: u32, mut ty: V) -> Option<LevelId> {
        while let Value::Pi { domain, body } = self.val(ty) {
            let x = self.mk_bvar_hc(depth, domain);
            depth += 1;
            ty = self.apply_codomain(depth, body, x);
        }
        self.level_of_type(depth, ty)
    }

    fn fibre(&mut self, depth: u32, ty: V) -> Option<Fibre> {
        if let Some(fibre) = self.vals().fibre(ty) {
            return Some(fibre);
        }
        let fibre = if self.vals().kind(ty) == VT::Sort {
            Fibre::Data
        } else {
            let level = self.codomain_level(depth, ty)?;
            self.ctx.fibre(level)
        };
        self.vals_mut().set_fibre(ty, fibre);
        Some(fibre)
    }

    pub(crate) fn is_prop_type(&mut self, depth: u32, ty: V) -> bool {
        self.fibre(depth, ty)
            .unwrap_or_else(|| reject!("expected a sort"))
            == Fibre::Proof
    }

    pub(super) fn pi(&mut self, depth: u32, ty: V) -> (V, Codomain) {
        let Value::Pi { domain, body } = self.force_all_val(depth, ty) else {
            reject!("expected a pi type")
        };
        (domain, body)
    }

    pub(super) fn argument_fibre(
        &mut self,
        depth: u32,
        f: V,
        prefix: std::ops::Range<usize>,
        cursor: &mut Option<(usize, Type)>,
    ) -> Fibre {
        let key = self
            .vals()
            .constant_head(f)
            .filter(|_| self.ordered_declaration)
            .map(|(n, ls)| (n, ls, u32::try_from(prefix.len()).unwrap()));
        if let Some(fibre) = key.and_then(|k| self.tc_cache.binder_fibre.get(&k)) {
            return fibre;
        }
        let first = prefix.is_empty() && self.vals().is_head(f);
        let ty = self.applied_type(depth, f, prefix.clone(), *cursor);
        *cursor = Some((prefix.end, ty));
        let (domain, _) = ty.binder(self, depth);
        let ty = domain.force(self, depth);
        let fibre = self
            .fibre(depth, ty)
            .unwrap_or_else(|| reject!("expected a sort"));
        if let Some(key) = key
            && (first || matches!(domain, Type::Delayed(..)))
        {
            self.tc_cache.binder_fibre.insert(key, fibre);
        }
        fibre
    }

    pub(super) fn constructor_fields(
        &mut self,
        depth: u32,
        ctor: NameId,
        levels: LevelsId,
        params: &[V],
    ) -> Type {
        let mut ty = Type::Known(self.const_head_type(ctor, levels));
        for &arg in params {
            let (_, body) = ty.binder(self, depth);
            ty = self.instantiate(depth, body, arg);
        }
        ty
    }

    fn projection_dependencies(&self, mut e: ExprId, remaining: u16, check_prop: bool) -> u64 {
        if remaining > NEAR_VARS {
            return u64::MAX;
        }
        let mut needed = 0;
        for shift in (0..remaining).rev() {
            let Expr::Pi { binder_type, body } = self.ctx.ex(e) else {
                return u64::MAX;
            };
            if shift == 0 || check_prop && !self.ctx.ignores_binder(body) {
                needed |= self.ctx.mask(binder_type) << shift;
            }
            e = body;
        }
        needed
    }

    pub(super) fn projection_type(
        &mut self,
        depth: u32,
        ty: V,
        name: NameId,
        idx: u16,
        mut structure: Projection,
    ) -> Type {
        let ty = self.force_all(depth, ty);
        let Some((ind_name, levels, args)) = self.vals().as_inductive_app(ty) else {
            reject!("projection structure type is not an inductive")
        };
        ensure!(
            ind_name == name,
            "projection type name does not match the structure's inductive"
        );
        let Some(ind) = self.env.get_inductive(name) else {
            reject!("unknown projection inductive")
        };
        ensure!(
            ind.flags.is_none_or(|f| f.has_projections),
            "projections disabled"
        );
        ensure!(ind.num_indices == 0, "projection of an indexed inductive");
        let &[ctor] = &*ind.all_ctor_names else {
            reject!("projection of an inductive without exactly one constructor")
        };
        let n = usize::from(ind.num_params);
        ensure!(
            args.len() == n + usize::from(ind.num_indices),
            "projection structure type is not fully applied"
        );
        ensure!(
            self.env
                .get_constructor(ctor)
                .is_some_and(|c| idx < c.num_fields),
            "invalid projection field"
        );
        let check_prop = ind.flags.is_none()
            && matches!(structure, Projection::Expr(..))
            && self.is_prop_type(depth, ty);
        let fields = self.constructor_fields(depth, ctor, levels, &args[..n]);
        let (mut domain, mut body) = fields.binder(self, depth);
        let mask = match body {
            Codomain::Eval(clo) => self.projection_dependencies(clo.body, idx, check_prop),
            Codomain::Abstract { .. } => u64::MAX,
        };
        let mut i = 0;
        loop {
            if check_prop
                && (i == idx
                    || match body {
                        Codomain::Eval(clo) => self.ctx.has_loose_bvar(clo.body, 0),
                        Codomain::Abstract { .. } => true,
                    })
            {
                let d = domain.force(self, depth);
                ensure!(
                    self.is_prop_type(depth, d),
                    "projection of a non-proof field from a Prop structure"
                );
                domain = Type::Known(d);
            }
            if i == idx {
                return domain;
            }
            let arg = if mask & var_mask(idx - i - 1) != 0 && !self.ignores_argument(body) {
                let v = match structure {
                    Projection::Value(v) => v,
                    Projection::Expr(env, e) => {
                        let v = self.eval(depth, env, e);
                        structure = Projection::Value(v);
                        v
                    }
                };
                self.do_proj(depth, name, i, v)
            } else {
                self.placeholder()
            };
            let fields = self.instantiate(depth, body, arg);
            (domain, body) = fields.binder(self, depth);
            i += 1;
        }
    }

    pub(super) fn neutral_type(&mut self, depth: u32, v: V) -> V {
        self.lazy_type(depth, v).force(self, depth)
    }

    fn applied_type(
        &mut self,
        depth: u32,
        f: V,
        args: std::ops::Range<usize>,
        cursor: Option<(usize, Type)>,
    ) -> Type {
        let (start, mut ty) = cursor.unwrap_or_else(|| (args.start, self.lazy_type(depth, f)));
        let mut first = start == args.start && self.vals().is_head(f);
        for i in start..args.end {
            let (domain, body) = ty.binder(self, depth);
            ty = self.instantiate(depth, body, self.vals().arg(i));
            if !first && matches!(domain, Type::Known(_)) {
                ty = Type::Known(ty.force(self, depth));
            }
            first = false;
        }
        ty
    }

    fn lazy_type(&mut self, depth: u32, v: V) -> Type {
        if let Some(ty) = self.vals().ty(v) {
            return ty;
        }
        let ty = match self.vals().spine(v) {
            Spine::Apps { fun, args } => self.applied_type(depth, fun, args, None),
            Spine::Proj { prev, name, idx } => {
                let ty = self.neutral_type(depth, prev);
                self.projection_type(depth, ty, name, idx, Projection::Value(prev))
            }
            Spine::Empty => Type::Known(match self.val(v) {
                Value::Rigid {
                    head: RigidHead::BVar(_, ty),
                    ..
                } => ty,
                Value::Rigid {
                    head: RigidHead::Const(_, n, ls),
                    ..
                } => self.const_head_type(n, ls),
                Value::Unfold { head, .. } => self.const_head_type(head.name, head.levels),
                Value::Rigid {
                    head: RigidHead::ByteArrayLit(_),
                    ..
                } => self.lit_inductive_type(self.ctx.export_file.name_cache.byte_array),
                Value::Rigid {
                    head: RigidHead::StrLit(_),
                    ..
                } => self.lit_inductive_type(self.ctx.export_file.name_cache.string),
                Value::Proof { proposition, .. } => proposition,
                _ => unreachable!(),
            }),
        };
        self.vals_mut().set_ty(v, ty);
        ty
    }

    pub(crate) fn nat_red_defer(&self, name: NameId, args: &[V]) -> bool {
        use crate::term::name::NatRed::{Add, Mul, Pow, Sub};
        let structural_on_second = matches!(
            self.ctx.export_file.nat_red(name),
            Some(Add | Sub | Mul | Pow)
        );
        if !structural_on_second || args.len() != 2 {
            return false;
        }
        if let Value::NatLit { lit } = self.val(args[1]) {
            self.ctx.bignum(lit).bits() > 8
        } else {
            false
        }
    }
}
