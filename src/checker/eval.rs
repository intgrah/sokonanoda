// SPDX-FileCopyrightText: 2026 Jeremy Chen
// SPDX-License-Identifier: Apache-2.0

use crate::checker::cache::memo;
use crate::checker::env::Declar;
use crate::checker::tc::TypeChecker;
use crate::checker::value::{
    AppEntry, Closure, ConstKind, E, EMPTY_ENV, Elim, Fibre, RigidHead, S, Spine, Type, V, VT,
    Value,
};
use crate::outcome::{ensure, reject};
use crate::term::expr::{Expr, NEAR_VARS, SPINE, SpineArgs, StoredExpr, var_mask};
use crate::term::id::{ExprId, LevelId, LevelsId, NameId, ZERO};

mod environment;
mod reduction;
mod whnf_cache;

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
    pub(super) fn binder(self, tc: &mut TypeChecker<'_, '_>, depth: u32) -> (Self, Closure) {
        if let Self::Delayed(env, e) = self
            && let Expr::Pi { binder_type, body } = tc.ctx.ex(e)
        {
            let domain = Self::Delayed(env, binder_type);
            return (domain, Closure::mk_eval(env, body));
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

    #[inline(always)]
    fn eval_typed(&mut self, depth: u32, env: E, e: ExprId, ty: Option<V>) -> V {
        let node = *self.ctx.stored(e);
        if let Expr::Var { dbj_idx } = node.expr {
            return self
                .vals()
                .env_lookup(env, dbj_idx)
                .expect("eval: loose bvar");
        }
        if let Some(domain) = ty
            && matches!(
                node.expr,
                Expr::App { .. } | Expr::Let { .. } | Expr::Proj { .. }
            )
            && self.fibre(depth, domain) == Some(Fibre::Proof)
        {
            let env = self.prune_env(env, node.mask);
            let loose = self.ctx.loose(e);
            return self.vals_mut().mk_proof(domain, env, e, loose);
        }
        self.eval_nonvar(depth, env, e, node, ty)
    }

    fn eval_nonvar(&mut self, depth: u32, env: E, e: ExprId, node: StoredExpr, ty: Option<V>) -> V {
        if node.mask == 0 {
            return match self.vals().env_lsub(env) {
                None => memo!(
                    self.tc_cache.closed_eval_cache,
                    e,
                    self.eval_no_cache(depth, EMPTY_ENV, e, node.expr, ty)
                ),
                Some(ls) => memo!(self.tc_cache.closed_lsub_eval_cache, (e, ls), {
                    let base = self.lsub_base(Some(ls));
                    self.eval_no_cache(depth, base, e, node.expr, ty)
                }),
            };
        }
        if let Expr::Lambda { binder_type, body } = node.expr {
            let ce = self.prune_env(env, node.mask);
            return self.mk_lam_hc(binder_type, Closure::mk_eval(ce, body));
        }
        let (key, env) = self.cache_env(env, node.mask);
        memo!(
            self.tc_cache.open_eval_cache,
            (key, e),
            self.eval_no_cache(depth, env, e, node.expr, ty)
        )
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

    fn eval_no_cache(&mut self, depth: u32, env: E, e: ExprId, first: Expr, ty: Option<V>) -> V {
        match first {
            Expr::Var { .. } => unreachable!(),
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
            Expr::Const { name, levels } => {
                let levels = match self.vals().env_lsub(env) {
                    Some(ls) => {
                        let ls = self.vals().lsub(ls);
                        self.ctx.subst_levels(levels, ls.ks, ls.vs)
                    }
                    None => levels,
                };
                self.eval_const(name, levels)
            }
            Expr::App { fun, arg } => self.eval_app(depth, env, e, fun, arg, ty),
            Expr::Lambda { binder_type, body } => {
                let ce = self.key_env(env, e);
                self.mk_lam_hc(binder_type, Closure::mk_eval(ce, body))
            }
            Expr::Pi { binder_type, body } => {
                let dom = self.eval(depth, env, binder_type);
                let ce = self.key_env(env, e);
                self.mk_pi_hc(dom, Closure::mk_eval(ce, body))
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
            Expr::StringLit { lit } => self.mk_strlit_hc(lit),
        }
    }

    fn eval_app(
        &mut self,
        depth: u32,
        env: E,
        e: ExprId,
        fun: ExprId,
        arg: ExprId,
        ty: Option<V>,
    ) -> V {
        let mut count = 1;
        let mut same_function = true;
        let mut leaf = arg;
        while let Expr::App { fun: inner, arg } = self.ctx.ex(leaf) {
            count += 1;
            same_function &= inner == fun;
            leaf = arg;
        }
        if same_function && count > 1 {
            let value = self.eval(depth, env, leaf);
            let f = self.eval(depth, env, fun);
            return self.apply_repeated(depth, f, count, value);
        }
        if count > SPINE {
            let mut functions = SpineArgs::new();
            let mut cursor = e;
            while let Expr::App { fun, arg } = self.ctx.ex(cursor) {
                functions.push(fun);
                cursor = arg;
            }
            let mut value = self.eval(depth, env, leaf);
            for run in functions.chunk_by(|a, b| a == b).rev() {
                let f = self.eval(depth, env, run[0]);
                value = self.apply_repeated(depth, f, run.len(), value);
            }
            return value;
        }
        let (head, args) = self.ctx.peel_apps(e);
        let f = self.eval(depth, env, head);
        let v = self.eval_spine(depth, env, f, &args);
        if let Some(ty) = ty
            && self.vals().is_inert_neutral(f)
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
                value = self.neutral_app(f, value);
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
        let mask = self.ctx.mask(body);
        if mask == 0 {
            return body_env;
        }
        let value = if mask & 1 == 0 {
            self.placeholder()
        } else {
            self.eval_typed(depth, arg_env, arg, domain)
        };
        self.env_extend(body_env, value)
    }

    pub(crate) fn placeholder(&mut self) -> V {
        if let Some(v) = self.tc_cache.placeholder {
            return v;
        }
        let v = self.mk_sort_hc(ZERO);
        self.tc_cache.placeholder = Some(v);
        v
    }

    #[inline(always)]
    fn eval_spine(&mut self, depth: u32, env: E, mut f: V, rev_args: &[ExprId]) -> V {
        if let Value::Rigid {
            head: RigidHead::Const(ConstKind::Recursor, name, levels),
            spine,
        } = self.val(f)
            && self.vals().is_head(spine)
            && let Some(rec) = self.env.get_recursor(name)
        {
            let mut args = smallvec::SmallVec::<[V; 16]>::with_capacity(rev_args.len());
            for &a in rev_args.iter().rev() {
                args.push(self.eval(depth, env, a));
            }
            if let Some(&major) = args.get(rec.major_idx())
                && matches!(
                    self.val(major),
                    Value::Rigid {
                        head: RigidHead::Const(ConstKind::Ctor, ..),
                        ..
                    } | Value::NatLit { .. }
                        | Value::StrLit { .. }
                )
                && let Some(r) = self.fire_recursor(depth, rec, levels, &args, major)
            {
                return r;
            }
            return self.apply_many(depth, f, &args);
        }
        let mut i = rev_args.len();
        while i > 0 {
            if self.vals().is_inert_neutral(f) {
                for &arg in rev_args[..i].iter().rev() {
                    let a = self.eval(depth, env, arg);
                    f = self.neutral_app(f, a);
                }
                return f;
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

    pub(crate) fn eval_const(&mut self, name: NameId, levels: LevelsId) -> V {
        memo!(self.tc_cache.const_head_value_cache, (name, levels), {
            let kind = match self.env.get_declar(name) {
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

    fn neutral_app(&mut self, f: V, a: V) -> V {
        self.tc_cache.vals.app(f, a)
    }

    #[inline(always)]
    pub(crate) fn apply(&mut self, depth: u32, f: V, a: V) -> V {
        match self.vals().find_app(f, a) {
            AppEntry::Inert(v) => v,
            entry => self.apply_new(depth, f, a, entry),
        }
    }

    #[inline(never)]
    fn apply_new(&mut self, depth: u32, f: V, a: V, entry: AppEntry) -> V {
        match self.val(f) {
            Value::Proof { .. } => {
                let fun = self.representative(depth, f);
                self.apply(depth, fun, a)
            }
            Value::Lam { body: clo, .. } => {
                let clo_env = clo.env;
                let clo_body = clo.body;
                let env = self.env_extend(clo_env, a);
                self.eval(depth, env, clo_body)
            }
            Value::Rigid { head, .. } => {
                let head_copy = head;
                if self.nat_extension
                    && let RigidHead::Const(ConstKind::Ctor, name, _) = head_copy
                    && Some(name) == self.ctx.export_file.name_cache.nat_succ
                {
                    let new_spine = self.vals_mut().app_at(f, a, entry);
                    return self.try_fire_rigid(depth, head_copy, new_spine);
                }
                self.vals_mut().app_at(f, a, entry)
            }
            Value::Unfold { .. } => self.vals_mut().app_at(f, a, entry),
            _ => reject!("apply: ill-typed application"),
        }
    }

    pub(crate) fn apply_many(&mut self, depth: u32, f0: V, args: &[V]) -> V {
        let mut f = f0;
        let mut i = 0usize;
        while i < args.len() {
            let Value::Lam { body: clo, .. } = self.val(f) else {
                if self.vals().is_inert_neutral(f) {
                    for &arg in &args[i..] {
                        f = self.neutral_app(f, arg);
                    }
                    return f;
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

    pub(crate) fn apply_closure(
        &mut self,
        depth: u32,
        clo: Closure,
        v: V,
        binder_ty: Option<V>,
    ) -> V {
        let env = self.env_extend(clo.env, v);
        self.instantiate(depth, clo, env, binder_ty.map(Type::Known))
            .force(self, depth)
    }

    #[inline]
    pub(super) fn instantiate(
        &mut self,
        depth: u32,
        body: Closure,
        env: E,
        domain: Option<Type>,
    ) -> Type {
        let Some(ctx) = body.ctx else {
            return Type::Delayed(env, body.body);
        };
        let d = domain
            .expect("infer closure without a binder type")
            .force(self, depth);
        let ctx = self.ctx_extend(ctx, d);
        Type::Known(self.infer_value(
            crate::checker::tc::InferFlag::InferOnly,
            depth,
            env,
            ctx,
            body.body,
        ))
    }

    fn try_fire_rigid(&mut self, depth: u32, head: RigidHead, spine: S) -> V {
        if self.nat_extension
            && let RigidHead::Const(ConstKind::Ctor, name, _) = head
            && Some(name) == self.ctx.export_file.name_cache.nat_succ
            && let Spine::Snoc { prev, elim, .. } = self.vals().spine(spine)
            && self.vals().is_head(prev)
            && let Elim::App(arg) = elim
            && let Some(n) = self.value_to_bignum_at(depth, arg, false)
        {
            let succ_lit = n + 1u8;
            if let Some(p) = self.ctx.alloc_bignum(succ_lit) {
                return self.mk_natlit_hc(p);
            }
        }
        spine
    }

    fn codomain_level(&mut self, mut depth: u32, mut ty: V) -> Option<LevelId> {
        while let Value::Pi { domain, body } = self.val(ty) {
            let x = self.mk_bvar_hc(depth, domain);
            depth += 1;
            ty = self.apply_closure(depth, body, x, Some(domain));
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

    pub(super) fn pi(&mut self, depth: u32, ty: V) -> (V, Closure) {
        let Value::Pi { domain, body } = self.force_all_val(depth, ty) else {
            reject!("expected a pi type")
        };
        (domain, body)
    }

    pub(super) fn argument_fibre(&mut self, depth: u32, f: V) -> Fibre {
        let key = self
            .vals()
            .constant_spine(f)
            .filter(|_| self.ordered_declaration);
        if let Some(fibre) = key.and_then(|k| self.tc_cache.binder_fibre.get(&k)) {
            return fibre;
        }
        let ty = self.lazy_type(depth, f);
        let (domain, _) = ty.binder(self, depth);
        let ty = domain.force(self, depth);
        let fibre = self
            .fibre(depth, ty)
            .unwrap_or_else(|| reject!("expected a sort"));
        if let Some(key) = key
            && (self.vals().is_head(f) || matches!(domain, Type::Delayed(..)))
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
            let (domain, body) = ty.binder(self, depth);
            let env = self.env_extend(body.env, arg);
            ty = self.instantiate(depth, body, env, Some(domain));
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
        let &[ctor] = &*ind.all_ctor_names else {
            reject!("projection of an inductive without exactly one constructor")
        };
        let n = usize::from(ind.num_params);
        ensure!(
            args.len() == n + usize::from(ind.num_indices),
            "projection structure type is not fully applied"
        );
        ensure!(
            self.env.get_constructor(ctor).is_some(),
            "unknown projection constructor"
        );
        let check_prop = matches!(structure, Projection::Expr(..)) && self.is_prop_type(depth, ty);
        let fields = self.constructor_fields(depth, ctor, levels, &args[..n]);
        let (mut domain, mut body) = fields.binder(self, depth);
        let mask = self.projection_dependencies(body.body, idx, check_prop);
        let mut i = 0;
        loop {
            if check_prop && (i == idx || self.ctx.has_loose_bvar(body.body, 0)) {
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
            let arg = if mask & var_mask(idx - i - 1) != 0 && !self.ctx.ignores_binder(body.body) {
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
            let env = self.env_extend(body.env, arg);
            let fields = self.instantiate(depth, body, env, Some(domain));
            (domain, body) = fields.binder(self, depth);
            i += 1;
        }
    }

    pub(super) fn neutral_type(&mut self, depth: u32, v: V) -> V {
        self.lazy_type(depth, v).force(self, depth)
    }

    fn lazy_type(&mut self, depth: u32, mut v: V) -> Type {
        let mut pending = smallvec::SmallVec::<[(V, Elim); 8]>::new();
        let mut ty = loop {
            if let Some(ty) = self.vals().ty(v) {
                break ty;
            }
            if let Spine::Snoc { prev, elim } = self.vals().spine(v) {
                pending.push((v, elim));
                v = prev;
                continue;
            }
            let ty = Type::Known(match self.val(v) {
                Value::Rigid {
                    head: RigidHead::BVar(_, ty),
                    ..
                } => ty,
                Value::Rigid {
                    head: RigidHead::Const(_, n, ls),
                    ..
                } => self.const_head_type(n, ls),
                Value::Unfold { head, .. } => self.const_head_type(head.name, head.levels),
                Value::StrLit { .. } => {
                    self.lit_inductive_type(self.ctx.export_file.name_cache.string)
                }
                Value::Proof { proposition, .. } => proposition,
                _ => unreachable!(),
            });
            self.vals_mut().set_ty(v, ty);
            break ty;
        };
        for (next, elim) in pending.into_iter().rev() {
            ty = match elim {
                Elim::App(arg) => {
                    let (domain, body) = ty.binder(self, depth);
                    let env = self.env_extend(body.env, arg);
                    let result = self.instantiate(depth, body, env, Some(domain));
                    if self.vals().is_head(v) || matches!(domain, Type::Delayed(..)) {
                        result
                    } else {
                        Type::Known(result.force(self, depth))
                    }
                }
                Elim::Proj(name, idx) => {
                    let t = ty.force(self, depth);
                    self.projection_type(depth, t, name, idx, Projection::Value(v))
                }
            };
            self.vals_mut().set_ty(next, ty);
            v = next;
        }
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
