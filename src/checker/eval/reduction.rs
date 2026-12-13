// SPDX-FileCopyrightText: 2026 Jeremy Chen
// SPDX-License-Identifier: Apache-2.0

use crate::checker::cache::{Probe, memo};
use crate::checker::env::RecursorData;
use crate::checker::nat::{
    nat_div, nat_gcd, nat_land, nat_lor, nat_mod, nat_shl, nat_shr, nat_sub, nat_xor,
};
use crate::checker::tc::TypeChecker;
use crate::checker::value::{
    ConstKind, EMPTY_ENV, Elim, RigidHead, Spine, SpineArgs, V, VT, Value,
};
use crate::outcome::reject;
use crate::term::id::{BigId, LevelsId, NameId, StrId};
use num_bigint::BigUint;
use num_traits::pow::Pow;

#[derive(Clone, Copy)]
enum Eliminator<'a> {
    Rec(&'a RecursorData, LevelsId),
    Quot(usize),
}

enum ForceStep<'a> {
    Reduced(V),
    Descend(V, Eliminator<'a>),
    Done,
}

impl<'x> TypeChecker<'x, '_> {
    pub(crate) fn ctor_shape(&mut self, name: NameId) -> Option<(u16, u16, NameId)> {
        self.env
            .get_constructor(name)
            .map(|c| (c.num_params, c.num_fields, c.inductive_name))
    }

    pub(crate) fn can_be_struct_memo(&mut self, name: NameId) -> bool {
        self.env.can_be_struct(name)
    }

    pub(crate) fn do_proj(&mut self, depth: u32, ty_name: NameId, idx: u16, v: V) -> V {
        let v = match self.vals().kind(v) {
            VT::Proof => self.representative(depth, v),
            VT::Unfold | VT::Const(ConstKind::Recursor | ConstKind::Quot)
                if self
                    .env
                    .get_inductive(ty_name)
                    .is_some_and(|ind| ind.is_data) =>
            {
                self.whnf_head(depth, v)
            }
            _ => v,
        };
        match self.val(v) {
            Value::Rigid {
                head: RigidHead::Const(ConstKind::Ctor, ctor_name, _),
                spine,
                ..
            } => {
                if let Some((num_params, _, inductive_name)) = self.ctor_shape(ctor_name)
                    && inductive_name == ty_name
                {
                    let np = usize::from(num_params);
                    if let Some(Elim::App(field)) =
                        self.vals().spine_get(spine, np + usize::from(idx))
                    {
                        return field;
                    }
                }
                self.vals_mut().proj(v, ty_name, idx)
            }
            Value::NatLit { lit, .. } => {
                let ctor = self
                    .nat_lit_to_ctor_val(depth, lit)
                    .expect("do_proj: nat_lit_to_ctor_val failed");
                self.do_proj(depth, ty_name, idx, ctor)
            }
            Value::StrLit { lit, .. } => {
                let ctor = self
                    .str_lit_to_ctor_val(depth, lit)
                    .expect("do_proj: str_lit_to_ctor_val failed");
                self.do_proj(depth, ty_name, idx, ctor)
            }
            Value::Rigid { .. } | Value::Unfold { .. } => self.vals_mut().proj(v, ty_name, idx),
            _ => reject!("do_proj: not a neutral"),
        }
    }

    pub(crate) fn proj_field_type_with(
        &mut self,
        depth: u32,
        struct_value: V,
        struct_ty: V,
        ty_name: NameId,
        idx: u16,
    ) -> Option<V> {
        let struct_ty = self.force_all(depth, struct_ty);
        let (ind_name, levels, args) = self.vals().as_inductive_app(struct_ty)?;
        if ind_name != ty_name {
            return None;
        }
        let ind = self.env.get_inductive(ind_name)?;
        let [ctor_name] = &*ind.all_ctor_names else {
            return None;
        };
        if args.len() != usize::from(ind.num_params) + usize::from(ind.num_indices) {
            return None;
        }
        let params = &args[..usize::from(ind.num_params)];
        let ctor = self.env.get_constructor(*ctor_name)?;
        let ty = self.eval_inst(ctor.info.ty, ctor.info.uparams, levels);
        Some(self.projection_type(depth, struct_value, ty_name, idx, ty, params, false))
    }

    pub(crate) fn projection_type(
        &mut self,
        depth: u32,
        structure: V,
        name: NameId,
        idx: u16,
        mut ty: V,
        params: &[V],
        check_prop: bool,
    ) -> V {
        for &arg in params {
            let Value::Pi { domain, body } = self.force_all_val(depth, ty) else {
                reject!("ran out of param telescope in projection")
            };
            ty = self.apply_closure(depth, body, arg, Some(domain));
        }
        for i in 0..idx {
            let Value::Pi { domain, body } = self.force_all_val(depth, ty) else {
                reject!("ran out of constructor telescope in projection")
            };
            if check_prop
                && self.ctx.has_loose_bvar(body.body, 0)
                && !self.is_prop_type(depth, domain)
            {
                reject!("projection of a non-proof field from a Prop structure")
            }
            let prior = self.do_proj(depth, name, i, structure);
            ty = self.apply_closure(depth, body, prior, Some(domain));
        }
        let Value::Pi { domain, .. } = self.force_all_val(depth, ty) else {
            reject!("ran out of constructor telescope getting projection field")
        };
        if check_prop && !self.is_prop_type(depth, domain) {
            reject!("projection of a non-proof field from a Prop structure")
        }
        domain
    }

    #[inline(always)]
    pub(crate) fn force_all(&mut self, depth: u32, v: V) -> V {
        if !matches!(
            self.vals().kind(v),
            VT::Proof | VT::Unfold | VT::Const(ConstKind::Recursor | ConstKind::Quot)
        ) {
            return v;
        }
        if let Some(w) = self.vals().whnf(v) {
            return w;
        }
        let w = self.force_reducible(depth, v);
        self.vals_mut().set_whnf(v, w);
        w
    }

    #[inline(always)]
    pub(crate) fn force_all_val(&mut self, depth: u32, v: V) -> Value {
        let f = self.force_all(depth, v);
        self.val(f)
    }

    #[inline(never)]
    fn force_reducible(&mut self, depth: u32, v: V) -> V {
        if let Some(r) = self.store_lookup(depth, v) {
            return r;
        }
        let mut cur = v;
        let mut steps = 0u32;
        let mut waiting = Vec::new();
        let result = 'done: loop {
            let head = self.strip_head(depth, cur);
            steps += u32::from(cur != head);
            cur = head;
            match self.iota_step(depth, cur, true) {
                ForceStep::Reduced(next) => {
                    steps += 1;
                    cur = next;
                    continue;
                }
                ForceStep::Descend(major, rule) => {
                    waiting.push((cur, rule));
                    cur = major;
                    continue;
                }
                ForceStep::Done => {}
            }
            loop {
                match waiting.pop() {
                    None => break 'done cur,
                    Some((rec_val, rule)) => {
                        let args = self
                            .vals()
                            .spine_apps(rec_val)
                            .expect("suspended eliminator has an application spine");
                        if let Some(res) = self.fire(depth, rule, &args, cur) {
                            self.vals_mut().set_step(rec_val, res);
                            steps += 1;
                            cur = res;
                            break;
                        }
                        self.vals_mut().set_step(rec_val, rec_val);
                        cur = rec_val;
                    }
                }
            }
        };
        self.note_whnf(depth, v, result, steps);
        result
    }

    fn eliminator(&self, v: V) -> Option<Eliminator<'x>> {
        let Value::Rigid {
            head: RigidHead::Const(kind, name, levels),
            ..
        } = self.val(v)
        else {
            return None;
        };
        match kind {
            ConstKind::Recursor => Some(Eliminator::Rec(self.env.get_recursor(name)?, levels)),
            ConstKind::Quot => {
                let cache = self.ctx.export_file.name_cache;
                if Some(name) == cache.quot_lift {
                    Some(Eliminator::Quot(5))
                } else if Some(name) == cache.quot_ind {
                    Some(Eliminator::Quot(4))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn fire(&mut self, depth: u32, rule: Eliminator<'x>, args: &[V], major: V) -> Option<V> {
        match rule {
            Eliminator::Rec(rec, levels) => self.fire_recursor(depth, rec, levels, args, major),
            Eliminator::Quot(idx) => self.fire_quot(depth, idx, args, major),
        }
    }

    fn iota_step(&mut self, depth: u32, v: V, suspend: bool) -> ForceStep<'x> {
        if !matches!(
            self.vals().kind(v),
            VT::Const(ConstKind::Recursor | ConstKind::Quot)
        ) {
            return ForceStep::Done;
        }
        match self.vals().step(v) {
            Some(c) if c == v => return ForceStep::Done,
            Some(c) => return ForceStep::Reduced(c),
            None => {}
        }
        let Some(rule) = self.eliminator(v) else {
            return ForceStep::Done;
        };
        let Some(args) = self.vals().spine_apps(v) else {
            let result = self.reduce_projected(depth, v);
            self.vals_mut().set_step(v, result.unwrap_or(v));
            return result.map_or(ForceStep::Done, ForceStep::Reduced);
        };
        let idx = match rule {
            Eliminator::Rec(rec, _) => rec.major_idx(),
            Eliminator::Quot(idx) => idx,
        };
        let Some(&raw) = args.get(idx) else {
            return ForceStep::Done;
        };
        let raw = self.representative(depth, raw);
        if let Eliminator::Rec(rec, levels) = rule
            && rec.rec_rules.len() == 1
            && let Some(r) = self.fire_recursor(depth, rec, levels, &args, raw)
        {
            self.vals_mut().set_step(v, r);
            return ForceStep::Reduced(r);
        }
        let major = if suspend {
            let major = self.strip_head(depth, raw);
            if self.eliminator(major).is_some() {
                return ForceStep::Descend(major, rule);
            }
            major
        } else {
            match rule {
                Eliminator::Rec(..) => self.whnf_head(depth, raw),
                Eliminator::Quot(_) => self.force_all(depth, raw),
            }
        };
        let result = self.fire(depth, rule, &args, major);
        self.vals_mut().set_step(v, result.unwrap_or(v));
        result.map_or(ForceStep::Done, ForceStep::Reduced)
    }

    fn reduce_projected(&mut self, depth: u32, mut v: V) -> Option<V> {
        let mut suffix = smallvec::SmallVec::<[Elim; 4]>::new();
        while self.vals().has_proj(v) {
            let Spine::Snoc { prev, elim } = self.vals().spine(v) else {
                unreachable!()
            };
            suffix.push(elim);
            v = prev;
        }
        let mut cur = self.iota_value(depth, v)?;
        for elim in suffix.into_iter().rev() {
            cur = match elim {
                Elim::App(a) => self.apply(depth, cur, a),
                Elim::Proj(name, idx) => self.do_proj(depth, name, idx, cur),
            };
        }
        Some(cur)
    }

    fn strip_head(&mut self, depth: u32, v: V) -> V {
        let mut cur = v;
        loop {
            match self.val(cur) {
                Value::Proof { .. } => cur = self.representative(depth, cur),
                Value::Unfold { .. } => {
                    let next = self.unfold_value(depth, cur);
                    if next == cur {
                        return cur;
                    }
                    cur = next;
                }
                _ => return cur,
            }
        }
    }

    pub(crate) fn unfold_value(&mut self, depth: u32, v: V) -> V {
        self.unfold_value_go(depth, v, false, true)
    }

    pub(crate) fn unfold_value_demand(&mut self, depth: u32, v: V) -> V {
        self.unfold_value_go(depth, v, self.tc_cache.probe == Probe::Unlimited, true)
    }

    pub(crate) fn unfold_value_for_conv(&mut self, depth: u32, v: V, other: V, force: bool) -> V {
        let native = !self.value_has_free_bvar(v) && !self.value_has_free_bvar(other);
        if native {
            if force {
                self.unfold_value_demand(depth, v)
            } else {
                self.unfold_value(depth, v)
            }
        } else {
            self.unfold_value_go(
                depth,
                v,
                force && self.tc_cache.probe == Probe::Unlimited,
                false,
            )
        }
    }

    fn unfold_value_go(&mut self, depth: u32, v: V, force: bool, native: bool) -> V {
        if let Value::Unfold {
            head,
            spine,
            head_value,
        } = self.val(v)
        {
            let head_value_node = head_value;
            let arithmetic =
                self.nat_extension && self.ctx.export_file.nat_red(head.name).is_some();
            let symbolic = arithmetic && !native;
            if v != head_value {
                let cached = if symbolic {
                    self.tc_cache.arithmetic_delta_cache.get(&v)
                } else {
                    self.vals().step(v)
                };
                if let Some(f) = cached {
                    return f;
                }
            }
            if arithmetic && let Some(args) = self.vals().spine_apps(spine) {
                if !symbolic && let Some(r) = self.do_nat_red(depth, head.name, &args) {
                    self.vals_mut().set_step(v, r);
                    return r;
                }
                if !force && self.nat_red_defer(head.name, &args) {
                    return v;
                }
            }
            let head_value = if let Some(hv) = self.vals().step(head_value) {
                if hv == head_value {
                    return v;
                }
                hv
            } else {
                let Some(hv) = self.unfold_const(head.name, head.levels) else {
                    self.vals_mut().set_step(head_value, head_value);
                    self.vals_mut().set_step(v, v);
                    return v;
                };
                self.vals_mut().set_step(head_value, hv);
                hv
            };
            if v == head_value_node {
                return head_value;
            }
            let cur = if let Some(args) = self.vals().spine_apps(spine) {
                self.apply_many(depth, head_value, &args)
            } else {
                let elims: smallvec::SmallVec<[Elim; 8]> = self.vals().elims_rev(spine).collect();
                let mut cur = head_value;
                let mut args = SpineArgs::new();
                for elim in elims.into_iter().rev() {
                    match elim {
                        Elim::App(a) => args.push(a),
                        Elim::Proj(name, idx) => {
                            cur = self.apply_many(depth, cur, &args);
                            args.clear();
                            cur = self.do_proj(depth, name, idx, cur);
                        }
                    }
                }
                self.apply_many(depth, cur, &args)
            };
            if symbolic {
                self.tc_cache.arithmetic_delta_cache.insert(v, cur);
            } else {
                self.vals_mut().set_step(v, cur);
            }
            return cur;
        }
        v
    }

    pub(crate) fn iota_value(&mut self, depth: u32, v: V) -> Option<V> {
        match self.iota_step(depth, v, false) {
            ForceStep::Reduced(r) => Some(r),
            ForceStep::Done => None,
            ForceStep::Descend(..) => unreachable!(),
        }
    }

    pub(crate) fn unfold_const(&mut self, name: NameId, levels: LevelsId) -> Option<V> {
        if let Some(cached) = self.tc_cache.unfold_const_cache.get(&(name, levels)) {
            return Some(cached);
        }
        let (def_uparams, def_value) = self.declar_val(name)?;
        if self.ctx.levels(levels).len() != self.ctx.levels(def_uparams).len() {
            return None;
        }
        let v = self.eval_inst(def_value, def_uparams, levels);
        self.tc_cache.unfold_const_cache.insert((name, levels), v);
        Some(v)
    }

    pub(super) fn fire_recursor(
        &mut self,
        depth: u32,
        rec: &RecursorData,
        levels: LevelsId,
        args: &[V],
        major: V,
    ) -> Option<V> {
        if self.nat_extension
            && rec.all_inductives.first().copied() == self.ctx.export_file.name_cache.nat
            && let Value::NatLit { lit, .. } = self.val(major)
        {
            return Some(self.nat_rec_natlit(depth, args, lit, rec, levels));
        }
        let major = self
            .major_to_ctor(depth, major)
            .or_else(|| self.try_k_reduce(depth, major, rec))
            .unwrap_or(major);
        let (ctor_name, ctor_args) = self
            .vals()
            .as_ctor_app(major)
            .or_else(|| self.eta_fields(major, rec))?;
        let rec_rule = rec
            .rec_rules
            .iter()
            .find(|r| r.ctor_name == ctor_name)
            .copied()?;
        let num_extra = ctor_args
            .len()
            .checked_sub(usize::from(rec_rule.ctor_telescope_size_wo_params))?;
        let mut result = memo!(
            self.tc_cache.rec_rule_cache,
            (rec_rule.val, levels),
            self.eval_inst(rec_rule.val, rec.info.uparams, levels)
        );
        let nprefix = usize::from(rec.num_params + rec.num_motives + rec.num_minors);
        result = self.apply_many(depth, result, &args[..nprefix]);
        result = self.apply_many(depth, result, &ctor_args[num_extra..]);
        result = self.apply_many(depth, result, &args[rec.major_idx() + 1..]);
        Some(result)
    }

    fn nat_rec_natlit(
        &mut self,
        depth: u32,
        args: &[V],
        n_lit: BigId,
        rec: &RecursorData,
        levels: LevelsId,
    ) -> V {
        use num_traits::Zero;
        let n = self.ctx.bignum(n_lit).clone();
        let nparams = usize::from(rec.num_params);
        let nmotives = usize::from(rec.num_motives);
        let major_idx = rec.major_idx();
        let zero_case = args[nparams + nmotives];
        let succ_case = args[nparams + nmotives + 1];
        let result = if n.is_zero() {
            zero_case
        } else {
            let pred = n - 1u8;
            let pred_ptr = self
                .ctx
                .alloc_bignum(pred)
                .expect("nat_rec_natlit: alloc pred");
            let pred_val = self.mk_natlit_hc(pred_ptr);
            let mut ih =
                self.mk_head_hc(RigidHead::Const(ConstKind::Recursor, rec.info.name, levels));
            for &a in &args[..major_idx] {
                ih = self.apply(depth, ih, a);
            }
            ih = self.apply(depth, ih, pred_val);
            let stepped = self.apply(depth, succ_case, pred_val);
            self.apply(depth, stepped, ih)
        };
        self.apply_many(depth, result, &args[major_idx + 1..])
    }

    fn eta_fields(&mut self, major: V, rec: &RecursorData) -> Option<(NameId, SpineArgs)> {
        let [rule] = &*rec.rec_rules else { return None };
        if !rec.large_elim || rec.num_indices != 0 || !self.vals().is_neutral(major) {
            return None;
        }
        let ctor = self.env.get_constructor(rule.ctor_name)?;
        let name = ctor.inductive_name;
        self.env.get_structure(name)?;
        let fields = (0..ctor.num_fields)
            .map(|i| self.vals_mut().proj(major, name, i))
            .collect();
        Some((rule.ctor_name, fields))
    }

    fn try_k_reduce(&mut self, depth: u32, major: V, rec: &RecursorData) -> Option<V> {
        if !rec.is_k {
            return None;
        }
        if !self.vals().is_neutral(major) {
            return None;
        }
        let major_ty = self.value_type(depth, major);
        let major_ty_f = self.force_all(depth, major_ty);
        let (ty_name, ty_levels, ty_args) = self.vals().as_inductive_app(major_ty_f)?;
        let rec_induct = rec.get_major_induct(&self.ctx)?;
        if ty_name != rec_induct {
            return None;
        }
        let ind = self.env.get_inductive(ty_name)?;
        let ctor_name = ind.all_ctor_names[0];
        let np = usize::from(rec.num_params);
        let ctor_self = rec
            .rec_rules
            .iter()
            .find(|r| r.ctor_name == ctor_name)
            .map_or(0, |r| usize::from(r.ctor_telescope_size_wo_params));
        let take = (np + ctor_self).min(ty_args.len());
        let mut new_ctor = self.mk_head_hc(RigidHead::Const(ConstKind::Ctor, ctor_name, ty_levels));
        for a in ty_args.iter().take(take).copied() {
            new_ctor = self.apply(depth, new_ctor, a);
        }
        let new_ty = self.value_type(depth, new_ctor);
        if !self.conv_types_at(depth, major_ty_f, new_ty) {
            return None;
        }
        Some(new_ctor)
    }

    fn major_to_ctor(&mut self, depth: u32, major: V) -> Option<V> {
        match self.val(major) {
            Value::NatLit { lit, .. } => self.nat_lit_to_ctor_val(depth, lit),
            Value::StrLit { lit, .. } => self.str_lit_to_ctor_val(depth, lit),
            _ => None,
        }
    }

    pub(crate) fn str_lit_to_ctor_val(&mut self, depth: u32, s: StrId) -> Option<V> {
        let ctor_expr = self.ctx.str_lit_to_constructor(s)?;
        let empty = EMPTY_ENV;
        let v = self.eval(depth, empty, ctor_expr);
        Some(self.whnf_head(depth, v))
    }

    fn nat_lit_to_ctor_val(&mut self, depth: u32, n: BigId) -> Option<V> {
        use num_traits::Zero;
        if !self.nat_extension {
            return None;
        }
        let nv = self.ctx.bignum(n).clone();
        let levels = self.ctx.alloc_levels(&[]);
        if nv.is_zero() {
            let zero_name = self.ctx.export_file.name_cache.nat_zero?;
            Some(self.mk_head_hc(RigidHead::Const(ConstKind::Ctor, zero_name, levels)))
        } else {
            let pred = self.ctx.alloc_bignum(core::ops::Sub::sub(nv, 1u8))?;
            let pred_v = self.mk_natlit_hc(pred);
            let succ_name = self.ctx.export_file.name_cache.nat_succ?;
            let succ_v = self.mk_head_hc(RigidHead::Const(ConstKind::Ctor, succ_name, levels));
            Some(self.apply(depth, succ_v, pred_v))
        }
    }

    fn fire_quot(&mut self, depth: u32, idx: usize, args: &[V], qmk: V) -> Option<V> {
        let cache = self.ctx.export_file.name_cache;
        let rest_idx = idx + 1;
        let Value::Rigid {
            head: RigidHead::Const(ConstKind::Quot, qmk_head, _),
            spine: qmk_spine,
            ..
        } = self.val(qmk)
        else {
            return None;
        };
        if Some(qmk_head) != cache.quot_mk
            || self.vals().spine_len(qmk_spine) != 3
            || self.vals().has_proj(qmk_spine)
        {
            return None;
        }
        let Spine::Snoc {
            elim: Elim::App(last),
            ..
        } = self.vals().spine(qmk_spine)
        else {
            return None;
        };
        let f = *args.get(3)?;
        let result = self.apply(depth, f, last);
        Some(self.apply_many(depth, result, &args[rest_idx..]))
    }

    fn do_nat_red(&mut self, depth: u32, name: NameId, args: &[V]) -> Option<V> {
        self.do_nat_red_at(depth, name, args, true)
    }

    fn do_nat_red_at(&mut self, depth: u32, name: NameId, args: &[V], deep: bool) -> Option<V> {
        use crate::term::name::NatRed;
        let kind = self.ctx.export_file.nat_red(name)?;
        if let NatRed::Succ = kind {
            if args.len() != 1 {
                return None;
            }
            let n = self.value_to_bignum_at(depth, args[0], deep)?;
            return self.mk_natlit_val(n + 1u8);
        }
        let (x, y) = if matches!(kind, NatRed::DivGo | NatRed::ModCoreGo) {
            if args.len() != 5 {
                return None;
            }
            let y = self.value_to_bignum_at(depth, args[0], deep)?;
            let x = self.value_to_bignum_at(depth, args[3], deep)?;
            (x, y)
        } else {
            if args.len() != 2 {
                return None;
            }
            let x = self.value_to_bignum_at(depth, args[0], deep)?;
            let y = self.value_to_bignum_at(depth, args[1], deep)?;
            (x, y)
        };
        match kind {
            NatRed::Add => self.mk_natlit_val(x + y),
            NatRed::Sub => self.mk_natlit_val(nat_sub(x, y)),
            NatRed::Mul => self.mk_natlit_val(x * y),
            NatRed::Pow => self.mk_natlit_val(x.pow(y)),
            NatRed::Div | NatRed::DivGo => self.mk_natlit_val(nat_div(x, y)),
            NatRed::Mod | NatRed::ModCoreGo => self.mk_natlit_val(nat_mod(x, y)),
            NatRed::Gcd => self.mk_natlit_val(nat_gcd(&x, &y)),
            NatRed::LAnd => self.mk_natlit_val(nat_land(x, y)),
            NatRed::LOr => self.mk_natlit_val(nat_lor(x, y)),
            NatRed::XOr => self.mk_natlit_val(nat_xor(&x, &y)),
            NatRed::Shl => self.mk_natlit_val(nat_shl(x, &y)),
            NatRed::Shr => self.mk_natlit_val(nat_shr(x, &y)),
            NatRed::Beq => self.bool_val(x == y),
            NatRed::Ble => self.bool_val(x <= y),
            NatRed::Succ => unreachable!(),
        }
    }

    fn mk_natlit_val(&mut self, n: BigUint) -> Option<V> {
        let p = self.ctx.alloc_bignum(n)?;
        Some(self.mk_natlit_hc(p))
    }

    fn bool_val(&mut self, b: bool) -> Option<V> {
        let cache = self.ctx.export_file.name_cache;
        let n = if b {
            cache.bool_true?
        } else {
            cache.bool_false?
        };
        let levels = self.ctx.alloc_levels(&[]);
        Some(self.mk_head_hc(RigidHead::Const(ConstKind::Ctor, n, levels)))
    }

    pub(crate) fn value_has_free_bvar(&mut self, v: V) -> bool {
        self.vals().has_free_bvar(v)
    }

    pub(crate) fn value_to_bignum(&mut self, depth: u32, v: V) -> Option<BigUint> {
        self.value_to_bignum_at(depth, v, true)
    }

    pub(super) fn value_to_bignum_at(&mut self, depth: u32, v: V, deep: bool) -> Option<BigUint> {
        let mut succs: u64 = 0;
        let mut cur = v;
        loop {
            match self.val(cur) {
                Value::NatLit { lit, .. } => {
                    return Some(self.ctx.bignum(lit).clone() + succs);
                }
                Value::Rigid {
                    head: RigidHead::Const(ConstKind::Ctor, name, _),
                    spine,
                    ..
                } => {
                    if Some(name) == self.ctx.export_file.name_cache.nat_zero
                        && self.vals().is_head(spine)
                    {
                        return Some(BigUint::from(succs));
                    }
                    if Some(name) == self.ctx.export_file.name_cache.nat_succ
                        && let Spine::Snoc { prev, elim, .. } = self.vals().spine(spine)
                        && self.vals().is_head(prev)
                        && let Elim::App(a) = elim
                    {
                        succs += 1;
                        cur = a;
                        continue;
                    }
                    return None;
                }
                Value::Unfold { head_value, .. } => {
                    if let Some(Value::NatLit { lit }) = self
                        .vals()
                        .step(head_value)
                        .filter(|&hv| hv != head_value)
                        .map(|hv| self.val(hv))
                    {
                        return Some(self.ctx.bignum(lit).clone() + succs);
                    }
                    if !deep {
                        return None;
                    }
                    return self.bignum_via_force(depth, cur).map(|n| n + succs);
                }
                Value::Rigid {
                    head: RigidHead::Const(ConstKind::Recursor | ConstKind::Quot, ..),
                    ..
                } => {
                    if !deep {
                        return None;
                    }
                    return self.bignum_via_force(depth, cur).map(|n| n + succs);
                }
                _ => return None,
            }
        }
    }

    fn bignum_via_force(&mut self, depth: u32, v: V) -> Option<BigUint> {
        if self.value_has_free_bvar(v) {
            return None;
        }
        let f = self.force_all(depth, v);
        match self.val(f) {
            Value::NatLit { lit, .. } => Some(self.ctx.bignum(lit).clone()),
            Value::Rigid {
                head: RigidHead::Const(ConstKind::Ctor, name, _),
                ..
            } if Some(name) == self.ctx.export_file.name_cache.nat_zero
                || Some(name) == self.ctx.export_file.name_cache.nat_succ =>
            {
                if f == v {
                    return None;
                }
                self.value_to_bignum(depth, f)
            }
            _ => None,
        }
    }
}
