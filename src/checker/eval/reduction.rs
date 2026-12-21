// SPDX-FileCopyrightText: 2026 Jeremy Chen
// SPDX-License-Identifier: Apache-2.0

use crate::checker::cache::memo;
use crate::checker::context::ExportFormat;
use crate::checker::env::RecursorData;
use crate::checker::nat::{
    nat_div, nat_gcd, nat_land, nat_lor, nat_mod, nat_shl, nat_shr, nat_sub, nat_xor,
};
use crate::checker::tc::TypeChecker;
use crate::checker::value::{ConstKind, EMPTY_ENV, RigidHead, Spine, SpineArgs, V, VT, Value};
use crate::outcome::reject;
use crate::term::id::{BigId, ByteArrayId, LevelsId, NameId, StrId, ZERO};
use num_bigint::BigUint;

#[derive(Clone, Copy)]
enum Eliminator<'a> {
    Rec(&'a RecursorData, LevelsId),
    Quot(usize),
}

enum ForceStep<'a> {
    Reduced(V),
    Descend(V, Eliminator<'a>, SpineArgs),
    Done,
}

impl<'x> TypeChecker<'x, '_> {
    pub(crate) fn do_proj(&mut self, depth: u32, ty_name: NameId, idx: u16, v: V) -> V {
        let v = match self.vals().kind(v) {
            VT::Proof => self.representative(depth, v),
            VT::Const(ConstKind::Recursor | ConstKind::Quot) => self.known_whnf(v).unwrap_or(v),
            VT::Unfold
                if self
                    .env
                    .get_inductive(ty_name)
                    .is_some_and(|ind| ind.flags.map_or(ind.is_data, |f| f.has_projections)) =>
            {
                self.force_all(depth, v)
            }
            _ => v,
        };
        match self.val(v) {
            Value::Rigid {
                head: RigidHead::Const(ConstKind::Ctor, ctor_name, _),
                spine,
                ..
            } => {
                if let Some(ctor) = self.env.get_constructor(ctor_name)
                    && ctor.inductive_name == ty_name
                {
                    let np = usize::from(ctor.num_params);
                    if let Some(args) = self.vals().arguments(spine)
                        && let Some(&field) = args.get(np + usize::from(idx))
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
            Value::Rigid {
                head: RigidHead::StrLit(lit),
                ..
            } if self.vals().is_head(v) => {
                if self.ctx.export_file.format == ExportFormat::V32 {
                    if idx == 0 && Some(ty_name) == self.ctx.export_file.name_cache.string {
                        let bytes = self.ctx.string_bytes(lit);
                        return self.mk_head_hc(RigidHead::ByteArrayLit(bytes));
                    }
                    return self.vals_mut().proj(v, ty_name, idx);
                }
                let ctor = self
                    .str_lit_to_ctor_val(depth, lit)
                    .expect("do_proj: str_lit_to_ctor_val failed");
                self.do_proj(depth, ty_name, idx, ctor)
            }
            Value::Rigid {
                head: RigidHead::ByteArrayLit(lit),
                ..
            } if idx == 0
                && Some(ty_name) == self.ctx.export_file.name_cache.byte_array
                && self.vals().is_head(v) =>
            {
                self.byte_array_data(depth, lit)
            }
            Value::Rigid { .. } | Value::Unfold { .. } => self.vals_mut().proj(v, ty_name, idx),
            _ => reject!("do_proj: not a neutral"),
        }
    }

    fn byte_array_data(&mut self, depth: u32, lit: ByteArrayId) -> V {
        let names = self.ctx.export_file.name_cache;
        let empty = self.ctx.alloc_levels(&[]);
        let zero = self.ctx.alloc_levels(&[ZERO]);
        let mut constant = |name: Option<NameId>, levels| {
            let name = name.unwrap_or_else(|| reject!("missing byte array dependency"));
            let e = self.ctx.mk_const(name, levels);
            self.eval_const(EMPTY_ENV, e, name, levels)
        };
        let uint8 = constant(names.uint8, empty);
        let of_nat = constant(names.uint8_of_nat, empty);
        let nil = constant(names.list_nil, zero);
        let cons = constant(names.list_cons, zero);
        let array = constant(names.array_mk, zero);
        let mut list = self.apply(depth, nil, uint8);
        for i in (0..self.ctx.byte_array(lit).len()).rev() {
            let byte = self.ctx.byte_array(lit)[i];
            let n = self
                .mk_natlit_val(byte.into())
                .expect("byte array requires Nat literals");
            let elem = self.apply(depth, of_nat, n);
            list = self.apply_many(depth, cons, &[uint8, elem, list]);
        }
        self.apply_many(depth, array, &[uint8, list])
    }

    #[inline(always)]
    fn known_whnf(&self, v: V) -> Option<V> {
        match self.vals().kind(v) {
            VT::Proof | VT::Unfold | VT::Const(ConstKind::Recursor | ConstKind::Quot) => {
                self.vals().whnf(v)
            }
            _ => Some(v),
        }
    }

    #[inline(always)]
    pub(crate) fn force_all(&mut self, depth: u32, v: V) -> V {
        self.try_force(depth, v, false)
            .expect("unlimited reduction")
    }

    #[inline(always)]
    fn try_force(&mut self, depth: u32, v: V, speculative: bool) -> Option<V> {
        if let Some(w) = self.known_whnf(v) {
            return Some(w);
        }
        let w = self.force_reducible(depth, v, speculative)?;
        self.vals_mut().set_whnf(v, w);
        Some(w)
    }

    #[inline(always)]
    pub(crate) fn force_all_val(&mut self, depth: u32, v: V) -> Value {
        let f = self.force_all(depth, v);
        self.val(f)
    }

    #[inline(never)]
    fn force_reducible(&mut self, depth: u32, v: V, speculative: bool) -> Option<V> {
        if let Some(r) = self.store_lookup(depth, v) {
            return Some(r);
        }
        let mut cur = v;
        let mut steps = 0u32;
        let mut waiting = smallvec::SmallVec::<[_; 2]>::new();
        let result = 'reduce: loop {
            if speculative && !self.tc_cache.probe.spend() {
                return None;
            }
            let step = match self.vals().kind(cur) {
                VT::Proof => ForceStep::Reduced(self.representative(depth, cur)),
                VT::Unfold => {
                    let next = self.unfold_value(depth, cur, true);
                    if next == cur {
                        ForceStep::Done
                    } else {
                        ForceStep::Reduced(next)
                    }
                }
                VT::Const(ConstKind::Recursor | ConstKind::Quot) => self.iota_step(depth, cur),
                _ => ForceStep::Done,
            };
            match step {
                ForceStep::Reduced(next) => {
                    steps += 1;
                    cur = next;
                    continue;
                }
                ForceStep::Descend(major, rule, args) => {
                    waiting.push((cur, rule, args, major));
                    cur = major;
                    continue;
                }
                ForceStep::Done => {}
            }
            while let Some((rec_val, rule, args, major)) = waiting.pop() {
                self.vals_mut().set_whnf(major, cur);
                if let Some(next) = self.fire(depth, rec_val, rule, &args, cur) {
                    steps += 1;
                    cur = next;
                    continue 'reduce;
                }
                cur = rec_val;
            }
            break cur;
        };
        self.note_whnf(depth, v, result, steps);
        Some(result)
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
            ConstKind::Recursor => {
                let rec = self.env.get_recursor(name)?;
                (!rec.rec_rules.is_empty()).then_some(Eliminator::Rec(rec, levels))
            }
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

    fn fire(&mut self, depth: u32, v: V, rule: Eliminator<'x>, args: &[V], major: V) -> Option<V> {
        let result = match rule {
            Eliminator::Rec(rec, levels) => self.fire_recursor(depth, rec, levels, args, major),
            Eliminator::Quot(idx) => self.fire_quot(depth, idx, args, major),
        };
        self.vals_mut().set_step(v, result.unwrap_or(v));
        result
    }

    fn iota_step(&mut self, depth: u32, v: V) -> ForceStep<'x> {
        match self.vals().step(v) {
            Some(c) if c == v => return ForceStep::Done,
            Some(c) => return ForceStep::Reduced(c),
            None => {}
        }
        let Some(rule) = self.eliminator(v) else {
            return ForceStep::Done;
        };
        let Some(args) = self.vals().spine_apps(v) else {
            let result = self.reduce_projected(depth, v, |tc, f| tc.iota_value_go(depth, f, false));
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
        if let Eliminator::Rec(rec, _) = rule
            && rec.is_k
            && self.ctx.export_file.format == ExportFormat::V32
        {
            return self
                .fire(depth, v, rule, &args, raw)
                .map_or(ForceStep::Done, ForceStep::Reduced);
        }
        let raw = self.representative(depth, raw);
        if let Eliminator::Rec(rec, levels) = rule
            && rec.rec_rules.len() == 1
            && let Some(r) = self.fire_recursor(depth, rec, levels, &args, raw)
        {
            self.vals_mut().set_step(v, r);
            return ForceStep::Reduced(r);
        }
        let Some(major) = self.known_whnf(raw) else {
            return ForceStep::Descend(raw, rule, args);
        };
        self.fire(depth, v, rule, &args, major)
            .map_or(ForceStep::Done, ForceStep::Reduced)
    }

    fn reduce_projected(
        &mut self,
        depth: u32,
        mut v: V,
        reduce: impl FnOnce(&mut Self, V) -> Option<V>,
    ) -> Option<V> {
        let mut suffix = smallvec::SmallVec::<[V; 4]>::new();
        while self.vals().has_proj(v) {
            suffix.push(v);
            v = match self.vals().spine(v) {
                Spine::Apps { fun, .. } => fun,
                Spine::Proj { prev, .. } => prev,
                Spine::Empty => unreachable!(),
            };
        }
        let mut cur = reduce(self, v)?;
        for s in suffix.into_iter().rev() {
            cur = match self.vals().spine(s) {
                Spine::Apps { args, .. } => {
                    let xs: SpineArgs = args.map(|i| self.vals().arg(i)).collect();
                    self.apply_many(depth, cur, &xs)
                }
                Spine::Proj { name, idx, .. } => self.do_proj(depth, name, idx, cur),
                Spine::Empty => unreachable!(),
            };
        }
        Some(cur)
    }

    pub(crate) fn unfold_value_for_conv(&mut self, depth: u32, v: V, other: V) -> V {
        let native = !self.value_has_free_bvar(v) && !self.value_has_free_bvar(other);
        self.unfold_value(depth, v, native)
    }

    fn unfold_value(&mut self, depth: u32, v: V, native: bool) -> V {
        if let Value::Unfold {
            head,
            spine,
            head_value,
        } = self.val(v)
        {
            let head_value_node = head_value;
            let arithmetic =
                self.nat_extension && self.ctx.export_file.nat_red(head.name).is_some();
            let symbolic = arithmetic
                && !native
                && !matches!(
                    self.ctx.export_file.nat_red(head.name),
                    Some(crate::term::name::NatRed::Shl | crate::term::name::NatRed::Shr)
                );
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
            if arithmetic
                && !symbolic
                && let Some(args) = self.vals().spine_apps(spine)
                && let Some(r) = self.do_nat_red(depth, head.name, &args)
            {
                self.vals_mut().set_step(v, r);
                return r;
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
            let cur = self
                .reduce_projected(depth, spine, |tc, f| {
                    let args = tc.vals().spine_apps(f).expect("unprojected spine");
                    Some(tc.apply_many(depth, head_value, &args))
                })
                .expect("unfolded head");
            if symbolic {
                self.tc_cache.arithmetic_delta_cache.insert(v, cur);
            } else {
                self.vals_mut().set_step(v, cur);
            }
            return cur;
        }
        v
    }

    pub(crate) fn iota_ready(&self, mut v: V) -> bool {
        let Some(Eliminator::Rec(rec, _)) = self.eliminator(v) else {
            return false;
        };
        while self.vals().has_proj(v) {
            v = match self.vals().spine(v) {
                Spine::Apps { fun, .. } => fun,
                Spine::Proj { prev, .. } => prev,
                Spine::Empty => unreachable!(),
            };
        }
        let Some(args) = self.vals().arguments(v) else {
            return false;
        };
        args.get(rec.major_idx()).is_some_and(|&major| {
            let m = self.known_whnf(major).unwrap_or(major);
            matches!(self.vals().kind(m), VT::NatLit | VT::Const(ConstKind::Ctor))
                || !self.vals().has_free_bvar(m)
        })
    }

    pub(crate) fn iota_value(&mut self, depth: u32, v: V) -> Option<V> {
        self.iota_value_go(depth, v, true)
    }

    fn iota_value_go(&mut self, depth: u32, v: V, speculative: bool) -> Option<V> {
        match self.iota_step(depth, v) {
            ForceStep::Reduced(r) => Some(r),
            ForceStep::Done => None,
            ForceStep::Descend(major, rule, args) => {
                let major = self.try_force(depth, major, speculative)?;
                self.fire(depth, v, rule, &args, major)
            }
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
        if rec.rec_rules.is_empty() {
            return None;
        }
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
            .or_else(|| self.eta_fields(depth, major, rec))?;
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

    fn eta_fields(
        &mut self,
        depth: u32,
        major: V,
        rec: &RecursorData,
    ) -> Option<(NameId, SpineArgs)> {
        let [rule] = &*rec.rec_rules else { return None };
        if !rec.large_elim || rec.num_indices != 0 || !self.vals().is_neutral(major) {
            return None;
        }
        let ctor = self.env.get_constructor(rule.ctor_name)?;
        let name = ctor.inductive_name;
        self.env.get_structure(name)?;
        let fields = (0..ctor.num_fields)
            .map(|i| {
                if matches!(self.vals().kind(major), VT::StrLit | VT::ByteArrayLit) {
                    self.do_proj(depth, name, i, major)
                } else {
                    self.vals_mut().proj(major, name, i)
                }
            })
            .collect();
        Some((rule.ctor_name, fields))
    }

    fn try_k_reduce(&mut self, depth: u32, major: V, rec: &RecursorData) -> Option<V> {
        if !rec.is_k {
            return None;
        }
        if !self.vals().is_neutral(major) && self.vals().kind(major) != VT::Proof {
            return None;
        }
        let major_ty = self.neutral_type(depth, major);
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
        let new_ty = self.neutral_type(depth, new_ctor);
        if !self.conv_types_at(depth, major_ty_f, new_ty) {
            return None;
        }
        Some(new_ctor)
    }

    fn major_to_ctor(&mut self, depth: u32, major: V) -> Option<V> {
        match self.val(major) {
            Value::NatLit { lit, .. } => self.nat_lit_to_ctor_val(depth, lit),
            Value::Rigid {
                head: RigidHead::StrLit(lit),
                ..
            } if self.ctx.export_file.format == ExportFormat::V31 && self.vals().is_head(major) => {
                self.str_lit_to_ctor_val(depth, lit)
            }
            _ => None,
        }
    }

    pub(crate) fn str_lit_to_ctor_val(&mut self, depth: u32, s: StrId) -> Option<V> {
        let ctor_expr = self.ctx.str_lit_to_constructor(s)?;
        let empty = EMPTY_ENV;
        let v = self.eval(depth, empty, ctor_expr);
        Some(self.force_all(depth, v))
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
        if Some(qmk_head) != cache.quot_mk {
            return None;
        }
        let &[_, _, last] = self.vals().arguments(qmk_spine)? else {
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
        if matches!(kind, NatRed::ByteArraySize | NatRed::ByteArrayGetAsNat) {
            let (array, index) = match (kind, args) {
                (NatRed::ByteArraySize, [array]) => (*array, None),
                (NatRed::ByteArrayGetAsNat, [array, i]) => (*array, Some(*i)),
                _ => return None,
            };
            let array = if deep {
                self.force_all(depth, array)
            } else {
                array
            };
            let Value::Rigid {
                head: RigidHead::ByteArrayLit(lit),
                ..
            } = self.val(array)
            else {
                return None;
            };
            if !self.vals().is_head(array) {
                return None;
            }
            let result = if let Some(i) = index {
                let i = self.value_to_bignum_at(depth, i, deep)?;
                let bytes = self.ctx.byte_array(lit);
                BigUint::from(
                    usize::try_from(i)
                        .ok()
                        .and_then(|i| bytes.get(i))
                        .copied()
                        .unwrap_or(0),
                )
            } else {
                BigUint::from(self.ctx.byte_array(lit).len())
            };
            return self.mk_natlit_val(result);
        }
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
            let arg = if deep && matches!(kind, NatRed::Shl | NatRed::Shr) {
                self.force_all(depth, args[0])
            } else {
                args[0]
            };
            let x = self.value_to_bignum_at(depth, arg, deep)?;
            let y = self.value_to_bignum_at(depth, args[1], deep)?;
            (x, y)
        };
        match kind {
            NatRed::Add => self.mk_natlit_val(x + y),
            NatRed::Sub => self.mk_natlit_val(nat_sub(x, y)),
            NatRed::Mul => self.mk_natlit_val(x * y),
            NatRed::Pow => {
                let exp =
                    u32::try_from(y).unwrap_or_else(|_| reject!("Nat.pow exponent exceeds u32"));
                self.mk_natlit_val(x.pow(exp))
            }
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
            NatRed::Succ | NatRed::ByteArraySize | NatRed::ByteArrayGetAsNat => unreachable!(),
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
                        && let Some(&[a]) = self.vals().arguments(spine)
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
