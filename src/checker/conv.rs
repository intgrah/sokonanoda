// SPDX-FileCopyrightText: 2026 Jeremy Chen
// SPDX-License-Identifier: Apache-2.0

use crate::checker::cache::Probe;
use crate::checker::env::{Declar, ReducibilityHint};
use crate::checker::tc::TypeChecker;
use crate::checker::value::{
    ConstKind, E, EMPTY_ENV, Elim, EnvView, Fibre, RigidHead, S, Spine, UnfoldHead, V, VT, Value,
};
use crate::term::id::{ExprId, LevelId, NameId};

#[derive(Clone, Copy)]
enum Side {
    Left,
    Right,
}

impl TypeChecker<'_, '_> {
    pub(crate) fn def_eq_core(&mut self, x: ExprId, y: ExprId) -> bool {
        let depth = 0u32;
        let env = EMPTY_ENV;
        let vx = self.eval(depth, env, x);
        let vy = self.eval(depth, env, y);
        self.conv_types_at(depth, vx, vy)
    }

    fn with_probe<R>(&mut self, probe: Probe, f: impl FnOnce(&mut Self) -> R) -> (R, Probe) {
        let outer = std::mem::replace(&mut self.tc_cache.probe, probe);
        let value = f(self);
        (value, std::mem::replace(&mut self.tc_cache.probe, outer))
    }

    #[inline]
    pub(crate) fn conv_types_at(&mut self, depth: u32, a: V, b: V) -> bool {
        a == b
            || self
                .with_probe(Probe::Unlimited, |s| s.unify_general(depth, a, b))
                .0
    }

    #[inline]
    fn envs_ptr_equal(&self, e1: E, e2: E) -> bool {
        let mut a = e1;
        let mut b = e2;
        loop {
            if a == b {
                return true;
            }
            match (self.vals().env_view(a), self.vals().env_view(b)) {
                (EnvView::Nil, EnvView::Nil) => {
                    return self.vals().env_lsub(a) == self.vals().env_lsub(b);
                }
                (EnvView::Cons { v: va, parent: pa }, EnvView::Cons { v: vb, parent: pb }) => {
                    if va != vb {
                        return false;
                    }
                    a = pa;
                    b = pb;
                }
                _ => return false,
            }
        }
    }

    #[inline]
    fn unify(&mut self, depth: u32, x: V, y: V) -> bool {
        if x == y {
            return true;
        }
        self.unify_general(depth, x, y)
    }

    #[inline]
    fn unify_general(&mut self, depth: u32, x: V, y: V) -> bool {
        let (kx, ky) = (self.vals().kind(x), self.vals().kind(y));
        let neg_eligible = kx != VT::Lam && ky != VT::Lam;
        let cache_key = if x < y { (x, y) } else { (y, x) };
        if self.tc_cache.conv_cache_pos.contains(&cache_key) {
            return true;
        }
        if neg_eligible && self.tc_cache.conv_cache_neg.contains(&cache_key) {
            return false;
        }
        match &mut self.tc_cache.probe {
            Probe::Unlimited => {}
            Probe::Remaining(0) | Probe::Exhausted => {
                self.tc_cache.probe = Probe::Exhausted;
                return false;
            }
            Probe::Remaining(n) => *n -= 1,
        }
        let result = self.unify_no_cache(depth, x, y);
        if result {
            self.tc_cache.conv_cache_pos.insert(cache_key);
        } else if neg_eligible && self.tc_cache.probe != Probe::Exhausted {
            self.tc_cache.conv_cache_neg.insert(cache_key);
        }
        result
    }

    const PROBE_CAP: u32 = 2048;

    fn unify_no_cache(&mut self, depth: u32, t: V, t2: V) -> bool {
        if let Some(r) = self.conv_nat(depth, t, t2) {
            return r;
        }
        if self.unify_direct(depth, t, t2) {
            return true;
        }
        self.unify_cold(depth, t, t2)
    }

    fn unify_direct(&mut self, depth: u32, t: V, t2: V) -> bool {
        match (self.val(t), self.val(t2)) {
            (Value::Sort { level: lx, .. }, Value::Sort { level: ly, .. }) => {
                self.ctx.eq_antisymm(lx, ly)
            }
            (Value::NatLit { lit: px, .. }, Value::NatLit { lit: py, .. }) => px == py,
            (Value::StrLit { lit: px, .. }, Value::StrLit { lit: py, .. }) => px == py,

            (
                Value::Rigid {
                    head: RigidHead::BVar(a, _),
                    spine: sx,
                },
                Value::Rigid {
                    head: RigidHead::BVar(b, _),
                    spine: sy,
                },
            ) => a == b && self.unify_spine(depth, sx, sy, false),
            (
                Value::Rigid {
                    head: RigidHead::Const(kx, nx, lx),
                    spine: sx,
                },
                Value::Rigid {
                    head: RigidHead::Const(ky, ny, ly),
                    spine: sy,
                },
            ) if kx == ky => {
                let heads_match = nx == ny && self.ctx.eq_antisymm_many(lx, ly);
                if matches!(kx, ConstKind::Recursor | ConstKind::Quot) {
                    return self.unify_iota(depth, t, t2, heads_match);
                }
                if !heads_match {
                    return false;
                }
                self.unify_spine(depth, sx, sy, false)
            }

            (
                Value::Pi {
                    domain: dx,
                    body: bx,
                    ..
                },
                Value::Pi {
                    domain: dy,
                    body: by,
                    ..
                },
            ) => {
                if bx.body == by.body
                    && dx == dy
                    && bx.ctx == by.ctx
                    && self.envs_ptr_equal(bx.env, by.env)
                {
                    return true;
                }
                if !self.unify(depth, dx, dy) {
                    return false;
                }
                let fresh = self.mk_bvar_hc(depth, dx);
                let vx = self.apply_closure(depth + 1, bx, fresh, Some(dx));
                let vy = self.apply_closure(depth + 1, by, fresh, Some(dx));
                self.unify(depth + 1, vx, vy)
            }

            (Value::Lam { body: bx, .. }, Value::Lam { body: by, .. }) => {
                let dx = self.lam_domain(depth, t);
                let dy = self.lam_domain(depth, t2);
                if bx.body == by.body && dx == dy && self.envs_ptr_equal(bx.env, by.env) {
                    return true;
                }
                if !self.unify(depth, dx, dy) {
                    return false;
                }
                let fresh = self.mk_bvar_hc(depth, dx);
                let vx = self.apply_closure(depth + 1, bx, fresh, None);
                let vy = self.apply_closure(depth + 1, by, fresh, None);
                self.unify(depth + 1, vx, vy)
            }

            (
                Value::Unfold {
                    head:
                        UnfoldHead {
                            name: nx,
                            levels: lx,
                        },
                    spine: sx,
                    ..
                },
                Value::Unfold {
                    head:
                        UnfoldHead {
                            name: ny,
                            levels: ly,
                        },
                    spine: sy,
                    ..
                },
            ) => {
                let heads_match = nx == ny && self.ctx.eq_antisymm_many(lx, ly);
                if heads_match {
                    return self.unify_spine(depth, sx, sy, true) || self.unfold_pair(depth, t, t2);
                }
                let lh = self.unfold_hint(nx);
                let rh = self.unfold_hint(ny);
                if lh.is_lt(rh) {
                    self.unfold_ordered(depth, t, t2, Side::Right, true)
                } else if rh.is_lt(lh) {
                    self.unfold_ordered(depth, t, t2, Side::Left, true)
                } else {
                    self.unfold_pair(depth, t, t2)
                }
            }
            (Value::Unfold { .. }, _) => self.unfold_ordered(depth, t, t2, Side::Left, false),
            (_, Value::Unfold { .. }) => self.unfold_ordered(depth, t, t2, Side::Right, false),

            (
                Value::Rigid {
                    head: RigidHead::Const(ConstKind::Recursor | ConstKind::Quot, ..),
                    ..
                },
                _,
            ) => {
                if let Some(v1) = self.iota_value(depth, t) {
                    return self.unify(depth, v1, t2);
                }
                if matches!(
                    self.vals().kind(t2),
                    VT::Const(ConstKind::Recursor | ConstKind::Quot)
                ) && let Some(v2) = self.iota_value(depth, t2)
                {
                    return self.unify(depth, t, v2);
                }
                false
            }
            (
                _,
                Value::Rigid {
                    head: RigidHead::Const(ConstKind::Recursor | ConstKind::Quot, ..),
                    ..
                },
            ) => {
                if let Some(v2) = self.iota_value(depth, t2) {
                    return self.unify(depth, t, v2);
                }
                false
            }

            _ => false,
        }
    }

    fn unify_spine(&mut self, depth: u32, mut x: S, mut y: S, speculative: bool) -> bool {
        if self.vals().spine_len(x) != self.vals().spine_len(y) {
            return false;
        }
        let mut args = smallvec::SmallVec::<[(V, V, V); 8]>::new();
        while x != y {
            match (self.vals().spine(x), self.vals().spine(y)) {
                (Spine::Empty, Spine::Empty) => break,
                (Spine::Snoc { prev: f, elim: a }, Spine::Snoc { prev: g, elim: b }) => {
                    if a != b {
                        let (Elim::App(u), Elim::App(v)) = (a, b) else {
                            return false;
                        };
                        args.push((f, u, v));
                    }
                    x = f;
                    y = g;
                }
                _ => return false,
            }
        }
        let Some(&(last, _, _)) = args.first() else {
            return true;
        };
        let domains = self.telescope(last);
        let mut decided = true;
        for (f, u, v) in args.into_iter().rev() {
            if self.argument_fibre(depth, f, domains) == Fibre::Proof {
                continue;
            }
            if speculative && self.tc_cache.probe == Probe::Unlimited {
                match self.with_probe(Probe::Remaining(Self::PROBE_CAP), |tc| {
                    tc.unify(depth, u, v)
                }) {
                    (_, Probe::Exhausted) => decided = false,
                    (false, _) => return false,
                    (true, _) => {}
                }
            } else if !self.unify(depth, u, v) {
                return false;
            }
        }
        decided
    }

    fn unfold_ordered(&mut self, depth: u32, x: V, y: V, first: Side, both: bool) -> bool {
        let (a, b) = match first {
            Side::Left => (x, y),
            Side::Right => (y, x),
        };
        let mut next_a = self.unfold_value_for_conv(depth, a, b, false);
        let mut next_b = b;
        if next_a == a && both {
            next_b = self.unfold_value_for_conv(depth, b, a, false);
        }
        if next_a == a && next_b == b {
            next_a = self.unfold_value_for_conv(depth, a, b, true);
            if next_a == a {
                return false;
            }
        }
        match first {
            Side::Left => self.unify(depth, next_a, next_b),
            Side::Right => self.unify(depth, next_b, next_a),
        }
    }

    fn unfold_pair(&mut self, depth: u32, t: V, t2: V) -> bool {
        let v1 = self.unfold_value_for_conv(depth, t, t2, false);
        let v2 = self.unfold_value_for_conv(depth, t2, t, false);
        if v1 == t && v2 == t2 {
            let f1 = self.unfold_value_for_conv(depth, t, t2, true);
            let f2 = self.unfold_value_for_conv(depth, t2, t, true);
            if f1 == t && f2 == t2 {
                return false;
            }
            return self.unify(depth, f1, f2);
        }
        self.unify(depth, v1, v2)
    }

    fn unify_iota(&mut self, depth: u32, t: V, t2: V, heads_match: bool) -> bool {
        if heads_match && self.unify_spine(depth, t, t2, true) {
            return true;
        }
        let v1 = self.iota_or_self(depth, t);
        let v2 = self.iota_or_self(depth, t2);
        let progressed = v1 != t || v2 != t2;
        if progressed {
            return self.unify(depth, v1, v2);
        }
        heads_match && self.unify_spine(depth, t, t2, false)
    }

    fn iota_or_self(&mut self, depth: u32, v: V) -> V {
        self.iota_value(depth, v).unwrap_or(v)
    }

    fn unfold_hint(&mut self, name: NameId) -> ReducibilityHint {
        match self.env.get_declar(name) {
            Some(Declar::Definition { hint, .. }) => *hint,
            _ => ReducibilityHint::Opaque,
        }
    }

    fn unify_cold(&mut self, depth: u32, x: V, y: V) -> bool {
        match (self.val(x), self.val(y)) {
            (Value::Lam { body, .. }, _) if self.vals().kind(y) != VT::Lam => {
                let domain = self.lam_domain(depth, x);
                let fresh = self.mk_bvar_hc(depth, domain);
                let lhs = self.apply_closure(depth + 1, body, fresh, None);
                let rhs = self.apply(depth + 1, y, fresh);
                return self.unify(depth + 1, lhs, rhs);
            }
            (_, Value::Lam { body, .. }) if self.vals().kind(x) != VT::Lam => {
                let domain = self.lam_domain(depth, y);
                let fresh = self.mk_bvar_hc(depth, domain);
                let lhs = self.apply(depth + 1, x, fresh);
                let rhs = self.apply_closure(depth + 1, body, fresh, None);
                return self.unify(depth + 1, lhs, rhs);
            }
            _ => {}
        }
        self.try_struct_eta(depth, x, y)
    }

    fn try_struct_eta(&mut self, depth: u32, x: V, y: V) -> bool {
        let xt = self.value_type_opt(depth, x);
        let yt = self.value_type_opt(depth, y);
        let (Some(xt), Some(yt)) = (xt, yt) else {
            return false;
        };
        for ty in [xt, yt] {
            let ty_f = self.force_all(depth, ty);
            if let Value::Rigid {
                head: RigidHead::Const(ConstKind::Inductive, ind_name, _),
                ..
            } = self.val(ty_f)
                && self.can_be_struct_memo(ind_name)
            {
                if !self.unify(depth, xt, yt) {
                    return false;
                }
                return self.is_unit_inductive(ind_name)
                    || self.try_eta_struct_v(depth, ind_name, x, y)
                    || self.try_eta_struct_v(depth, ind_name, y, x);
            }
        }
        false
    }

    fn value_type_opt(&mut self, depth: u32, v: V) -> Option<V> {
        match self.val(v) {
            Value::Pi { .. } | Value::Lam { .. } => None,
            _ => Some(self.value_type(depth, v)),
        }
    }

    fn try_eta_struct_v(&mut self, depth: u32, ind_name: NameId, x: V, y: V) -> bool {
        let Value::Rigid {
            head: RigidHead::Const(ConstKind::Ctor, yname, _),
            spine: yspine,
            ..
        } = self.val(y)
        else {
            return false;
        };
        let Some((num_params, num_fields, inductive_name)) = self.ctor_shape(yname) else {
            return false;
        };
        if inductive_name != ind_name {
            return false;
        }
        if self.vals().spine_len(yspine) != u32::from(num_params) + u32::from(num_fields) {
            return false;
        }
        let mut fields = smallvec::SmallVec::<[(V, V); 8]>::new();
        let mut cur = yspine;
        for _ in 0..num_fields {
            let Spine::Snoc {
                prev,
                elim: Elim::App(arg),
            } = self.vals().spine(cur)
            else {
                return false;
            };
            fields.push((prev, arg));
            cur = prev;
        }
        let domains = self.telescope(yspine);
        for (i, (prefix, rhs)) in (0..num_fields).zip(fields.into_iter().rev()) {
            if self.argument_fibre(depth, prefix, domains) == Fibre::Data {
                let proj = self.do_proj(depth, ind_name, i, x);
                if !self.unify(depth, proj, rhs) {
                    return false;
                }
            }
        }
        true
    }

    fn is_unit_inductive(&self, ind_name: NameId) -> bool {
        let Some(ind) = self.env.get_structure(ind_name) else {
            return false;
        };
        let Some(ctor) = self.env.get_constructor(ind.all_ctor_names[0]) else {
            return false;
        };
        ctor.num_fields == 0
    }

    fn conv_nat(&mut self, depth: u32, x: V, y: V) -> Option<bool> {
        if !self.may_be_nat(x) && !self.may_be_nat(y) {
            return None;
        }
        if self.vals().kind(x) == VT::NatLit && self.vals().kind(y) == VT::NatLit {
            return None;
        }
        let xz = self.value_is_nat_zero(x);
        let yz = self.value_is_nat_zero(y);
        if xz && yz {
            return Some(true);
        }
        let px = self.value_nat_pred(x);
        let py = self.value_nat_pred(y);
        match (px, py) {
            (Some(a), Some(b)) => Some(self.unify(depth, a, b)),
            _ => None,
        }
    }

    fn may_be_nat(&self, v: V) -> bool {
        match self.vals().kind(v) {
            VT::NatLit => true,
            VT::Const(ConstKind::Ctor) => {
                let name = self.vals().head_name(v);
                let nc = &self.ctx.export_file.name_cache;
                Some(name) == nc.nat_zero || Some(name) == nc.nat_succ
            }
            _ => false,
        }
    }

    fn value_is_nat_zero(&self, v: V) -> bool {
        match self.val(v) {
            Value::Rigid {
                head: RigidHead::Const(ConstKind::Ctor, name, _),
                spine,
                ..
            } => {
                Some(name) == self.ctx.export_file.name_cache.nat_zero && self.vals().is_head(spine)
            }
            Value::NatLit { lit, .. } => num_traits::Zero::is_zero(self.ctx.bignum(lit)),
            _ => false,
        }
    }

    fn value_nat_pred(&mut self, v: V) -> Option<V> {
        match self.val(v) {
            Value::Rigid {
                head: RigidHead::Const(ConstKind::Ctor, name, _),
                spine,
                ..
            } => {
                if Some(name) == self.ctx.export_file.name_cache.nat_succ
                    && let Spine::Snoc { prev, elim, .. } = self.vals().spine(spine)
                    && self.vals().is_head(prev)
                    && let Elim::App(a) = elim
                {
                    return Some(a);
                }
                None
            }
            Value::NatLit { lit, .. } => {
                use num_traits::Zero;
                let n = self.ctx.bignum(lit).clone();
                if n.is_zero() {
                    return None;
                }
                let pred = self.ctx.alloc_bignum(n - 1u8)?;
                Some(self.mk_natlit_hc(pred))
            }
            _ => None,
        }
    }

    pub(crate) fn level_of_type(&mut self, depth: u32, ty: V) -> Option<LevelId> {
        match self.val(ty) {
            Value::Sort { level } => Some(self.ctx.succ(level)),
            Value::Pi { domain, body, .. } => {
                let l_dom = self.level_of_type(depth, domain)?;
                let fresh = self.mk_bvar_hc(depth, domain);
                let cod = self.apply_closure(depth + 1, body, fresh, Some(domain));
                let cod_f = self.force_all(depth + 1, cod);
                let l_cod = self.level_of_type(depth + 1, cod_f)?;
                Some(self.ctx.imax(l_dom, l_cod))
            }
            neutral @ (Value::Rigid { .. } | Value::Unfold { .. }) => {
                if let Value::Rigid {
                    head: RigidHead::Const(ConstKind::Inductive, name, levels),
                    spine,
                } = neutral
                    && !self.vals().has_proj(spine)
                    && let Some(ind) = self.env.get_inductive(name)
                    && self.vals().spine_len(spine)
                        == u32::from(ind.num_params) + u32::from(ind.num_indices)
                    && let Some(level) = ind.sort
                {
                    return Some(self.ctx.subst_level(level, ind.info.uparams, levels));
                }
                let t = self.value_type(depth, ty);
                match self.force_all_val(depth, t) {
                    Value::Sort { level } => Some(level),
                    _ => None,
                }
            }
            _ => None,
        }
    }
}
