// SPDX-FileCopyrightText: 2026 Jeremy Chen
// SPDX-License-Identifier: Apache-2.0

use crate::checker::cache::{Probe, memo};
use crate::checker::env::{Declar, ReducibilityHint};
use crate::checker::tc::TypeChecker;
use crate::checker::value::{
    Codomain, ConstKind, E, EMPTY_ENV, EnvView, Fibre, RigidHead, S, Spine, UnfoldHead, V, VT,
    Value,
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
        if !self.tc_cache.probe.spend() {
            return false;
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
        self.tc_cache.probe != Probe::Exhausted && self.unify_cold(depth, t, t2)
    }

    fn unify_direct(&mut self, depth: u32, t: V, t2: V) -> bool {
        match (self.val(t), self.val(t2)) {
            (Value::Sort { level: lx, .. }, Value::Sort { level: ly, .. }) => {
                self.ctx.eq_antisymm(lx, ly)
            }
            (Value::NatLit { lit: px, .. }, Value::NatLit { lit: py, .. }) => px == py,
            (
                Value::Rigid {
                    head: RigidHead::StrLit(a),
                    spine: x,
                },
                Value::Rigid {
                    head: RigidHead::StrLit(b),
                    spine: y,
                },
            ) => a == b && self.unify_spine(depth, x, y, false),
            (
                Value::Rigid {
                    head: RigidHead::ByteArrayLit(a),
                    spine: x,
                },
                Value::Rigid {
                    head: RigidHead::ByteArrayLit(b),
                    spine: y,
                },
            ) => a == b && self.unify_spine(depth, x, y, false),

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
                if dx == dy
                    && let (Codomain::Eval(bx), Codomain::Eval(by)) = (bx, by)
                    && bx.body == by.body
                    && self.envs_ptr_equal(bx.env, by.env)
                {
                    return true;
                }
                if !self.unify(depth, dx, dy) {
                    return false;
                }
                let fresh = self.mk_bvar_hc(depth, dx);
                let vx = self.apply_codomain(depth + 1, bx, fresh);
                let vy = self.apply_codomain(depth + 1, by, fresh);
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
                let vx = self.apply_closure(depth + 1, bx, fresh);
                let vy = self.apply_closure(depth + 1, by, fresh);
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
        let mut segments = smallvec::SmallVec::<[_; 2]>::new();
        while x != y {
            match (self.vals().spine(x), self.vals().spine(y)) {
                (Spine::Empty, Spine::Empty) => break,
                (Spine::Apps { fun: f, args: a }, Spine::Apps { fun: g, args: b })
                    if a.len() == b.len() =>
                {
                    segments.push((f, a, b));
                    x = f;
                    y = g;
                }
                (
                    Spine::Proj {
                        prev: f,
                        name: a,
                        idx: i,
                    },
                    Spine::Proj {
                        prev: g,
                        name: b,
                        idx: j,
                    },
                ) if a == b && i == j => {
                    x = f;
                    y = g;
                }
                _ => return false,
            }
        }
        let mut decided = true;
        for (f, a, b) in segments.into_iter().rev() {
            let start = a.start;
            let mut cursor = None;
            for (i, j) in a.zip(b) {
                let u = self.vals().arg(i);
                let v = self.vals().arg(j);
                if u == v || self.argument_fibre(depth, f, start..i, &mut cursor) == Fibre::Proof {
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
        }
        decided
    }

    fn unfold_ordered(&mut self, depth: u32, x: V, y: V, first: Side, both: bool) -> bool {
        let (a, b) = match first {
            Side::Left => (x, y),
            Side::Right => (y, x),
        };
        let mut next_b = if !both && self.vals().has_proj(b) && self.iota_ready(b) {
            self.iota_or_self(depth, b)
        } else {
            b
        };
        let next_a = if next_b == b {
            self.unfold_value_for_conv(depth, a, b)
        } else {
            a
        };
        if next_a == a && both {
            next_b = self.unfold_value_for_conv(depth, b, a);
        }
        if next_a == a && next_b == b {
            return false;
        }
        match first {
            Side::Left => self.unify(depth, next_a, next_b),
            Side::Right => self.unify(depth, next_b, next_a),
        }
    }

    fn unfold_pair(&mut self, depth: u32, t: V, t2: V) -> bool {
        let v1 = self.unfold_value_for_conv(depth, t, t2);
        let v2 = self.unfold_value_for_conv(depth, t2, t);
        if v1 == t && v2 == t2 {
            return false;
        }
        self.unify(depth, v1, v2)
    }

    fn unify_iota(&mut self, depth: u32, t: V, t2: V, heads_match: bool) -> bool {
        let left = self.iota_ready(t);
        let right = self.iota_ready(t2);
        if heads_match
            && ((!left && !right) || (self.vals().has_proj(t) && self.vals().has_proj(t2)))
            && self.unify_spine(depth, t, t2, true)
        {
            return true;
        }
        let (v1, v2) = if left == right {
            (self.iota_or_self(depth, t), self.iota_or_self(depth, t2))
        } else if left {
            self.iota_value(depth, t)
                .map_or_else(|| (t, self.iota_or_self(depth, t2)), |v| (v, t2))
        } else {
            self.iota_value(depth, t2)
                .map_or_else(|| (self.iota_or_self(depth, t), t2), |v| (t, v))
        };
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

    fn partial_eta(&self, v: V) -> bool {
        let Some((name, _)) = self.vals().constant_head(v) else {
            return false;
        };
        let nargs = self.vals().spine_len(v) as usize;
        match self.env.get_declar(name) {
            Some(Declar::Constructor(c)) => {
                nargs < usize::from(c.num_params) + usize::from(c.num_fields)
                    && self.env.get_structure(c.inductive_name).is_some()
            }
            Some(Declar::Recursor(r)) => {
                nargs <= r.major_idx()
                    && r.large_elim
                    && (r.is_k
                        || r.get_major_induct(&self.ctx)
                            .is_some_and(|n| self.env.get_structure(n).is_some()))
            }
            _ => false,
        }
    }

    fn unit_like(&mut self, depth: u32, ty: V) -> bool {
        memo!(self.tc_cache.unit_like, ty, self.unit_like_core(depth, ty))
    }

    fn unit_like_core(&mut self, mut depth: u32, mut ty: V) -> bool {
        loop {
            ty = self.force_all(depth, ty);
            let Value::Pi { domain, body } = self.val(ty) else {
                break;
            };
            let fresh = self.mk_bvar_hc(depth, domain);
            depth += 1;
            ty = self.apply_codomain(depth, body, fresh);
        }
        let Some((name, levels, params)) = self.vals().as_inductive_app(ty) else {
            return false;
        };
        let Some(ind) = self.env.get_structure(name) else {
            return false;
        };
        let ctor = ind.all_ctor_names[0];
        let fields = self.env.get_constructor(ctor).unwrap().num_fields;
        let mut field_ty = self.constructor_fields(depth, ctor, levels, &params);
        for _ in 0..fields {
            let (domain, body) = field_ty.binder(self, depth);
            let d = domain.force(self, depth);
            if !self.is_prop_type(depth, d) && !self.unit_like(depth, d) {
                return false;
            }
            let fresh = self.mk_bvar_hc(depth, d);
            depth += 1;
            field_ty = self.instantiate(depth, body, fresh);
        }
        true
    }

    fn unify_cold(&mut self, depth: u32, x: V, y: V) -> bool {
        match (self.val(x), self.val(y)) {
            (Value::Lam { body, .. }, _) if self.vals().kind(y) != VT::Lam => {
                let domain = self.lam_domain(depth, x);
                let fresh = self.mk_bvar_hc(depth, domain);
                let lhs = self.apply_closure(depth + 1, body, fresh);
                let rhs = self.apply(depth + 1, y, fresh);
                return self.unify(depth + 1, lhs, rhs);
            }
            (_, Value::Lam { body, .. }) if self.vals().kind(x) != VT::Lam => {
                let domain = self.lam_domain(depth, y);
                let fresh = self.mk_bvar_hc(depth, domain);
                let lhs = self.apply(depth + 1, x, fresh);
                let rhs = self.apply_closure(depth + 1, body, fresh);
                return self.unify(depth + 1, lhs, rhs);
            }
            _ => {}
        }
        if [x, y].iter().any(|&v| !self.vals().is_neutral(v)) {
            return false;
        }
        let xt = self.neutral_type(depth, x);
        let ty = self.force_all(depth, xt);
        if self.unit_like(depth, ty) {
            let yt = self.neutral_type(depth, y);
            return self.unify(depth, xt, yt);
        }
        if let Value::Pi { domain, .. } = self.val(ty) {
            if !self.partial_eta(x) && !self.partial_eta(y) {
                return false;
            }
            let yt = self.neutral_type(depth, y);
            if !self.unify(depth, xt, yt) {
                return false;
            }
            let fresh = self.mk_bvar_hc(depth, domain);
            let lhs = self.apply(depth + 1, x, fresh);
            let rhs = self.apply(depth + 1, y, fresh);
            return self.unify(depth + 1, lhs, rhs);
        }
        let Some((name, levels, params)) = self.vals().as_inductive_app(ty) else {
            return false;
        };
        let Some(ind) = self.env.get_structure(name) else {
            return false;
        };
        if params.len() != usize::from(ind.num_params) {
            return false;
        }
        let ctor = ind.all_ctor_names[0];
        let Some(fields) = self.env.get_constructor(ctor).map(|c| c.num_fields) else {
            return false;
        };
        let yt = self.neutral_type(depth, y);
        if !self.unify(depth, xt, yt) {
            return false;
        }
        let start = params.len();
        let [left, right] = [x, y].map(|v| {
            let args = self
                .vals()
                .as_ctor_app(v)
                .filter(|(c, args)| *c == ctor && args.len() == start + usize::from(fields));
            move |tc: &mut Self, i: u16| match &args {
                Some((_, args)) => args[start + usize::from(i)],
                None => tc.do_proj(depth, name, i, v),
            }
        });
        let mut ty = self.constructor_fields(depth, ctor, levels, &params);
        for i in 0..fields {
            let (domain, body) = ty.binder(self, depth);
            let d = domain.force(self, depth);
            let proof = self.is_prop_type(depth, d);
            let next = i + 1 < fields;
            let lhs = if proof && (!next || self.ignores_argument(body)) {
                self.placeholder()
            } else {
                left(self, i)
            };
            if !proof {
                let rhs = right(self, i);
                if !self.unify(depth, lhs, rhs) {
                    return false;
                }
            }
            if next {
                ty = self.instantiate(depth, body, lhs);
            }
        }
        true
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
                    && let Some(&[a]) = self.vals().arguments(spine)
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
                let cod = self.apply_codomain(depth + 1, body, fresh);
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
                let t = self.neutral_type(depth, ty);
                match self.force_all_val(depth, t) {
                    Value::Sort { level } => Some(level),
                    _ => None,
                }
            }
            _ => None,
        }
    }
}
