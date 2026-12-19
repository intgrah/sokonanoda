// SPDX-FileCopyrightText: 2026 Jeremy Chen
// SPDX-License-Identifier: Apache-2.0

use super::InductiveCheckState;
use crate::checker::cache::memo;
use crate::checker::context::TcCtx;
use crate::checker::tc::TypeChecker;
use crate::checker::value::{
    Closure, Codomain, ConstKind, EMPTY_ENV, RigidHead, S, Spine, SpineArgs, V, Value,
};
use crate::outcome::{ensure, reject};
use crate::term::expr::Expr::{App, Const, Pi, Var};
use crate::term::hash::FxHashSet;
use crate::term::id::{ExprId, LevelsId, NameId};

impl<'x, 't: 'x> TypeChecker<'x, 't> {
    fn check_positivity1(&mut self, st: &InductiveCheckState, cursor: V, depth0: u32) {
        let mut depth = depth0;
        let mut cur = cursor;
        loop {
            cur = self.force_all(depth, cur);
            if !self.value_has_ind_occ(depth, cur, st.ind_consts.as_ref()) {
                return;
            }
            let Value::Pi { domain, body, .. } = self.val(cur) else {
                // We only need to know that it's a valid ind-app for SOMETHING in the block, since
                // this is only a binder in the constructor, not the end of the telescope.
                ensure!(self.inductive_application(st, depth, cur).is_some());
                return;
            };
            let (domain, body) = (domain, body);
            ensure!(
                !self.value_has_ind_occ(depth, domain, st.ind_consts.as_ref()),
                "non-positive occurrence"
            );
            let fresh = self.mk_bvar_hc(depth, domain);
            cur = self.apply_codomain(depth + 1, body, fresh);
            depth += 1;
        }
    }
    pub(super) fn inductive_indices(
        &mut self,
        st: &InductiveCheckState,
        depth: u32,
        result: V,
    ) -> Option<(usize, Vec<ExprId>)> {
        let (ind, args) = self.inductive_application(st, depth, result)?;
        let indices = args
            .into_iter()
            .skip(st.local_params.len())
            .map(|v| self.quote(depth, v))
            .collect();
        Some((ind, indices))
    }
    pub(super) fn inst_params_at(&mut self, e: ExprId, num_params: usize, depth: u16) -> ExprId {
        let n = u16::try_from(num_params).expect("parameter count exceeds u16");
        let substs: Vec<ExprId> = (0..n).map(|j| self.ctx.mk_var(depth + n - 1 - j)).collect();
        self.ctx.inst_open(e, substs.as_slice())
    }
    fn value_has_ind_occ(&mut self, depth: u32, v: V, haystack: &[ExprId]) -> bool {
        memo!(
            self.tc_cache.ind_occ_cache,
            v,
            match self.val(v) {
                Value::Proof { .. } => {
                    let term = self.representative(depth, v);
                    self.value_has_ind_occ(depth, term, haystack)
                }
                Value::Sort { .. } | Value::NatLit { .. } => false,
                Value::Rigid { head, spine, .. } => {
                    let head_hit = match head {
                        RigidHead::StrLit(_) | RigidHead::ByteArrayLit(_) => false,
                        RigidHead::BVar(_, ty) => self.value_has_ind_occ(depth, ty, haystack),
                        RigidHead::Const(_, n, _) => name_is_ind_occ(&self.ctx, n, haystack),
                    };
                    head_hit || self.spine_has_ind_occ(depth, spine, haystack)
                }
                Value::Unfold { head, spine, .. } => {
                    name_is_ind_occ(&self.ctx, head.name, haystack)
                        || self.spine_has_ind_occ(depth, spine, haystack)
                }
                Value::Lam { body, .. } => {
                    let dom = self.lam_domain(depth, v);
                    self.value_has_ind_occ(depth, dom, haystack)
                        || self.closure_has_ind_occ(depth, body, haystack)
                }
                Value::Pi { domain, body, .. } => {
                    self.value_has_ind_occ(depth, domain, haystack)
                        || match body {
                            Codomain::Eval(clo) => self.closure_has_ind_occ(depth, clo, haystack),
                            Codomain::Abstract { ty, .. } => {
                                self.value_has_ind_occ(depth + 1, ty, haystack)
                            }
                        }
                }
            }
        )
    }
    fn spine_has_ind_occ(&mut self, depth: u32, mut spine: S, haystack: &[ExprId]) -> bool {
        loop {
            spine = match self.vals().spine(spine) {
                Spine::Empty => return false,
                Spine::Proj { prev, .. } => prev,
                Spine::Apps { fun, mut args } => {
                    if args.any(|i| self.value_has_ind_occ(depth, self.vals().arg(i), haystack)) {
                        return true;
                    }
                    fun
                }
            };
        }
    }
    fn closure_has_ind_occ(&mut self, depth: u32, clo: Closure, haystack: &[ExprId]) -> bool {
        if has_ind_occ(&self.ctx, clo.body, haystack) {
            return true;
        }
        let nlb = self.ctx.loose(clo.body);
        let mask = self.ctx.mask(clo.body);
        for idx in 1..nlb {
            if (mask >> idx.min(63)) & 1 == 0 {
                continue;
            }
            if let Some(slot) = self.vals().env_lookup(clo.env, idx - 1)
                && self.value_has_ind_occ(depth, slot, haystack)
            {
                return true;
            }
        }
        false
    }
    fn is_bvar_at(&self, v: V, level: u32) -> bool {
        matches!(self.val(v), Value::Rigid { head: RigidHead::BVar(l, _), spine } if l == level && self.vals().is_head(spine))
    }
    pub(super) fn inductive_application(
        &mut self,
        st: &InductiveCheckState,
        depth: u32,
        v: V,
    ) -> Option<(usize, SpineArgs)> {
        let f = self.force_all(depth, v);
        let Value::Rigid {
            head: RigidHead::Const(ConstKind::Inductive, name, levels),
            spine,
            ..
        } = self.val(f)
        else {
            return None;
        };
        let pos = st
            .all_inductives_incl_specialized
            .iter()
            .position(|ind| ind.name == name)?;
        if !self.ctx.eq_antisymm_many(levels, st.uparams) {
            return None;
        }
        let num_params = st.local_params.len();
        if self.vals().spine_len(spine) as usize != num_params + st.local_indices[pos].len() {
            return None;
        }
        let args = self.vals().spine_apps(spine)?;
        for i in 0..num_params {
            if !self.is_bvar_at(
                args[i],
                u32::try_from(i).expect("parameter count exceeds u32"),
            ) {
                return None;
            }
        }
        for ix in &args[num_params..] {
            if self.value_has_ind_occ(depth, *ix, &st.ind_consts) {
                return None;
            }
        }
        Some((pos, args))
    }
    pub(crate) fn check_ctor(
        &mut self,
        st: &InductiveCheckState,
        parent_ind_name: NameId,
        ctor_type_cursor: ExprId,
    ) {
        let mut depth = 0u32;
        let mut env = EMPTY_ENV;
        let mut cur = self.value_of(ctor_type_cursor);
        for &param in &st.local_params {
            let Value::Pi { domain, body, .. } = self.val(cur) else {
                reject!("constructor type has fewer binders than the block parameters")
            };
            let expected = self.eval(depth, env, param);
            ensure!(self.conv_types_at(depth, domain, expected), "def_eq failed");
            let fresh = self.mk_bvar_hc(depth, domain);
            env = self.env_extend(env, fresh);
            cur = self.apply_codomain(depth + 1, body, fresh);
            depth += 1;
        }
        // Non-param constructor args.
        while let Value::Pi { domain, body, .. } = self.val(cur) {
            let s = self
                .level_of_type(depth, domain)
                .expect("constructor argument is not a type");
            // The inductive being constructed either has to be a `Prop`,
            // or the constructor argument's type has to be <= the inductive's
            // type.
            ensure!(
                st.flags()
                    .map_or(st.is_zero.unwrap(), |f| f.is_impredicative)
                    || self.ctx.leq(s, st.block_codom.unwrap()),
                "Constructor argument was too large for the corresponding inductive type"
            );

            // Assert that there are no non-positive occurrences in the constructor.
            self.check_positivity1(st, domain, depth);
            let fresh = self.mk_bvar_hc(depth, domain);
            cur = self.apply_codomain(depth + 1, body, fresh);
            depth += 1;
        }
        // The end of the constructor has to be of the form `parentIndConst params* indices*`
        // as in `List A` or `Nat.le x y`
        ensure!(
            self.inductive_application(st, depth, cur)
                .is_some_and(|(ind, _)| {
                    st.all_inductives_incl_specialized[ind].name == parent_ind_name
                }),
            "constructor must return its inductive applied to the block parameters and indices"
        );
    }
}

pub(super) fn name_is_ind_occ(ctx: &TcCtx<'_>, n: NameId, haystack: &[ExprId]) -> bool {
    haystack.iter().copied().any(|c| match ctx.ex(c) {
        Const { name, .. } => name == n,
        _ => panic!(),
    })
}
pub(super) fn check_constructor_syntax(
    ctx: &TcCtx<'_>,
    ty: ExprId,
    parent: NameId,
    ind_names: &[NameId],
    expected_levels: LevelsId,
    num_params: u16,
) {
    let mut result = ty;
    while let Pi { body, .. } = ctx.ex(result) {
        result = body;
    }
    ensure!(
        matches!(ctx.ex(ctx.unfold_apps_fun(result)), Const { name, .. } if name == parent),
        "constructor must explicitly return its inductive type"
    );
    let mut seen = crate::term::hash::new_fx_hash_set();
    check_uniform_inductive_occurrences_at(
        ctx,
        ty,
        ind_names,
        expected_levels,
        num_params,
        0,
        &mut seen,
    );
}
fn check_uniform_inductive_occurrences_at(
    ctx: &TcCtx<'_>,
    e: ExprId,
    ind_names: &[NameId],
    expected_levels: LevelsId,
    num_params: u16,
    offset: u16,
    seen: &mut FxHashSet<(ExprId, u16)>,
) {
    if !seen.insert((e, offset)) {
        return;
    }
    let mut head = e;
    let mut args_rev = Vec::new();
    while let App { fun, arg, .. } = ctx.ex(head) {
        args_rev.push(arg);
        head = fun;
    }
    if let Const { name, levels } = ctx.ex(head)
        && ind_names.contains(&name)
        && args_rev.len() <= usize::from(num_params)
    {
        let levels_match = ctx.levels(levels) == ctx.levels(expected_levels);
        let params_match = args_rev.len() == usize::from(num_params)
            && offset >= num_params
            && args_rev.iter().rev().enumerate().all(|(i, &arg)| {
                matches!(
                    ctx.ex(arg),
                    Var { dbj_idx } if usize::from(dbj_idx) == usize::from(offset) - 1 - i
                )
            });
        ensure!(
            levels_match && params_match,
            "inductive occurrence is not applied uniformly to the block parameters and universe levels"
        );
        return;
    }

    ctx.ex(e).for_each_child(|child, binders| {
        check_uniform_inductive_occurrences_at(
            ctx,
            child,
            ind_names,
            expected_levels,
            num_params,
            offset
                .checked_add(binders)
                .expect("binder depth exceeds u16"),
            seen,
        );
    });
}

pub(super) fn has_ind_occ(ctx: &TcCtx<'_>, e: ExprId, haystack: &[ExprId]) -> bool {
    let f = |nptr| {
        haystack.iter().copied().any(|c| match ctx.ex(c) {
            Const { name, .. } => name == nptr,
            _ => panic!(),
        })
    };

    ctx.find_const(e, f)
}
