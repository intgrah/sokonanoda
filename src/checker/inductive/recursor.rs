// SPDX-FileCopyrightText: 2026 Jeremy Chen
// SPDX-License-Identifier: Apache-2.0

use super::{CtorHeader, InductiveCheckState, OpenTelescope};
use crate::checker::env::{Declar, DeclarInfo, RecRule, RecursorData};
use crate::checker::tc::TypeChecker;
use crate::checker::value::{EMPTY_CTX, EMPTY_ENV};
use crate::outcome::{ensure, ensure_eq, reject};
use crate::term::id::{ExprId, NameId};
use std::sync::Arc;

#[derive(Clone, Copy)]
enum RecursiveArgument {
    Hypothesis,
    Call,
}

impl TypeChecker<'_, '_> {
    pub(super) fn check_exported_recursor(&mut self, generated: &Declar, exported: &Declar) {
        let (Declar::Recursor(rec), Declar::Recursor(file)) = (generated, exported) else {
            reject!("expected recursor")
        };
        ensure_eq!(rec.is_k, file.is_k);
        ensure_eq!(rec.info.uparams, file.info.uparams);
        ensure_eq!(rec.num_params, file.num_params);
        ensure_eq!(rec.num_indices, file.num_indices);
        ensure_eq!(rec.num_motives, file.num_motives);
        ensure_eq!(rec.num_minors, file.num_minors);
        ensure_eq!(rec.rec_rules.len(), file.rec_rules.len());
        self.ctx.next_declaration();
        self.declar_info = Some(file.info);
        self.check_declar_info_v(exported);
        self.assert_def_eq(rec.info.ty, file.info.ty);
        for (rule, claimed) in rec.rec_rules.iter().zip(file.rec_rules.iter()) {
            ensure_eq!(rule.ctor_name, claimed.ctor_name);
            ensure_eq!(
                rule.ctor_telescope_size_wo_params,
                claimed.ctor_telescope_size_wo_params
            );
            let infer = |tc: &mut Self, e| {
                tc.infer_value(
                    crate::checker::tc::InferFlag::Check,
                    0,
                    EMPTY_ENV,
                    EMPTY_CTX,
                    e,
                )
            };
            let expected = infer(self, rule.val);
            let actual = infer(self, claimed.val);
            ensure!(
                self.conv_types_at(0, expected, actual),
                "recursor rule type mismatch"
            );
            self.assert_def_eq(rule.val, claimed.val);
        }
    }

    fn major_type(&mut self, st: &InductiveCheckState, member: usize, first_index: u32) -> ExprId {
        let depth =
            first_index + u32::try_from(st.local_indices[member].len()).expect("too many indices");
        let head =
            self.ctx
                .apply_binders(st.ind_consts[member], depth, 0..u32::from(st.num_params()));
        self.ctx.apply_binders(head, depth, first_index..depth)
    }

    pub(super) fn mk_motives(&mut self, st: &mut InductiveCheckState) {
        assert_eq!(st.ind_consts.len(), st.local_indices.len());
        let sort = self.ctx.mk_sort(st.elim_level.unwrap());
        for (member, indices) in st.local_indices.iter().enumerate() {
            let major = self.major_type(st, member, u32::from(st.num_params()));
            let body = self.ctx.mk_pi(major, sort);
            st.motives.push(self.mk_pis_dep(indices, 0, body));
        }
    }

    fn open_constructor_fields(
        &mut self,
        st: &InductiveCheckState,
        ctor: CtorHeader,
        first_level: u32,
    ) -> OpenTelescope {
        let params = self.open_params(ctor.ty, st.num_params());
        self.open_telescope(first_level, params.result)
    }

    fn constructor_app(
        &mut self,
        st: &InductiveCheckState,
        ctor: CtorHeader,
        fields: &OpenTelescope,
        depth: u32,
    ) -> ExprId {
        let head = self.ctx.mk_const(ctor.name, st.uparams);
        let head = self
            .ctx
            .apply_binders(head, depth, 0..u32::from(st.num_params()));
        self.ctx
            .apply_binders(head, depth, fields.first_level..fields.end())
    }

    fn motive_at(&mut self, st: &InductiveCheckState, member: usize, depth: u32) -> ExprId {
        let level = u32::from(st.num_params()) + u32::try_from(member).expect("too many motives");
        self.ctx.var_at(depth, level)
    }

    fn recursor_name(&mut self, st: &InductiveCheckState, member: usize) -> NameId {
        let rec = self.ctx.alloc_string("rec");
        let members = &st.all_inductives_incl_specialized;
        let base = members.len() - st.specialized_types.len();
        if member < base {
            self.ctx.str(members[member].name, rec)
        } else {
            let main = self.ctx.str(members[0].name, rec);
            self.ctx
                .append_index_after(main, (member - base + 1) as u64)
        }
    }

    fn recursor_at(&mut self, st: &InductiveCheckState, name: NameId, depth: u32) -> ExprId {
        let head = self.ctx.mk_const(name, st.rec_uparams.unwrap());
        self.ctx
            .apply_binders(head, depth, 0..st.recursor_prefix_len())
    }

    fn recursive_arguments(
        &mut self,
        st: &InductiveCheckState,
        fields: &OpenTelescope,
        kind: RecursiveArgument,
    ) -> Vec<ExprId> {
        let mut args = Vec::new();
        let start = fields.end();
        for (level, domain) in fields.binders() {
            let inputs = self.open_telescope(start, domain);
            let depth = inputs.end();
            let Some((member, indices)) = self.inductive_indices(st, depth, inputs.result) else {
                continue;
            };
            let field = self.ctx.var_at(depth, level);
            let major = self.ctx.apply_binders(field, depth, start..depth);
            let head = match kind {
                RecursiveArgument::Hypothesis => self.motive_at(st, member, depth),
                RecursiveArgument::Call => {
                    let name = self.recursor_name(st, member);
                    self.recursor_at(st, name, depth)
                }
            };
            let body = self
                .ctx
                .foldl_apps(head, indices.into_iter().chain([major]));
            let domains = inputs.quote_domains(self);
            args.push(match kind {
                RecursiveArgument::Hypothesis => self.mk_pis_dep(&domains, 0, body),
                RecursiveArgument::Call => self.mk_lambdas_dep(&domains, body),
            });
        }
        args
    }

    fn mk_minor(&mut self, st: &InductiveCheckState, ctor: CtorHeader) -> ExprId {
        let fields = self.open_constructor_fields(st, ctor, st.minor_base());
        let hypotheses = self.recursive_arguments(st, &fields, RecursiveArgument::Hypothesis);
        let depth = fields.end() + u32::try_from(hypotheses.len()).expect("too many hypotheses");
        let (member, indices) = self
            .inductive_indices(st, depth, fields.result)
            .expect("checked constructor must return an inductive in the block");
        let motive = self.motive_at(st, member, depth);
        let major = self.constructor_app(st, ctor, &fields, depth);
        let body = self
            .ctx
            .foldl_apps(motive, indices.into_iter().chain([major]));
        let body = self.mk_pis_flat(&hypotheses, body);
        let domains = fields.quote_domains(self);
        self.mk_pis_dep(&domains, 0, body)
    }

    pub(super) fn mk_minors(&mut self, st: &mut InductiveCheckState) {
        for ind in &st.all_inductives_incl_specialized {
            for &ctor in &ind.ctors {
                let minor = self.mk_minor(st, ctor);
                st.minors.push(minor);
            }
        }
    }

    fn abstract_rule(
        &mut self,
        st: &InductiveCheckState,
        fields: &OpenTelescope,
        body: ExprId,
    ) -> ExprId {
        let domains = fields.quote_domains(self);
        let body = self.mk_lambdas_dep(&domains, body);
        let body = self.mk_lambdas_flat(&st.minors, body);
        let body = self.mk_lambdas_flat(&st.motives, body);
        self.mk_lambdas_dep(&st.local_params, body)
    }

    fn mk_rec_rule(
        &mut self,
        st: &InductiveCheckState,
        ctor: CtorHeader,
        minor_level: u32,
    ) -> RecRule {
        let fields = self.open_constructor_fields(st, ctor, st.recursor_prefix_len());
        let depth = fields.end();
        let minor = self.ctx.var_at(depth, minor_level);
        let body = self
            .ctx
            .apply_binders(minor, depth, fields.first_level..depth);
        let calls = self.recursive_arguments(st, &fields, RecursiveArgument::Call);
        let body = self.ctx.foldl_apps(body, calls.into_iter());
        RecRule {
            ctor_name: ctor.name,
            ctor_telescope_size_wo_params: u16::try_from(fields.domains.len())
                .expect("too many fields"),
            val: self.abstract_rule(st, &fields, body),
        }
    }

    fn mk_rec_rule_lhs(
        &mut self,
        st: &InductiveCheckState,
        rec_name: NameId,
        ctor: CtorHeader,
    ) -> ExprId {
        let fields = self.open_constructor_fields(st, ctor, st.recursor_prefix_len());
        let depth = fields.end();
        let (member, indices) = self
            .inductive_indices(st, depth, fields.result)
            .expect("checked constructor must return an inductive in the block");
        ensure_eq!(
            rec_name,
            self.recursor_name(st, member),
            "computation rule belongs to the wrong recursor"
        );
        let recursor = self.recursor_at(st, rec_name, depth);
        let major = self.constructor_app(st, ctor, &fields, depth);
        let body = self
            .ctx
            .foldl_apps(recursor, indices.into_iter().chain([major]));
        self.abstract_rule(st, &fields, body)
    }

    pub(super) fn check_generated_recursors(
        &mut self,
        st: &InductiveCheckState,
        recursors: &[Declar],
    ) {
        assert_eq!(recursors.len(), st.all_inductives_incl_specialized.len());
        for (recursor, ind) in recursors
            .iter()
            .zip(st.all_inductives_incl_specialized.iter())
        {
            self.check_declar_info_v(recursor);
            let Declar::Recursor(recursor) = recursor else {
                panic!("expected generated recursor")
            };
            if ind.flags.is_some_and(|f| !f.has_large_elim) {
                assert!(recursor.rec_rules.is_empty());
                continue;
            }
            assert_eq!(recursor.rec_rules.len(), ind.ctors.len());
            for (rule, ctor) in recursor.rec_rules.iter().zip(ind.ctors.iter().copied()) {
                assert_eq!(rule.ctor_name, ctor.name);
                let expected_fields = self.ctx.pi_telescope_size(ctor.ty) - st.num_params();
                assert_eq!(rule.ctor_telescope_size_wo_params, expected_fields);
                let lhs = self.mk_rec_rule_lhs(st, recursor.info.name, ctor);
                let lhs_ty = self.infer_value(
                    crate::checker::tc::InferFlag::Check,
                    0,
                    EMPTY_ENV,
                    EMPTY_CTX,
                    lhs,
                );
                let rhs_ty = self.infer_value(
                    crate::checker::tc::InferFlag::Check,
                    0,
                    EMPTY_ENV,
                    EMPTY_CTX,
                    rule.val,
                );
                ensure!(
                    self.conv_types_at(0, lhs_ty, rhs_ty),
                    "generated recursor computation rule is not type-preserving"
                );
            }
        }
    }
    fn mk_recursor_type(&mut self, st: &InductiveCheckState, member: usize) -> ExprId {
        let indices = &st.local_indices[member];
        let num_indices = u16::try_from(indices.len()).expect("too many indices");
        let first_index = st.recursor_prefix_len();
        let major_level = first_index + u32::from(num_indices);
        let depth = major_level + 1;
        let motive = self.motive_at(st, member, depth);
        let result = self.ctx.apply_binders(motive, depth, first_index..depth);

        let gap = st
            .num_motives()
            .checked_add(st.num_minors())
            .expect("too many recursor binders");
        let major_ty = self.major_type(st, member, first_index);
        let ty = self.ctx.mk_pi(major_ty, result);
        let ty = self.mk_pis_dep(indices, gap, ty);
        let ty = self.mk_pis_flat(&st.minors, ty);
        let ty = self.mk_pis_flat(&st.motives, ty);
        self.mk_pis_dep(&st.local_params, 0, ty)
    }

    pub(crate) fn mk_recursors(&mut self, st: &InductiveCheckState) -> Vec<Declar> {
        let members = &st.all_inductives_incl_specialized;
        let all_inductives: Arc<[NameId]> = members.iter().map(|ind| ind.name).collect();
        let has_rules = st.flags().is_none_or(|f| f.has_large_elim);
        let mut minor_levels = st.minor_base()..st.recursor_prefix_len();
        let mut recursors = Vec::with_capacity(members.len());
        for (member, ind) in members.iter().enumerate() {
            let rules = ind
                .ctors
                .iter()
                .filter(|_| has_rules)
                .map(|&ctor| {
                    let level = minor_levels
                        .next()
                        .expect("missing constructor minor premise");
                    self.mk_rec_rule(st, ctor, level)
                })
                .collect();
            recursors.push(Declar::Recursor(RecursorData {
                info: DeclarInfo {
                    name: self.recursor_name(st, member),
                    uparams: st.rec_uparams.unwrap(),
                    ty: self.mk_recursor_type(st, member),
                },
                all_inductives: Arc::clone(&all_inductives),
                num_params: st.num_params(),
                num_indices: u16::try_from(st.local_indices[member].len())
                    .expect("too many indices"),
                num_motives: st.num_motives(),
                num_minors: st.num_minors(),
                rec_rules: rules,
                large_elim: st.rec_uparams.unwrap() != st.uparams,
                is_k: st.k_target.unwrap(),
            }));
        }
        assert!(!has_rules || minor_levels.is_empty());
        recursors
    }
}
