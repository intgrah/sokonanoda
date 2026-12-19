// SPDX-FileCopyrightText: 2026 Jeremy Chen
// SPDX-License-Identifier: Apache-2.0

use crate::checker::context::{ExportFile, TcCtx};
use crate::checker::env::{
    ConstructorData, Declar, DeclarInfo, DeclarMap, InductiveData, InductiveFlags,
};
use crate::checker::tc::TypeChecker;
use crate::checker::value::{V, Value};
use crate::outcome::ensure;
use crate::term::hash::FxHashMap;
use crate::term::id::{ExprId, LevelId, LevelsId, NameId};
use std::sync::Arc;

mod nested;
mod positivity;
mod recursor;
mod restore;
mod spec;

use positivity::check_constructor_syntax;

struct OpenTelescope {
    first_level: u32,
    domains: Vec<V>,
    result: V,
}

impl OpenTelescope {
    fn new(first_level: u32, result: V) -> Self {
        Self {
            first_level,
            domains: Vec::new(),
            result,
        }
    }

    fn open_next(&mut self, tc: &mut TypeChecker<'_, '_>) -> bool {
        let depth = self.end();
        self.result = tc.force_all(depth, self.result);
        let Value::Pi { domain, body } = tc.val(self.result) else {
            return false;
        };
        let fresh = tc.mk_bvar_hc(depth, domain);
        self.result = tc.apply_codomain(depth + 1, body, fresh);
        self.domains.push(domain);
        true
    }

    fn end(&self) -> u32 {
        self.first_level + u32::try_from(self.domains.len()).expect("telescope exceeds u32")
    }

    fn binders(&self) -> impl Iterator<Item = (u32, V)> + '_ {
        (self.first_level..).zip(self.domains.iter().copied())
    }

    fn quote_domains(&self, tc: &mut TypeChecker<'_, '_>) -> Vec<ExprId> {
        self.binders()
            .map(|(level, ty)| tc.quote(level, ty))
            .collect()
    }
}

impl ExportFile {
    pub(crate) fn check_inductive_declar<'t>(
        &'t self,
        ctx: &mut TcCtx<'t>,
        cache: &mut crate::checker::cache::TcCache,
        ind: &InductiveData,
    ) -> Vec<Declar> {
        let &(start, size) = self
            .mutual_block_sizes
            .get(&ind.info.name)
            .expect("missing inductive block boundaries");
        let env_limit = crate::checker::env::EnvLimit::ByIndex(start);
        {
            let unmodified_tys_ctors = ctx.with_tc(env_limit, cache, |tc| {
                for name in ind.all_ind_names.iter() {
                    let declar = &self.declars[name];
                    tc.tc_cache.clear();
                    tc.ctx.next_declaration();
                    tc.declar_info = Some(*declar.info());
                    tc.check_declar_info_v(declar);
                }
                tc.collect_unmodified_mutuals(ind)
            });

            for header in &unmodified_tys_ctors {
                for ctor in &header.ctors {
                    check_constructor_syntax(
                        ctx,
                        ctor.ty,
                        header.name,
                        &ind.all_ind_names,
                        ind.info.uparams,
                        ind.num_params,
                    );
                }
            }

            let type_specs: DeclarMap = ind
                .all_ind_names
                .iter()
                .map(|&name| {
                    (
                        name,
                        Declar::Axiom {
                            info: *self.declars[&name].info(),
                        },
                    )
                })
                .collect();
            ctx.with_tc_and_env_ext(&type_specs, env_limit, cache, |tc| {
                for header in &unmodified_tys_ctors {
                    for ctor in &header.ctors {
                        let declar = &self.declars[&ctor.name];
                        tc.tc_cache.clear();
                        tc.ctx.next_declaration();
                        tc.declar_info = Some(*declar.info());
                        tc.check_declar_info_v(declar);
                    }
                }
            });

            // Initialize the big chunk of state used throughout the process of checking
            // this inductive declaration.
            let mut st = ctx.with_tc_and_env_ext(&type_specs, env_limit, cache, |tc| {
                tc.specialize_nested(ind, unmodified_tys_ctors.clone())
            });

            // Check the (potentially modified) inductive specs against the base environment.
            ctx.with_tc(env_limit, cache, |tc| {
                tc.check_inductive_specs(&mut st);
            });
            let is_recursive = st.is_recursive(ctx);
            st.init_k_target(ctx);
            st.check_flags(is_recursive);

            // The first temporary environment extension, containing any specialized
            // types to deal with nested inductives.
            let ind_ty_ext1 = st.ind_tys_env_ext();

            // Check the constructors against the environment with the base extension.
            ctx.with_tc_and_env_ext(&ind_ty_ext1, env_limit, cache, |tc| {
                for ind in &st.all_inductives_incl_specialized {
                    for ctor in &ind.ctors {
                        tc.check_ctor(&st, ind.name, ctor.ty);
                    }
                }
            });

            // The second temporary environment extension, which also includes the constructors.
            let ctor_extension = st.ctors_env_ext(ctx, ind_ty_ext1);

            // The constructed recursors and rec rules
            let mut recursors = ctx.with_tc_and_env_ext(&ctor_extension, env_limit, cache, |tc| {
                tc.mk_elim_level(&mut st);
                tc.mk_motives(&mut st);
                tc.mk_minors(&mut st);
                tc.mk_recursors(&st)
            });

            // The last temporary environment extension, which also includes the recursors.
            let recursor_extension = {
                let mut out = ctor_extension;
                for r in recursors.clone() {
                    out.insert(r.info().name, r);
                }
                out
            };

            let mut derived =
                ctx.with_tc_and_env_ext(&recursor_extension, env_limit, cache, |tc| {
                    tc.check_generated_recursors(&st, &recursors);
                    if st.is_nested() {
                        tc.restore_recursors(&st, &mut recursors, &ind.all_ind_names);
                    }
                    tc.mk_declars(&st, &unmodified_tys_ctors, is_recursive)
                });
            if ind.flags.is_some() {
                ensure!(
                    size == derived.len() + recursors.len(),
                    "wrong recursor count"
                );
                let restored = derived
                    .iter()
                    .chain(&recursors)
                    .map(|d| (d.info().name, d.clone()))
                    .collect();
                cache.clear();
                ctx.with_tc_and_env_ext(&restored, env_limit, cache, |tc| {
                    for rec in &recursors {
                        let name = rec.info().name;
                        ensure!(
                            self.declars
                                .get_index_of(&name)
                                .is_some_and(|i| (start..start + size).contains(&i)),
                            "missing recursor"
                        );
                        tc.check_exported_recursor(rec, &self.declars[&name]);
                    }
                });
            }
            derived.extend(recursors);
            derived
        }
    }
}

pub(crate) struct InductiveCheckState {
    specialized_types: FxHashMap<ExprId, NameId>,
    originals: FxHashMap<NameId, (NameId, ExprId)>,
    uparams: LevelsId,
    all_inductives_incl_specialized: Vec<IndTyHeader>,
    /// Used for generating fresh names when specializing nested inductives.
    /// Needs to be incrementing because you may have more than one specialized
    /// version of a given container type.
    next_ngen_idx: u64,
    local_params: Vec<ExprId>,
    local_indices: Vec<Vec<ExprId>>,
    block_codom: Option<LevelId>,
    is_zero: Option<bool>,
    is_nonzero: Option<bool>,
    ind_consts: Vec<ExprId>,
    rec_uparams: Option<LevelsId>,
    elim_level: Option<LevelId>,
    k_target: Option<bool>,
    motives: Vec<ExprId>,
    minors: Vec<ExprId>,
}

impl InductiveCheckState {
    fn flags(&self) -> Option<InductiveFlags> {
        self.all_inductives_incl_specialized[0].flags
    }

    fn is_recursive(&self, ctx: &TcCtx<'_>) -> bool {
        let members = &self.all_inductives_incl_specialized;
        members.iter().flat_map(|ind| &ind.ctors).any(|ctor| {
            let mut ty = ctor.ty;
            while let crate::term::expr::Expr::Pi { binder_type, body } = ctx.ex(ty) {
                if ctx.find_const(binder_type, |n| members.iter().any(|ind| ind.name == n)) {
                    return true;
                }
                ty = body;
            }
            false
        })
    }

    fn check_flags(&self, recursive: bool) {
        let Some(first) = self.flags() else { return };
        let members = &self.all_inductives_incl_specialized;
        ensure!(
            !first.is_impredicative || self.is_zero.unwrap(),
            "impredicative type outside Prop"
        );
        for (ind, indices) in members.iter().zip(&self.local_indices) {
            let flags = ind.flags.unwrap();
            ensure!(
                flags.is_impredicative == first.is_impredicative,
                "inconsistent impredicativity"
            );
            ensure!(
                flags.has_large_elim == first.has_large_elim,
                "inconsistent large elimination"
            );
            ensure!(flags.is_k == first.is_k, "inconsistent K flag");
            if flags.has_projections {
                ensure!(
                    ind.ctors.len() == 1 && indices.is_empty() && !flags.is_impredicative,
                    "invalid projections"
                );
            }
            ensure!(
                !flags.has_eta || (flags.has_projections && !recursive),
                "invalid eta"
            );
        }
        if first.has_large_elim {
            ensure!(
                !first.is_impredicative,
                "impredicative type with large elimination"
            );
            ensure!(
                self.is_nonzero.unwrap()
                    || (members.len() == 1
                        && (members[0].ctors.is_empty() || first.has_eta || first.is_k)),
                "invalid large elimination"
            );
        }
    }

    /// To be a target for k-like reduction, a type cannot be mutual or nested, must be an inductive
    /// prop, must have only one constructor, and the constructor can take only the type's parameters
    /// as arguments.
    fn init_k_target(&mut self, ctx: &TcCtx<'_>) {
        let is_k_target = self.is_zero.unwrap()
            && self.all_inductives_incl_specialized.len() == 1
            && match self.all_inductives_incl_specialized[0].ctors.as_slice() {
                [only_ctor] => {
                    ctx.pi_telescope_size(only_ctor.ty) as usize == self.local_params.len()
                }
                _ => false,
            };
        self.k_target = Some(self.flags().map_or(is_k_target, |flags| {
            ensure!(!flags.is_k || is_k_target, "invalid K flag");
            flags.is_k
        }));
    }

    /// Extend the current environment with new constructors, including modifications
    /// to accommodate any temporary declarations that come from nested inductives.
    fn ctors_env_ext(&self, ctx: &TcCtx<'_>, mut env_ext: DeclarMap) -> DeclarMap {
        // This will be different from the export file's list if this is a nested.
        for inductive in &self.all_inductives_incl_specialized {
            for (idx, ctor) in inductive.ctors.iter().copied().enumerate() {
                let info = DeclarInfo {
                    name: ctor.name,
                    ty: ctor.ty,
                    uparams: self.uparams,
                };
                let num_params = u16::try_from(self.local_params.len()).unwrap();
                let num_fields = ctx.pi_telescope_size(ctor.ty) - num_params;
                let d = Declar::Constructor(ConstructorData {
                    info,
                    inductive_name: inductive.name,
                    ctor_idx: u16::try_from(idx).unwrap(),
                    num_params,
                    num_fields,
                });
                env_ext.insert(ctor.name, d);
            }
        }
        env_ext
    }

    /// Extend the current environment with the inductive specifications,
    /// including modifications to accommodate any temporary declarations
    /// that come from nested inductives.
    fn ind_tys_env_ext(&self) -> DeclarMap {
        // This will be different from the export file's list if this is a nested.
        let is_nested = self.is_nested();
        let all_ind_names: Arc<[NameId]> = self
            .all_inductives_incl_specialized
            .iter()
            .map(|x| x.name)
            .collect();
        let mut env_extension = crate::term::hash::new_fx_index_map();
        for (idx, inductive) in self.all_inductives_incl_specialized.iter().enumerate() {
            let t = Declar::Inductive(InductiveData {
                flags: inductive.flags,
                sort: self.block_codom,
                is_data: self.is_nonzero.unwrap(),
                info: DeclarInfo {
                    name: inductive.name,
                    ty: inductive.ty,
                    uparams: self.uparams,
                },
                is_nested,
                is_recursive: false,
                num_params: u16::try_from(self.local_params.len()).unwrap(),
                num_indices: u16::try_from((self.local_indices[idx]).len()).unwrap(),
                all_ind_names: all_ind_names.clone(),
                all_ctor_names: inductive.ctors.iter().map(|x| x.name).collect(),
            });
            env_extension.insert(inductive.name, t);
        }
        env_extension
    }

    fn new(info_uparams: LevelsId, new_tys: Vec<IndTyHeader>, local_params: Vec<ExprId>) -> Self {
        Self {
            specialized_types: FxHashMap::default(),
            originals: FxHashMap::default(),
            uparams: info_uparams,
            all_inductives_incl_specialized: new_tys,
            next_ngen_idx: 1u64,
            local_params,
            local_indices: Vec::new(),
            block_codom: None,
            is_zero: None,
            is_nonzero: None,
            ind_consts: Vec::new(),
            rec_uparams: None,
            elim_level: None,
            k_target: None,
            motives: Vec::new(),
            minors: Vec::new(),
        }
    }
    fn is_nested(&self) -> bool {
        !self.specialized_types.is_empty()
    }

    fn num_params(&self) -> u16 {
        u16::try_from(self.local_params.len()).expect("parameter count exceeds u16")
    }

    fn num_motives(&self) -> u16 {
        u16::try_from(self.motives.len()).expect("motive count exceeds u16")
    }

    fn minor_base(&self) -> u32 {
        u32::from(self.num_params()) + u32::from(self.num_motives())
    }

    fn num_minors(&self) -> u16 {
        u16::try_from(self.minors.len()).expect("minor count exceeds u16")
    }

    fn recursor_prefix_len(&self) -> u32 {
        self.minor_base() + u32::from(self.num_minors())
    }
}

#[derive(Debug, Clone)]
struct IndTyHeader {
    flags: Option<InductiveFlags>,
    name: NameId,
    ty: ExprId,
    ctors: Vec<CtorHeader>,
}

#[derive(Debug, Clone, Copy)]
struct CtorHeader {
    name: NameId,
    ty: ExprId,
}

impl<'x, 't: 'x> TypeChecker<'x, 't> {
    fn mk_declars(
        &self,
        st: &InductiveCheckState,
        headers: &[IndTyHeader],
        is_recursive: bool,
    ) -> Vec<Declar> {
        let all_ind_names: Arc<[_]> = headers.iter().map(|header| header.name).collect();
        let mut out = Vec::new();
        for (idx, header) in headers.iter().enumerate() {
            let info = DeclarInfo {
                name: header.name,
                uparams: st.uparams,
                ty: header.ty,
            };
            let num_params = st.num_params();
            let num_indices = u16::try_from(st.local_indices[idx].len()).unwrap();
            out.push(Declar::Inductive(InductiveData {
                flags: header.flags,
                sort: st.block_codom,
                is_data: st.is_nonzero.unwrap(),
                info,
                is_recursive,
                is_nested: st.is_nested(),
                num_params,
                num_indices,
                all_ind_names: all_ind_names.clone(),
                all_ctor_names: header.ctors.iter().map(|ctor| ctor.name).collect(),
            }));
            for (idx, ctor) in header.ctors.iter().enumerate() {
                let num_fields = self.env.get_constructor(ctor.name).unwrap().num_fields;
                out.push(Declar::Constructor(ConstructorData {
                    info: DeclarInfo {
                        name: ctor.name,
                        ty: ctor.ty,
                        uparams: info.uparams,
                    },
                    inductive_name: header.name,
                    ctor_idx: u16::try_from(idx).expect("too many constructors"),
                    num_params,
                    num_fields,
                }));
            }
        }
        out
    }

    fn open_params(&mut self, ty: ExprId, num_params: u16) -> OpenTelescope {
        let mut params = OpenTelescope::new(0, self.value_of(ty));
        for _ in 0..num_params {
            ensure!(params.open_next(self), "exhausted telescope early");
        }
        params
    }

    fn open_telescope(&mut self, first_level: u32, ty: V) -> OpenTelescope {
        let mut telescope = OpenTelescope::new(first_level, ty);
        while telescope.open_next(self) {}
        telescope
    }

    fn mk_pis_dep(&mut self, binders: &[ExprId], gap: u16, mut body: ExprId) -> ExprId {
        for (i, ty) in binders.iter().copied().enumerate().rev() {
            let ty = self
                .ctx
                .lift(ty, u16::try_from(i).expect("telescope exceeds u16"), gap);
            body = self.ctx.mk_pi(ty, body);
        }
        body
    }

    fn mk_pis_flat(&mut self, binders: &[ExprId], mut body: ExprId) -> ExprId {
        for (i, ty) in binders.iter().copied().enumerate().rev() {
            let ty = self
                .ctx
                .lift(ty, 0, u16::try_from(i).expect("telescope exceeds u16"));
            body = self.ctx.mk_pi(ty, body);
        }
        body
    }

    fn mk_lambdas_dep(&mut self, binders: &[ExprId], mut body: ExprId) -> ExprId {
        for &domain in binders.iter().rev() {
            body = self.ctx.mk_lambda(domain, body);
        }
        body
    }

    fn mk_lambdas_flat(&mut self, binders: &[ExprId], mut body: ExprId) -> ExprId {
        for (i, ty) in binders.iter().copied().enumerate().rev() {
            let ty = self
                .ctx
                .lift(ty, 0, u16::try_from(i).expect("telescope exceeds u16"));
            body = self.ctx.mk_lambda(ty, body);
        }
        body
    }

    fn header_of_ty(&self, t: &InductiveData) -> IndTyHeader {
        fn header_of_ctor(t: &ConstructorData) -> CtorHeader {
            CtorHeader {
                name: t.info.name,
                ty: t.info.ty,
            }
        }
        let ctors = t
            .all_ctor_names
            .iter()
            .map(|ctor_name| {
                header_of_ctor(match &self.ctx.export_file.declars[ctor_name] {
                    Declar::Constructor(ctor) => ctor,
                    _ => unreachable!(),
                })
            })
            .collect();
        IndTyHeader {
            flags: t.flags,
            name: t.info.name,
            ty: t.info.ty,
            ctors,
        }
    }

    /// For some exported inductive declaration `T` that has a list of mutual names
    /// `[T, U, .., Z]`, return the `IndTyHeader` elements for `[T, U, .., Z]`, without
    /// any specializations/modifications.
    fn collect_unmodified_mutuals(&self, t_from_file: &InductiveData) -> Vec<IndTyHeader> {
        // Get all of the mutual inductives, but don't re-insert the base type.
        t_from_file
            .all_ind_names
            .iter()
            .map(|n| {
                self.header_of_ty(match &self.ctx.export_file.declars[n] {
                    Declar::Inductive(ind) => ind,
                    _ => unreachable!(),
                })
            })
            .collect()
    }

    fn mk_unique_name(&mut self, n: NameId, st: &mut InductiveCheckState) -> NameId {
        for idx in st.next_ngen_idx..u64::MAX {
            let tester = self.ctx.append_index_after(n, idx);
            if tester.index() >= self.ctx.export_file.decl_of.len() {
                st.next_ngen_idx = idx + 1;
                return tester;
            }
        }
        panic!("Unable to generate unique name, u64 exhausted")
    }

    // This is only ONE of the binders from the constructor's telescope,
    // AFTER the block params have been removed. These are the "proper"
    // constructor arguments.
    //
    // When we match here on Pi { n, t, s, b }, `t` is the left hand side
    // of a function argument to an inductive constructor.
    // We need to search `t` to prevent non-positive occurrences; the following
    // would be prohibited:
    //
    //```ignore
    // inductive Foo
    // | mk (f : Foo → Nat) : Foo
    //```
    //
    // Read about issues with non-positive occurrences here:
    // https://counterexamples.org/strict-positivity.html?highlight=posi#positivity-strict-and-otherwise

    // For an expression `E` and a list
    // of names `NS`, recursively search through `E` for a `Const { name, levels }`
    // `C`, whose name is ANY of the names in `NS`. If such a `C` exists,
    // return true, else return false.
    //
    // This is used in the formation of inductive types, to determine whether
    // a type is recursive, reflexive, contains only positive occurrences, and
    // has only valid applications.

    // Test large elimination for an inductive that we know is...
    // 1. An inductive predicate (is in `Prop`)
    // 1. Not a mutual inductive
    // 3. Has exactly one constructor.
    //
    // This kind of inductive prop is okay for large elimination IFF every
    // non-prop ctor arg is a param or index of the inductive type.
    //
    // Example: This inductive prop is okay for large elimination, because `n` is an index.
    //```
    // inductive MyTypeLarge (A : Type) : Nat → Prop
    // | mk (n : Nat) : MyTypeLarge A n
    // ```
    //
    // This type is not okay for large elimination, because `m` is neither a parameter nor an index.
    //```
    // inductive MyTypeSmall (A : Type) : Nat → Prop
    // | mk (m : Nat) (n : Nat) : MyTypeSmall A n
    //```

    // Assert that the inductive types being added to the extension which
    // are also in the export file are definitionally equal.
}
