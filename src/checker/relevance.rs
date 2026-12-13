// SPDX-FileCopyrightText: 2026 Jeremy Chen
// SPDX-License-Identifier: Apache-2.0

use crate::checker::context::TcCtx;
use crate::checker::tc::TypeChecker;
use crate::checker::value::{S, Vals, Value};
use crate::outcome::{ensure, reject};
use crate::term::id::{LevelId, LevelsId, NameId};

pub(crate) const MAX_TRACKED: u32 = 64;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Sig {
    ignorable: u64,
    non_proof: u64,
}

impl Sig {
    pub(crate) const ALL_RELEVANT: Sig = Sig {
        ignorable: 0,
        non_proof: 0,
    };

    #[inline]
    pub(crate) fn masks_any_arg(&self) -> bool {
        self.ignorable != 0
    }

    #[inline]
    pub(crate) fn arg_is_ignorable(&self, idx: u32) -> bool {
        idx < MAX_TRACKED && (self.ignorable >> idx) & 1 == 1
    }

    #[inline]
    pub(crate) fn result_is_not_proof(&self, k: u32) -> bool {
        k < MAX_TRACKED && (self.non_proof >> k) & 1 == 1
    }
}

pub(crate) fn app_prefix_len(vals: &Vals, spine: S) -> u32 {
    if !vals.has_proj(spine) {
        return vals.spine_len(spine);
    }
    let len = vals.spine_len(spine);
    vals.elims_rev(spine)
        .zip((0..len).rev())
        .filter(|(elim, _)| !elim.is_app())
        .last()
        .map_or(len, |(_, i)| i)
}

#[derive(Debug, Clone, Copy)]
enum ResultLevel {
    Sort(LevelId),
    Type(LevelId),
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct SigTemplate<'t> {
    uparams: LevelsId,
    dom: &'t [Option<LevelId>],
    result: Option<ResultLevel>,
    absent_arg: u64,
    result_span: u64,
}

impl SigTemplate<'_> {
    pub(crate) fn sort_level(
        &self,
        ctx: &mut TcCtx<'_>,
        levels: LevelsId,
        arity: u32,
    ) -> Option<LevelId> {
        let ResultLevel::Sort(l) = self.result? else {
            return None;
        };
        if self.dom.len() != arity as usize
            || ctx.levels(self.uparams).len() != ctx.levels(levels).len()
        {
            return None;
        }
        let l = ctx.subst_level(l, self.uparams, levels);
        Some(ctx.simplify(l))
    }

    fn at(&self, ctx: &TcCtx<'_>, levels: LevelsId) -> Sig {
        let params = ctx.levels(self.uparams);
        let args = ctx.levels(levels);
        let mut ignorable = self.absent_arg;
        for (i, l) in self.dom.iter().enumerate() {
            if let Some(l) = *l
                && ctx.is_zero_under(l, params, args)
            {
                ignorable |= 1u64 << i;
            }
        }
        let non_proof = match self.result {
            Some(ResultLevel::Sort(_)) => self.result_span,
            Some(ResultLevel::Type(l)) if !ctx.is_zero_under(l, params, args) => self.result_span,
            _ => 0,
        };
        Sig {
            ignorable,
            non_proof,
        }
    }
}

impl<'t> TypeChecker<'_, 't> {
    pub(crate) fn sig_of(&mut self, name: NameId, levels: LevelsId) -> Sig {
        if self.env.has_temp_ext() {
            return Sig::ALL_RELEVANT;
        }
        if let Some(s) = self.ctx.sig_cache.get(&(name, levels)) {
            return s;
        }
        let Some(template) = self.template(name) else {
            return Sig::ALL_RELEVANT;
        };
        ensure!(
            self.ctx.levels(template.uparams).len() == self.ctx.levels(levels).len(),
            "wrong number of universe levels for {}",
            self.ctx.display(name)
        );
        let s = template.at(&self.ctx, levels);
        self.ctx.sig_cache.insert((name, levels), s);
        s
    }

    pub(crate) fn template(&mut self, name: NameId) -> Option<SigTemplate<'t>> {
        if let Some(template) = self.ctx.sig_templates.get(&name) {
            return Some(template);
        }
        if !self.ctx.sig_computing.insert(name) {
            return None;
        }
        let template = self.sig_template(name);
        self.ctx.sig_computing.remove(&name);
        self.ctx.sig_templates.insert(name, template);
        Some(template)
    }

    fn sig_template(&mut self, name: NameId) -> SigTemplate<'t> {
        let Some(d) = self.env.get_declar(name) else {
            reject!("sig_template: unknown const {}", self.ctx.display(name))
        };
        let uparams = d.info().uparams;
        let mut dom: Vec<Option<LevelId>> = Vec::new();
        let mut cur = self.const_head_type(name, uparams);
        let mut depth = 0u32;
        let terminal = loop {
            let cur_f = self.force_all(depth, cur);
            let Value::Pi { domain, body, .. } = self.val(cur_f) else {
                break Some(cur_f);
            };
            if dom.len() >= MAX_TRACKED as usize {
                break None;
            }
            let d = domain;
            dom.push(self.level_of_type(depth, d));
            let fresh = self.mk_bvar_hc(depth, d);
            cur = self.apply_closure(depth + 1, body, fresh, Some(d));
            depth += 1;
        };

        let n = dom.len();
        let result = terminal.and_then(|term| match self.val(term) {
            Value::Sort { level } => Some(ResultLevel::Sort(level)),
            _ => self.level_of_type(depth, term).map(ResultLevel::Type),
        });
        let result_span = if result.is_some() {
            let known_from = dom.iter().rposition(Option::is_none).map_or(0, |k| k + 1);
            let below = u32::try_from(known_from)
                .ok()
                .and_then(|k| 1u64.checked_shl(k))
                .map_or(u64::MAX, |bit| bit - 1);
            let upto = n.min(MAX_TRACKED as usize - 1);
            (u64::MAX >> (63 - upto)) & !below
        } else {
            0
        };

        SigTemplate {
            uparams,
            dom: self.ctx.arena.alloc_slice_copy(&dom),
            result,
            absent_arg: self.absent_args(name),
            result_span,
        }
    }

    fn absent_args(&mut self, name: NameId) -> u64 {
        let Some((_, val)) = self.env.get_declar_val(name) else {
            return 0;
        };
        let Some(decl) = self.env.get_declar(name) else {
            return 0;
        };
        let ty = decl.info().ty;
        let mut body = val;
        let mut arity = 0u32;
        while let crate::term::expr::Expr::Lambda { body: inner, .. } = self.ctx.ex(body) {
            if arity == MAX_TRACKED {
                break;
            }
            body = inner;
            arity += 1;
        }
        if arity == 0 || u32::from(self.ctx.loose(body)) > MAX_TRACKED {
            return 0;
        }
        let used = self.ctx.mask(body);
        let mut absent = 0u64;
        let mut rest_ty = ty;
        for i in 0..arity {
            let crate::term::expr::Expr::Pi { body: rest, .. } = self.ctx.ex(rest_ty) else {
                break;
            };
            let unused_in_value = (used >> (arity - 1 - i)) & 1 == 0;
            if unused_in_value && self.ctx.ignores_binder(rest) {
                absent |= 1u64 << i;
            }
            rest_ty = rest;
        }
        absent
    }
}
