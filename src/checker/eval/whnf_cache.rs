// SPDX-FileCopyrightText: 2026 Jeremy Chen
// SPDX-License-Identifier: Apache-2.0

use crate::checker::tc::TypeChecker;
use crate::checker::value::{ConstKind, EMPTY_ENV, KeyTag, RigidHead, V, VT, Value, kmix};
use crate::term::id::{LevelsId, NameId};

const WHNF_ADMIT_THRESHOLD: u8 = 2;

impl TypeChecker<'_, '_> {
    #[inline]
    pub(super) fn note_whnf(&mut self, depth: u32, src: V, res: V, steps: u32) {
        if steps == 0 || self.vals().has_free_bvar(src) {
            return;
        }
        let k = self.vals_mut().digest(src);
        if k & 1 == 0 {
            return;
        }
        let (fi, fb) = crate::checker::cache::tenure_slot(k);
        if self.tc_cache.whnf_store_filter[fi] & fb != 0
            && self.tc_cache.whnf_store.get(&k).is_some()
        {
            return;
        }
        let ai = crate::checker::cache::admit_slot(k);
        let seen = &mut self.tc_cache.whnf_admit[ai];
        if *seen < WHNF_ADMIT_THRESHOLD {
            *seen = seen.saturating_add(1);
            return;
        }
        let Some(hk) = self.shallow_head_key(src) else {
            return;
        };
        let source = self.quote(depth, src);
        if self.ctx.loose(source) != 0 {
            return;
        }
        let q = self.quote(0, res);
        let (hi, hb) = crate::checker::cache::tenure_slot(hk);
        self.tc_cache.whnf_head_filter[hi] |= hb;
        self.tc_cache.whnf_store_filter[fi] |= fb;
        self.tc_cache.whnf_store.insert(k, (source, q));
    }

    #[inline]
    fn shallow_head_key(&self, v: V) -> Option<u64> {
        let head = |tag: KeyTag, n: NameId, ls: LevelsId| {
            kmix(tag.u64(), kmix(u64::from(n.raw()), u64::from(ls.raw())))
        };
        let (h, spine) = match self.val(v) {
            Value::Unfold { head: u, spine, .. } => (head(KeyTag::Unfold, u.name, u.levels), spine),
            Value::Rigid {
                head: RigidHead::Const(kind @ (ConstKind::Recursor | ConstKind::Quot), n, ls),
                spine,
            } => (head(VT::Const(kind).tag(), n, ls), spine),
            _ => return None,
        };
        Some(kmix(h, u64::from(self.vals().spine_len(spine))))
    }

    #[inline]
    pub(super) fn store_lookup(&mut self, depth: u32, v: V) -> Option<V> {
        let hk = self.shallow_head_key(v)?;
        let (hi, hb) = crate::checker::cache::tenure_slot(hk);
        if self.tc_cache.whnf_head_filter[hi] & hb == 0 {
            return None;
        }
        if !self.vals_mut().is_closed(v) {
            return None;
        }
        let k = self.vals_mut().digest(v);
        let (fi, fb) = crate::checker::cache::tenure_slot(k);
        if self.tc_cache.whnf_store_filter[fi] & fb == 0 {
            return None;
        }
        let (source, e) = self.tc_cache.whnf_store.get(&k)?;
        if self.quote(depth, v) != source {
            return None;
        }
        let env = EMPTY_ENV;
        Some(self.eval(depth, env, e))
    }
}
