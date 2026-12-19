// SPDX-FileCopyrightText: 2026 Jeremy Chen
// SPDX-License-Identifier: Apache-2.0

use crate::checker::context::{ExportFile, ExportFormat};
use crate::checker::env::Declar;
use crate::config::Config;
use crate::outcome::{ensure, reject, unsupported};
use crate::term::expr::{Expr, ExprNode};
use crate::term::hash::{FxHashMap, FxIndexMap, new_fx_hash_map, new_fx_index_map};
use crate::term::id::{ANON, ExprId, LevelId, LevelsId, NameId, StrId, ZERO};
use crate::term::intern::Terms;
use crate::term::level::Level;
use crate::term::name::{NO_DECL, Name};
use std::error::Error;
use std::io::{self, BufRead, BufReader, Read};
use std::sync::mpsc::sync_channel;
use std::thread;

mod compact;
mod general;

struct Parser {
    format: Option<ExportFormat>,
    terms: Terms,
    names_by_idx: Vec<Option<NameId>>,
    levels_by_idx: Vec<Option<LevelId>>,
    exprs_by_idx: Option<Vec<Option<ExprId>>>,
    quot_type: ExprId,
    declars: FxIndexMap<NameId, Declar>,
    decl_of: Vec<u32>,
    config: Config,
    mutual_block_sizes: FxHashMap<NameId, (usize, usize)>,
}

pub(crate) fn parse_export_mapped(
    input: &[u8],
    config: Config,
) -> Result<ExportFile, Box<dyn Error>> {
    let mut parser = Parser::with_input_len(config, input.len());
    parser.run_over(input)?;
    parser.finish()
}

pub(crate) fn parse_export_file(
    reader: impl Read + Send + 'static,
    config: Config,
    input_len: usize,
) -> Result<ExportFile, Box<dyn Error>> {
    let mut parser = Parser::with_input_len(config, input_len);
    let (tx, rx) = sync_channel(1);
    let producer = thread::Builder::new().spawn(move || -> io::Result<()> {
        let mut reader = BufReader::new(reader);
        loop {
            let mut block = Vec::with_capacity((1 << 22) + 1024);
            if reader.by_ref().take(1 << 22).read_to_end(&mut block)? == 0 {
                return Ok(());
            }
            if block.last() != Some(&b'\n') {
                reader.read_until(b'\n', &mut block)?;
            }
            if tx.send(block).is_err() {
                return Ok(());
            }
        }
    })?;
    for block in rx {
        parser.run_over(&block)?;
    }
    producer
        .join()
        .unwrap_or_else(|e| std::panic::resume_unwind(e))?;
    parser.finish()
}

#[cold]
#[inline(never)]
fn undefined_index(kind: &str, idx: u32) -> ! {
    reject!("export references {kind} index {idx} before it is defined")
}

#[inline(always)]
fn put_at<T: Copy>(v: &mut Vec<Option<T>>, i: usize, x: T) {
    if i == v.len() {
        v.push(Some(x));
        return;
    }
    if i > v.len() {
        v.resize(i + 1, None);
    }
    v[i] = Some(x);
}

impl Parser {
    pub fn with_input_len(config: Config, input_len: usize) -> Self {
        let mut terms = Terms::with_input_len(input_len);
        let anon = NameId::new(terms.names.insert_unique(Name::Anon), false);
        let zero = LevelId::new(terms.levels.insert_unique(Level::Zero), false);
        assert!(anon == ANON && zero == ZERO);
        let mut names_by_idx = Vec::with_capacity(input_len / 128 + 1);
        names_by_idx.push(Some(anon));
        let mut levels_by_idx = Vec::with_capacity(input_len / 1024 + 1);
        levels_by_idx.push(Some(zero));
        terms.exprs.items.reserve(input_len / 48);
        let quot_type = ExprId::new(
            terms.intern_expr(ExprNode::leaf(Expr::Sort { level: ZERO })),
            false,
        );
        Self {
            format: None,
            terms,
            names_by_idx,
            levels_by_idx,
            exprs_by_idx: None,
            quot_type,
            declars: new_fx_index_map(),
            decl_of: Vec::new(),
            config,
            mutual_block_sizes: new_fx_hash_map(),
        }
    }

    fn push_name(&mut self, idx: u32, n: Name) {
        ensure!(
            self.terms.names.find(&n).is_none(),
            "Attempted to insert duplicate Name"
        );
        let id = NameId::new(self.terms.names.insert_unique(n), false);
        put_at(&mut self.names_by_idx, idx as usize, id);
    }

    fn push_level(&mut self, idx: u32, l: Level) {
        ensure!(
            self.terms.levels.find(&l).is_none(),
            "Attempted to insert duplicate Level"
        );
        let id = LevelId::new(self.terms.levels.insert_unique(l), false);
        put_at(&mut self.levels_by_idx, idx as usize, id);
    }

    #[inline(always)]
    fn push_expr(&mut self, idx: u32, node: ExprNode) {
        let id = ExprId::new(self.terms.push_expr(node), false);
        if idx == id.raw() - 1 && self.exprs_by_idx.is_none() {
            return;
        }
        let remap = self
            .exprs_by_idx
            .get_or_insert_with(|| (1..id.raw()).map(|i| Some(ExprId::from_raw(i))).collect());
        put_at(remap, idx as usize, id);
    }

    fn get_name(&self, idx: u32) -> NameId {
        match self.names_by_idx.get(idx as usize).copied().flatten() {
            Some(p) => p,
            None => undefined_index("name", idx),
        }
    }

    fn get_level(&self, idx: u32) -> LevelId {
        match self.levels_by_idx.get(idx as usize).copied().flatten() {
            Some(p) => p,
            None => undefined_index("level", idx),
        }
    }

    fn get_names(&self, idxs: &[u32]) -> Vec<NameId> {
        idxs.iter().map(|&idx| self.get_name(idx)).collect()
    }

    fn get_uparams(&mut self, name_idxs: &[u32]) -> LevelsId {
        let mut levels = Vec::with_capacity(name_idxs.len());
        for name_idx in name_idxs.iter().copied() {
            let name = self.get_name(name_idx);
            let i = self.terms.levels.find(&Level::Param(name)).unwrap();
            levels.push(LevelId::new(i, false));
        }
        LevelsId::new(self.terms.lists.intern_ref(&levels[..]), false)
    }

    fn get_levels(&mut self, idxs: &[u32]) -> LevelsId {
        let levels = idxs
            .iter()
            .map(|&idx| self.get_level(idx))
            .collect::<Vec<_>>();
        LevelsId::new(self.terms.lists.intern_ref(&levels[..]), false)
    }

    fn get_expr(&self, idx: u32) -> ExprId {
        match &self.exprs_by_idx {
            None if (idx as usize) < self.terms.exprs.items.len() - 1 => ExprId::from_raw(idx + 1),
            Some(remap) => remap
                .get(idx as usize)
                .copied()
                .flatten()
                .unwrap_or_else(|| undefined_index("expression", idx)),
            None => undefined_index("expression", idx),
        }
    }

    #[inline(always)]
    fn node(&self, e: ExprId) -> ExprNode {
        self.terms.exprs.items[e.index()].unpack(e, &self.terms.wide_loose)
    }

    fn finish(self) -> Result<ExportFile, Box<dyn Error>> {
        let num_names = self.terms.names.items.len();
        let mut nat_red = vec![None; num_names];
        let name_cache = self.terms.mk_name_cache(&mut nat_red);
        let mut decl_of = self.decl_of;
        decl_of.resize(num_names, NO_DECL);
        let mut export = ExportFile {
            format: self.format.unwrap_or_default(),
            terms: self.terms,
            declars: self.declars,
            decl_of,
            nat_red,
            name_cache,
            config: self.config,
            mutual_block_sizes: self.mutual_block_sizes,
        };
        if !export.config.parse_only {
            export.check_inductives()?;
        }
        Ok(export)
    }

    #[inline]
    fn intern_str(&mut self, s: &str) -> StrId {
        StrId::new(self.terms.strings.intern_ref(s), false)
    }

    #[inline(always)]
    fn binary(
        &mut self,
        idx: u32,
        left: u32,
        right: u32,
        make: impl FnOnce(ExprId, &ExprNode, ExprId, &ExprNode) -> ExprNode,
    ) {
        let l = self.get_expr(left);
        let r = self.get_expr(right);
        self.push_expr(idx, make(l, &self.node(l), r, &self.node(r)));
    }

    fn add_declar(&mut self, name: NameId, d: Declar) {
        let closed = |e: ExprId| self.terms.exprs.items[e.index()].mask == 0;
        ensure!(
            closed(d.info().ty),
            "loose bound variable in declaration type"
        );
        if let Declar::Definition { val, .. }
        | Declar::Theorem { val, .. }
        | Declar::Opaque { val, .. } = &d
        {
            ensure!(closed(*val), "loose bound variable in declaration value");
        }
        let idx = u32::try_from(self.declars.len()).expect("declaration count exceeds u32");
        if idx == NO_DECL {
            unsupported!("declaration count exceeds u32");
        }
        ensure!(self.declars.insert(name, d).is_none());
        if self.decl_of.len() <= name.index() {
            self.decl_of.resize(name.index() + 1, NO_DECL);
        }
        self.decl_of[name.index()] = idx;
    }
}
