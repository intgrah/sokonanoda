use super::Parser;
use crate::checker::context::ExportFormat;
use crate::checker::env::{
    ConstructorData, Declar, DeclarInfo, InductiveData, InductiveFlags, RecRule, RecursorData,
    ReducibilityHint,
};
use crate::config::AxiomDecision;
use crate::outcome::{decline, ensure};
use crate::term::expr::{Expr, ExprNode};
use crate::term::id::{BigId, ByteArrayId};
use crate::term::level::Level;
use crate::term::name::{Name, NameDisplay};
use serde::Deserialize;
use std::borrow::Cow;
use std::error::Error;
use std::sync::Arc;

#[derive(Deserialize)]
pub(super) struct Record<'a> {
    #[serde(
        rename = "ie",
        alias = "il",
        alias = "in",
        alias = "Ie",
        alias = "Il",
        alias = "In"
    )]
    pub index: Option<u32>,
    #[serde(flatten)]
    pub value: Value<'a>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", rename_all_fields = "camelCase")]
pub(super) enum Value<'a> {
    Meta(FileMeta),
    Str {
        pre: u32,
        str: Cow<'a, str>,
    },
    Num {
        pre: u32,
        i: u32,
    },
    Succ(u32),
    Max([u32; 2]),
    Imax([u32; 2]),
    Param(u32),
    NatVal(String),
    StrVal(String),
    ByteArrayVal(String),
    Mdata {
        #[serde(rename = "expr")]
        _expr: u32,
        #[serde(rename = "data")]
        _data: serde::de::IgnoredAny,
    },
    LetE {
        r#type: u32,
        value: u32,
        body: u32,
        nondep: bool,
    },
    Const {
        name: u32,
        us: Vec<u32>,
    },
    App {
        r#fn: u32,
        arg: u32,
    },
    ForallE(Binder),
    Lam(Binder),
    Proj {
        type_name: u32,
        idx: u16,
        r#struct: u32,
    },
    Sort(u32),
    Bvar(u16),
    Axiom {
        name: u32,
        level_params: Vec<u32>,
        r#type: u32,
        is_unsafe: bool,
    },
    Thm {
        name: u32,
        level_params: Vec<u32>,
        r#type: u32,
        value: u32,
    },
    Def {
        name: u32,
        level_params: Vec<u32>,
        r#type: u32,
        value: u32,
        hints: ReducibilityHint,
        safety: Safety,
    },
    Opaque {
        name: u32,
        level_params: Vec<u32>,
        r#type: u32,
        value: u32,
        is_unsafe: bool,
    },
    Quot {
        name: u32,
    },
    Inductive {
        types: Vec<IndInfo>,
        ctors: Vec<Constructor>,
        #[serde(default)]
        recs: Vec<Recursor>,
    },
}

#[derive(Deserialize)]
pub(super) struct Binder {
    pub r#type: u32,
    pub body: u32,
}

#[derive(Deserialize)]
#[serde(rename_all = "lowercase")]
pub(super) enum Safety {
    Safe,
    Unsafe,
    Partial,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
pub(super) struct IndInfo {
    name: u32,
    #[serde(rename = "levelParams")]
    uparams: Vec<u32>,
    #[serde(rename = "type")]
    ty: u32,
    ctors: Vec<u32>,
    num_params: u16,
    is_unsafe: bool,
    all: Vec<u32>,
    #[serde(flatten)]
    flags: Option<InductiveFlags>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
pub(super) struct Constructor {
    name: u32,
    #[serde(rename = "type")]
    ty: u32,
    induct: u32,
    cidx: u16,
    num_params: u16,
    level_params: Vec<u32>,
    is_unsafe: bool,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
pub(super) struct Recursor {
    name: u32,
    r#type: u32,
    level_params: Vec<u32>,
    all: Vec<u32>,
    num_params: u16,
    num_indices: u16,
    num_motives: u16,
    num_minors: u16,
    k: bool,
    is_unsafe: bool,
    rules: Vec<Rule>,
}

#[derive(Deserialize)]
struct Rule {
    ctor: u32,
    nfields: u16,
    rhs: u32,
}

#[derive(Deserialize)]
pub(super) struct FileMeta {
    #[serde(rename = "lean")]
    _lean: LeanMeta,
    #[serde(rename = "exporter")]
    _exporter: ExporterMeta,
    format: FormatMeta,
}

#[derive(Deserialize)]
struct LeanMeta {
    #[serde(rename = "version")]
    _version: String,
    #[serde(rename = "githash")]
    _githash: String,
}

#[derive(Deserialize)]
struct ExporterMeta {
    #[serde(rename = "name")]
    _name: String,
    #[serde(rename = "version")]
    _version: String,
}

#[derive(Deserialize)]
struct FormatMeta {
    version: String,
}

fn check_semver(meta: &FileMeta) -> Result<ExportFormat, Box<dyn Error>> {
    const MIN_SEMVER: semver::Version = semver::Version::new(3, 1, 0);
    const MAX_SEMVER: semver::Version = semver::Version::new(3, 3, 0);
    let export_file_semver = semver::Version::parse(&meta.format.version)?;
    if export_file_semver < MIN_SEMVER {
        decline(format!(
            "export format version is less than the minimum supported version. Found {export_file_semver}, but min supported is {MIN_SEMVER}"
        ))
    } else if export_file_semver >= MAX_SEMVER {
        decline(format!(
            "export format version is greater than the maximum supported version. Found {export_file_semver}, but max (exclusive) supported is {MAX_SEMVER}"
        ))
    } else if export_file_semver.minor == 2 {
        Ok(ExportFormat::V32)
    } else {
        Ok(ExportFormat::V31)
    }
}

impl Parser {
    fn info(&mut self, name: u32, ty: u32, params: &[u32]) -> DeclarInfo {
        DeclarInfo {
            name: self.get_name(name),
            ty: self.get_expr(ty),
            uparams: self.get_uparams(params),
        }
    }

    pub(super) fn apply(
        &mut self,
        Record { index, value }: Record<'_>,
    ) -> Result<(), Box<dyn Error>> {
        use Value::{
            App, Axiom, Bvar, Const, Def, ForallE, Imax, Inductive, Lam, LetE, Max, Mdata, Meta,
            NatVal, Num, Opaque, Param, Proj, Quot, Sort, Str, StrVal, Succ, Thm,
        };
        let idx = || index.ok_or("missing export index");
        match value {
            Meta(meta) => {
                ensure!(
                    self.format.is_none() && self.declars.is_empty(),
                    "misplaced export header"
                );
                self.format = Some(check_semver(&meta)?);
            }
            Str { pre, str } => {
                let name = Name::Str(self.get_name(pre), self.intern_str(&str));
                self.push_name(idx()?, name);
            }
            Num { pre, i } => self.push_name(idx()?, Name::Num(self.get_name(pre), i.into())),
            Succ(l) => self.push_level(idx()?, Level::Succ(self.get_level(l))),
            Max([l, r]) => {
                self.push_level(idx()?, Level::Max(self.get_level(l), self.get_level(r)));
            }
            Imax([l, r]) => {
                self.push_level(idx()?, Level::IMax(self.get_level(l), self.get_level(r)));
            }
            Param(n) => self.push_level(idx()?, Level::Param(self.get_name(n))),
            Sort(l) => self.push_expr(
                idx()?,
                ExprNode::leaf(Expr::Sort {
                    level: self.get_level(l),
                }),
            ),
            NatVal(digits) => {
                let big_uint = digits
                    .parse()
                    .map_err(|e| format!("invalid BigUint decimal string: {e}"))?;
                if !self.config.nat_extension {
                    return decline(
                        "Nat lit extension disallowed by checker execution config, but export file contains a nat literal",
                    );
                }
                let lit = BigId::new(self.terms.bignums.intern(big_uint), false);
                self.push_expr(idx()?, ExprNode::leaf(Expr::NatLit { lit }));
            }
            Value::ByteArrayVal(hex) => {
                ensure!(
                    self.format == Some(ExportFormat::V32),
                    "byte array requires format 3.2"
                );
                ensure!(
                    hex.len().is_multiple_of(2)
                        && hex.bytes().all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f')),
                    "invalid byte array literal"
                );
                if !self.config.nat_extension {
                    return decline("byte array literals require the Nat extension");
                }
                let bytes = (0..hex.len())
                    .step_by(2)
                    .map(|i| u8::from_str_radix(&hex[i..i + 2], 16))
                    .collect::<Result<Box<[_]>, _>>()?;
                let lit = ByteArrayId::new(self.terms.byte_arrays.intern(bytes), false);
                self.push_expr(idx()?, ExprNode::leaf(Expr::ByteArrayLit { lit }));
            }
            StrVal(s) => {
                if !self.config.string_extension {
                    return decline(
                        "String lit extension disallowed by checker execution config, but export file contains a string literal",
                    );
                }
                let lit = self.intern_str(&s);
                self.push_expr(idx()?, ExprNode::leaf(Expr::StringLit { lit }));
            }
            Mdata { .. } => return decline("Expr.mdata is not supported"),
            Const { name, us } => {
                let name = self.get_name(name);
                let levels = self.get_levels(&us);
                self.push_expr(idx()?, ExprNode::leaf(Expr::Const { name, levels }));
            }
            App { r#fn, arg } => self.binary(idx()?, r#fn, arg, ExprNode::app),
            Lam(b) => self.binary(idx()?, b.r#type, b.body, ExprNode::lambda),
            ForallE(b) => self.binary(idx()?, b.r#type, b.body, ExprNode::pi),
            Bvar(u16::MAX) => return decline("bvar index exceeds implementation limit"),
            Bvar(i) => self.push_expr(idx()?, ExprNode::var(i)),
            LetE {
                r#type,
                value,
                body,
                nondep,
            } => {
                let ty = self.get_expr(r#type);
                let val = self.get_expr(value);
                let body = self.get_expr(body);
                let node = ExprNode::let_(
                    ty,
                    &self.node(ty),
                    val,
                    &self.node(val),
                    body,
                    &self.node(body),
                    nondep,
                );
                self.push_expr(idx()?, node);
            }
            Proj {
                type_name,
                idx: field,
                r#struct,
            } => {
                let s = self.get_expr(r#struct);
                self.push_expr(
                    idx()?,
                    ExprNode::proj(self.get_name(type_name), field, s, &self.node(s)),
                );
            }
            Axiom {
                is_unsafe: true, ..
            }
            | Opaque {
                is_unsafe: true, ..
            } => return decline("unsafe declarations are not supported"),
            Axiom {
                name,
                r#type,
                level_params,
                ..
            } => {
                let info = self.info(name, r#type, &level_params);
                let name = info.name;
                let axiom = Declar::Axiom { info };
                let name_string = NameDisplay {
                    src: &self.terms,
                    name,
                }
                .to_string();
                match self.config.axiom_policy.decision(&name_string) {
                    AxiomDecision::Allow | AxiomDecision::Warn => self.add_declar(name, axiom),
                    AxiomDecision::Reject => {
                        return Err(format!(
                            "export file declares disallowed axiom {name_string:?}"
                        )
                        .into());
                    }
                }
            }
            Def {
                safety: Safety::Unsafe | Safety::Partial,
                ..
            } => return decline("unsafe and partial definitions are not supported"),
            Def {
                name,
                level_params,
                r#type,
                value,
                hints,
                ..
            } => {
                let info = self.info(name, r#type, &level_params);
                let val = self.get_expr(value);
                self.add_declar(
                    info.name,
                    Declar::Definition {
                        info,
                        val,
                        hint: hints,
                    },
                );
            }
            Thm {
                name,
                level_params,
                r#type,
                value,
            } => {
                let info = self.info(name, r#type, &level_params);
                let val = self.get_expr(value);
                self.add_declar(info.name, Declar::Theorem { info, val });
            }
            Opaque {
                name,
                level_params,
                r#type,
                value,
                ..
            } => {
                let info = self.info(name, r#type, &level_params);
                let val = self.get_expr(value);
                self.add_declar(info.name, Declar::Opaque { info, val });
            }
            Quot { name } => {
                let name = self.get_name(name);
                let info = DeclarInfo {
                    name,
                    uparams: self.get_uparams(&[]),
                    ty: self.quot_type,
                };
                self.add_declar(name, Declar::Quot { info });
            }
            Inductive { types, ctors, recs } => self.inductive(types, &ctors, recs)?,
        }
        Ok(())
    }

    fn inductive(
        &mut self,
        ind_vals: Vec<IndInfo>,
        ctor_vals: &[Constructor],
        recs: Vec<Recursor>,
    ) -> Result<(), Box<dyn Error>> {
        let explicit = self.format == Some(ExportFormat::V32);
        let block_start = self.declars.len();
        let first = ind_vals.first().ok_or("empty inductive block")?;
        let num_params = first.num_params;
        let uparams = self.get_uparams(&first.uparams);
        let large_elim = first.flags.is_some_and(|f| f.has_large_elim);
        let block_size = ind_vals.len() + ctor_vals.len() + if explicit { recs.len() } else { 0 };
        let all_ind_names: Arc<[_]> = Arc::from(
            ind_vals
                .iter()
                .map(|ind| self.get_name(ind.name))
                .collect::<Vec<_>>(),
        );
        let mut constructors = Vec::new();
        for ind in ind_vals {
            if ind.is_unsafe {
                return decline("unsafe declarations are not supported");
            }
            let name = self.get_name(ind.name);
            if explicit {
                ensure!(ind.flags.is_some(), "missing or invalid inductive flags");
                ensure!(ind.num_params == num_params && self.get_uparams(&ind.uparams) == uparams);
                ensure!(self.get_names(&ind.all) == *all_ind_names);
            }
            let ty = self.get_expr(ind.ty);
            let all_ctor_names: Arc<[_]> = Arc::from(self.get_names(&ind.ctors));
            self.mutual_block_sizes
                .insert(name, (block_start, block_size));
            self.add_declar(
                name,
                Declar::Inductive(InductiveData {
                    flags: if explicit { ind.flags } else { None },
                    sort: None,
                    is_data: false,
                    info: DeclarInfo { name, uparams, ty },
                    is_recursive: false,
                    is_nested: false,
                    num_params,
                    num_indices: 0,
                    all_ind_names: all_ind_names.clone(),
                    all_ctor_names,
                }),
            );
            for (idx, ctor_name) in ind.ctors.into_iter().enumerate() {
                let ctor = ctor_vals
                    .iter()
                    .find(|ctor| ctor.name == ctor_name)
                    .ok_or("missing constructor specification")?;
                if explicit {
                    ensure!(
                        !ctor.is_unsafe && ctor.induct == ind.name && usize::from(ctor.cidx) == idx
                    );
                    ensure!(ctor.num_params == num_params && ctor.level_params == ind.uparams);
                }
                let ctor_name = self.get_name(ctor_name);
                let ty = self.get_expr(ctor.ty);
                constructors.push(ConstructorData {
                    info: DeclarInfo {
                        name: ctor_name,
                        uparams,
                        ty,
                    },
                    inductive_name: name,
                    ctor_idx: u16::try_from(idx).expect("too many constructors"),
                    num_params,
                    num_fields: 0,
                });
            }
        }
        ensure!(
            constructors.len() == ctor_vals.len(),
            "unexpected constructor"
        );
        for ctor in constructors {
            self.add_declar(ctor.info.name, Declar::Constructor(ctor));
        }
        if explicit {
            for rec in recs {
                ensure!(!rec.is_unsafe && self.get_names(&rec.all) == *all_ind_names);
                let info = self.info(rec.name, rec.r#type, &rec.level_params);
                let rec_rules = rec
                    .rules
                    .into_iter()
                    .map(|rule| RecRule {
                        ctor_name: self.get_name(rule.ctor),
                        ctor_telescope_size_wo_params: rule.nfields,
                        val: self.get_expr(rule.rhs),
                    })
                    .collect();
                self.add_declar(
                    info.name,
                    Declar::Recursor(RecursorData {
                        info,
                        all_inductives: all_ind_names.clone(),
                        num_params: rec.num_params,
                        num_indices: rec.num_indices,
                        num_motives: rec.num_motives,
                        num_minors: rec.num_minors,
                        rec_rules,
                        large_elim,
                        is_k: rec.k,
                    }),
                );
            }
        }
        Ok(())
    }
}
