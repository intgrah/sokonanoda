use super::Parser;
use super::general::{Binder, Record, Value};
use crate::term::expr::ExprNode;
use std::error::Error;

impl Parser {
    pub(super) fn run_over(&mut self, mut input: &[u8]) -> Result<(), Box<dyn Error>> {
        while !input.is_empty() {
            let mut c = Cursor(input);
            if input.len() >= 64
                && let Some((idx, fun, arg)) = c.app()
            {
                self.binary(idx, fun, arg, ExprNode::app);
                input = c.0;
            } else {
                input = self.other(input)?;
            }
        }
        Ok(())
    }

    #[inline(never)]
    fn other<'a>(&mut self, input: &'a [u8]) -> Result<&'a [u8], Box<dyn Error>> {
        let mut c = Cursor(input);
        if let Some(record) = c.record() {
            self.apply(record)?;
            return Ok(c.0);
        }
        let (line, tail) = match input.iter().position(|&b| b == b'\n') {
            Some(i) => input.split_at(i + 1),
            None => (input, &[][..]),
        };
        let record = if matches!(line.get(2), Some(b'd' | b't'))
            && let Ok(value) = serde_json::from_slice::<Value>(line)
        {
            Record { index: None, value }
        } else {
            serde_json::from_slice(line)?
        };
        self.apply(record)?;
        Ok(tail)
    }
}

struct Cursor<'a>(&'a [u8]);

impl<'a> Cursor<'a> {
    #[inline(always)]
    fn app(&mut self) -> Option<(u32, u32, u32)> {
        let arg = self.index(br#"{"app":{"arg":"#)?;
        let fun = self.index(br#","fn":"#)?;
        let idx = self.index(br#"},"ie":"#)?;
        self.eat(b"}\n")?;
        Some((idx, fun, arg))
    }

    fn record(&mut self) -> Option<Record<'a>> {
        use Value::{Const, ForallE, Lam, LetE, Num, Str};
        let (index, value) = match self.0.get(2..4)? {
            b"ie" => {
                let i = self.index(br#"{"ie":"#)?;
                let v = if self.eat(br#","lam":"#).is_some() {
                    Lam(self.binder()?)
                } else {
                    let body = self.index(br#","letE":{"body":"#)?;
                    self.index(br#","name":"#)?;
                    self.eat(br#","nondep":"#)?;
                    let nondep = self.boolean()?;
                    let r#type = self.index(br#","type":"#)?;
                    let value = self.index(br#","value":"#)?;
                    self.eat(b"}")?;
                    LetE {
                        body,
                        nondep,
                        r#type,
                        value,
                    }
                };
                (Some(i), v)
            }
            b"fo" => {
                self.eat(br#"{"forallE":"#)?;
                let b = self.binder()?;
                (Some(self.index(br#","ie":"#)?), ForallE(b))
            }
            b"in" => {
                let i = self.index(br#"{"in":"#)?;
                let v = if self.0.get(2) == Some(&b'n') {
                    let i = self.index(br#","num":{"i":"#)?;
                    let pre = self.index(br#","pre":"#)?;
                    Num { pre, i }
                } else {
                    let pre = self.index(br#","str":{"pre":"#)?;
                    self.eat(br#","str":"#)?;
                    Str {
                        pre,
                        str: self.string()?.into(),
                    }
                };
                self.eat(b"}")?;
                (Some(i), v)
            }
            b"co" => {
                let name = self.index(br#"{"const":{"name":"#)?;
                let us = self.indices(br#","us":"#)?;
                (Some(self.index(br#"},"ie":"#)?), Const { name, us })
            }
            _ => return None,
        };
        self.eat(b"}\n")?;
        Some(Record { index, value })
    }

    fn binder(&mut self) -> Option<Binder> {
        self.eat(br#"{"binderInfo":"#)?;
        self.string()?;
        let body = self.index(br#","body":"#)?;
        self.index(br#","name":"#)?;
        let r#type = self.index(br#","type":"#)?;
        self.eat(b"}")?;
        Some(Binder { r#type, body })
    }

    fn indices(&mut self, prefix: &[u8]) -> Option<Vec<u32>> {
        self.eat(prefix)?;
        self.eat(b"[")?;
        let mut items = Vec::new();
        if !self.0.starts_with(b"]") {
            items.push(self.uint()?);
            while self.eat(b",").is_some() {
                items.push(self.uint()?);
            }
        }
        self.eat(b"]")?;
        Some(items)
    }

    fn string(&mut self) -> Option<&'a str> {
        self.eat(b"\"")?;
        let n = self
            .0
            .iter()
            .position(|&b| matches!(b, b'"' | b'\\' | 0..=31))?;
        let (s, rest) = self.0.split_at(n);
        self.0 = rest.strip_prefix(b"\"")?;
        std::str::from_utf8(s).ok()
    }

    fn boolean(&mut self) -> Option<bool> {
        if self.eat(b"true").is_some() {
            Some(true)
        } else {
            self.eat(b"false")?;
            Some(false)
        }
    }

    #[inline(always)]
    fn eat(&mut self, prefix: &[u8]) -> Option<()> {
        self.0 = self.0.strip_prefix(prefix)?;
        Some(())
    }

    #[inline(always)]
    fn index(&mut self, prefix: &[u8]) -> Option<u32> {
        self.eat(prefix)?;
        self.uint()
    }

    #[inline(always)]
    fn uint(&mut self) -> Option<u32> {
        let (bytes, rest) = self.0.split_first_chunk::<8>()?;
        let x = u64::from_le_bytes(*bytes) ^ DIGIT_BIAS;
        if bytes[0] == b'0' {
            self.0 = &self.0[1..];
            return Some(0);
        }
        let non_digit = (x.wrapping_add(0x7676_7676_7676_7676) | x) & 0x8080_8080_8080_8080;
        if non_digit != 0 {
            let run = non_digit.trailing_zeros() / 8;
            if run == 0 {
                return None;
            }
            self.0 = &self.0[run as usize..];
            return packed_digits(x, run).try_into().ok();
        }
        self.0 = rest;
        let mut value = packed_digits(x, 8);
        if let [digit @ b'0'..=b'9', tail @ ..] = rest {
            value = value * 10 + u64::from(*digit - b'0');
            self.0 = tail;
        }
        value.try_into().ok()
    }
}

const DIGIT_BIAS: u64 = 0x3030_3030_3030_3030;

#[inline(always)]
fn packed_digits(unbiased: u64, run: u32) -> u64 {
    const MASK: u64 = 0x0000_00FF_0000_00FF;
    const MUL1: u64 = 0x000F_4240_0000_0064;
    const MUL2: u64 = 0x0000_2710_0000_0001;
    let v = unbiased << ((8 - run) * 8);
    let x = v.wrapping_mul(10).wrapping_add(v >> 8);
    (((x & MASK).wrapping_mul(MUL1)).wrapping_add(((x >> 16) & MASK).wrapping_mul(MUL2))) >> 32
}
