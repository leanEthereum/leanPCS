// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! pi1's layout as words for the Lean runner `pi1-setup-diff` (`formal/tools`), the fields in order.

use leanvm_rec_1::setup::{Block, Column, Layout};
use std::iter::once;

/// Each item's words after the count of the items.
fn list<T>(xs: &[T], words: impl Fn(&T) -> Vec<u64>) -> Vec<u64> {
    once(xs.len() as u64).chain(xs.iter().flat_map(words)).collect()
}

fn column(c: &Column) -> Vec<u64> {
    vec![c.stack as u64, c.offset as u64, c.vars as u64]
}

fn columns(cs: &[Column]) -> Vec<u64> {
    list(cs, column)
}

pub fn layout_words(l: &Layout) -> Vec<u64> {
    let block = |b: &Block| {
        [
            vec![b.offset, b.vars as u64],
            columns(&b.value),
            column(&b.sigma),
            columns(&b.b),
            columns(&b.q),
        ]
        .concat()
    };
    let r = &l.records;
    [
        vec![
            l.packs.log as u64,
            l.packs.overflow as u64,
            l.packs.nested as u64,
            l.gate_vars as u64,
        ],
        list(&l.operands, |o| columns(o)),
        columns(&l.pack),
        columns(&l.masks),
        columns(&l.quotient),
        columns(&l.lanes),
        columns(&l.raw),
        list(&l.blocks, block),
        vec![r.vars as u64],
        column(&r.lev),
        list(&r.fields, |f| columns(f)),
        column(&r.ord),
        vec![r.offset],
        columns(&r.b),
        columns(&r.q),
        vec![l.public],
        list(&l.ports, |k| vec![k.0]),
        column(&l.bytecode),
        list(&l.stacks, |&s| vec![s as u64]),
        list(&l.fixed, |&b| vec![u64::from(b)]),
    ]
    .concat()
}
