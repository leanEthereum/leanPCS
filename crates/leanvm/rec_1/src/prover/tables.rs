// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The circuit witness supplies the packed state and raw lanes in `C1`, the other columns as values on `V_r`, and
//! the public ports.

use crate::circuit::Cell;
use crate::setup::{C1, Column, INPUT_PORTS, Setup, stack_words, to_basis, words_mut};
use leanvm_statement::field::E;
use packed_chi::LANES;
use packed_chi::prover::witness;
use pcs_claim::Words;
use primitives::field::F64;
use quotient::domain::point;
use std::array::from_fn;
use std::collections::HashMap;

pub struct Tables {
    /// The packed state of each table and the raw lanes occupy the first words of `C1`. The other columns start at
    /// zero.
    pub words: Words,
    /// The lane values in the copy argument.
    pub lanes: Vec<Vec<F64>>,
    /// The gate operands' limbs, the pack table's limbs, the records' fields' limbs, a column each.
    pub operands: [[Vec<F64>; 3]; 4],
    pub pack: [Vec<F64>; 3],
    pub fields: [[Vec<F64>; 3]; 2],
    /// The second half's ordinals.
    pub ord: Vec<F64>,
    /// Four public-input words precede the bytecode point and its value.
    pub ports: Vec<E>,
}

impl Tables {
    pub fn new(setup: &Setup, witness: &[u64]) -> Self {
        let layout = &setup.layout;
        let circuit = &setup.circuit;
        let word = |cell: Cell| F64(witness[cell as usize]);
        let column = |vars: usize, value: &dyn Fn(usize) -> Option<F64>| -> Vec<F64> {
            (0..1 << vars).map(|i| value(i).unwrap_or(F64::ZERO)).collect()
        };
        let operand = |x: usize, i: usize| circuit.gates.get(i).map(|g| g.operands()[x]);
        let m = layout.records.vars;
        let public = &circuit.public;
        let inputs: Vec<[u64; LANES]> = circuit
            .permutations
            .iter()
            .map(|call| call.input.map(|c| witness[c as usize]))
            .collect();
        let mut words = stack_words(setup.ends[C1], setup.memory);
        let (columns, raw) = words_mut(&mut words).split_at_mut(layout.packs.b_words());
        witness::write(layout.packs, &inputs, columns, raw);
        let lanes = layout
            .raw
            .iter()
            .map(|raw| words[raw.offset..][..1 << raw.vars].to_vec())
            .collect();
        Self {
            words,
            lanes,
            operands: from_fn(|x| from_fn(|j| column(layout.gate_vars, &|i| operand(x, i).map(|o| word(o[j]))))),
            pack: from_fn(|j| column(layout.pack[j].vars, &|r| setup.packed.get(r).map(|t| word(t[j])))),
            fields: from_fn(|k| from_fn(|j| column(m + 1, &|x| setup.records[x].map(|r| word(r[k][j]))))),
            ord: setup.ordinals(witness),
            ports: public[..INPUT_PORTS]
                .iter()
                .map(|&c| E::new(word(c).0, 0, 0))
                .chain(
                    public[INPUT_PORTS..]
                        .chunks(3)
                        .map(|x| E::new(word(x[0]).0, word(x[1]).0, word(x[2]).0)),
                )
                .collect(),
        }
    }

    /// Writes the columns' coefficients in basis `B` to `C1`'s words, the lanes from the raw lanes there.
    pub fn write(&self, setup: &Setup, lanes: &[Vec<F64>], words: &mut [F64]) {
        let layout = &setup.layout;
        let mut write = |column: Column, values: &[F64]| {
            words[column.offset..][..values.len()].copy_from_slice(&to_basis(values));
        };
        layout.lanes.iter().zip(lanes).for_each(|(&c, v)| write(c, v));
        for (limbs, values) in layout.operands.iter().zip(&self.operands) {
            limbs.iter().zip(values).for_each(|(&c, v)| write(c, v));
        }
        layout.pack.iter().zip(&self.pack).for_each(|(&c, v)| write(c, v));
        for (limbs, values) in layout.records.fields.iter().zip(&self.fields) {
            limbs.iter().zip(values).for_each(|(&c, v)| write(c, v));
        }
        write(layout.records.ord, &self.ord);
    }
}

/// `E` from its limbs, one or three.
pub fn element(limbs: &[&[F64]], i: usize) -> E {
    let limb = |j: usize| limbs.get(j).map_or(0, |l| l[i].0);
    E::new(limb(0), limb(1), limb(2))
}

/// The limbs of `values`.
pub fn limbs(values: &[E]) -> [Vec<F64>; 3] {
    from_fn(|j| values.iter().map(|x| F64([x.c0, x.c1, x.c2][j])).collect())
}

impl Setup {
    /// Each second-half ordinal names a matching first-half record. A record without a match receives an unused
    /// first-half tag.
    pub fn ordinals(&self, witness: &[u64]) -> Vec<F64> {
        let half = self.records.len() / 2;
        let value = |row: usize| {
            let record = self.records[row].map_or([0; 6], |r| from_fn(|i| witness[r[i / 3][i % 3] as usize]));
            (self.levels[row], record)
        };
        let mut open: HashMap<(u64, [u64; 6]), Vec<usize>> = HashMap::new();
        (0..half)
            .rev()
            .for_each(|row| open.entry(value(row)).or_default().push(row));
        let mut matched: Vec<Option<usize>> = (0..half)
            .map(|i| open.get_mut(&value(half + i)).and_then(Vec::pop))
            .collect();
        let mut free: Vec<usize> = open.into_values().flatten().collect();
        free.sort_unstable();
        let mut free = free.into_iter();
        matched
            .iter_mut()
            .filter(|row| row.is_none())
            .for_each(|row| *row = free.next());
        let offset = self.layout.records.offset;
        matched
            .into_iter()
            .map(|row| point((offset + row.expect("a match") as u64) as usize))
            .collect()
    }
}
