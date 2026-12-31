// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The sizes of the class of a run among the classes of a range, as one-hot vectors, and the values that depend on
//! them. A value that each class of the range shares is a constant and records no gate.

use crate::builder::{Val, booleans};
use crate::multilinear::{Stacking, eq_kernel};
use crate::whir::Ladder;
use leanvm_verifier::derive_config;
use leanvm_verifier::layout::Layout;

/// A size between two bounds as the one-hot vector of its value: `entries[k - low] = [value = k]`. `value` is the
/// hint of the witness.
#[derive(Clone, Debug)]
pub struct OneHot {
    pub low: usize,
    pub value: usize,
    pub entries: Vec<Val>,
}

impl OneHot {
    /// The one-hot of `value` in `low..=high`: boolean hints of `value - low`, their equality table, and the entries
    /// past `high` pinned to zero. The caller gives a hint in `low..=high`.
    pub fn new(low: usize, high: usize, value: usize) -> Self {
        assert!(low <= value && value <= high, "a hint in the range");
        let width = (high - low + 1).next_power_of_two().trailing_zeros() as usize;
        let index = value - low;
        assert!(index < 1 << width, "a hint of the index bits");
        let bits = booleans(&(0..width).map(|k| index >> k & 1 == 1).collect::<Vec<_>>());
        let mut entries = eq_kernel(&bits);
        (entries.split_off(high - low + 1).into_iter()).for_each(|outside| outside.assert_eq(Val::ZERO));
        Self { low, value, entries }
    }

    pub fn high(&self) -> usize {
        self.low + self.entries.len() - 1
    }

    /// `sum_k values[k - low] [value = k]`, with the entries of one value summed first. The value itself when all are
    /// equal.
    pub fn select(&self, values: &[Val]) -> Val {
        assert_eq!(values.len(), self.entries.len());
        if values.iter().all(|&v| v == values[0]) {
            return values[0];
        }
        let mut distinct: Vec<(Val, Val)> = Vec::new();
        for (&entry, &value) in self.entries.iter().zip(values) {
            match distinct.iter_mut().find(|(v, _)| *v == value) {
                Some((_, sum)) => *sum += entry,
                None => distinct.push((value, entry)),
            }
        }
        (distinct.into_iter())
            .filter(|&(value, _)| value != Val::ZERO)
            .map(|(value, sum)| sum * value)
            .sum()
    }

    /// The mask `[j < value]` for each `j < high`, a constant where each value of the range agrees.
    pub fn mask(&self) -> Vec<Val> {
        let mut mask = vec![Val::ONE; self.high()];
        let mut above = Val::ZERO;
        for j in (self.low..self.high()).rev() {
            above += self.entries[j + 1 - self.low];
            mask[j] = above;
        }
        mask
    }
}

/// `on` where `sel` is one, `off` where it is zero: `sel (on + off) + off`. A constant selector records no gate.
pub fn mux(sel: Val, on: Val, off: Val) -> Val {
    match sel {
        _ if sel == Val::ONE => on,
        _ if sel == Val::ZERO => off,
        _ => sel * (on + off) + off,
    }
}

/// The constraint `sel (a + b) = 0`: `a = b` where `sel` is one. A constant selector gives `a = b` or nothing.
pub fn assert_eq_if(sel: Val, a: Val, b: Val) {
    match sel {
        _ if sel == Val::ONE => a.assert_eq(b),
        _ if sel == Val::ZERO => {}
        _ => {
            let difference = a + b;
            if difference != Val::ZERO {
                let constant = Val::from(difference.value());
                assert_ne!(
                    difference, constant,
                    "a guard on two different constants forces the selector to zero"
                );
                (sel * difference).assert_eq(Val::ZERO);
            }
        }
    }
}

/// The sizes of the class that the phases read: the one-hots of the announced sizes, the sizes that the stacking
/// derives from them, and the WHIR ladder as a selection by the stack log and the inverse rate.
pub struct Counts {
    pub memory: OneHot,
    pub heights: Vec<OneHot>,
    pub rate: OneHot,
    pub stacking: Stacking,
    pub ladder: Ladder,
}

impl Counts {
    /// `layout` is the layout of the largest class of the range, the structure of the circuit.
    pub fn new(memory: OneHot, heights: Vec<OneHot>, rate: OneHot, layout: &Layout) -> Self {
        let stacking = Stacking::new(&memory, &heights, layout);
        let configs = (stacking.stack.low..=stacking.stack.high())
            .map(|stack_log| {
                (rate.low..=rate.high())
                    .map(|log_inv_rate| derive_config(stack_log, log_inv_rate).expect("a ladder of each class"))
                    .collect()
            })
            .collect();
        let ladder = Ladder::new(stacking.stack.clone(), rate.clone(), stacking.lanes.clone(), configs);
        Self {
            memory,
            heights,
            rate,
            stacking,
            ladder,
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::builder::{Val, booleans, record};
    use crate::class::{OneHot, mux};
    use crate::multilinear::eq_kernel;
    use leanvm_verifier::E;

    /// For each value of a range, the one-hot selects the value's entries and its mask, the circuit is the same, and
    /// the witness satisfies it. One value records no gate. An index past the range, in the gates of `OneHot::new`, has
    /// no satisfying witness.
    #[test]
    fn a_one_hot_selects_its_value() {
        let word = |k: usize| Val::from(E::new(k as u64, 0, 0));
        for (low, high) in [(3usize, 3), (3, 4), (5, 7), (2, 6)] {
            let mut circuits = Vec::new();
            for value in low..=high {
                let ((), circuit, witness) = record(|| {
                    let one_hot = OneHot::new(low, high, value);
                    let words: Vec<Val> = (low..=high).map(|k| word(3 * k + 1)).collect();
                    assert_eq!(one_hot.select(&words).value(), word(3 * value + 1).value());
                    let mask: Vec<E> = one_hot.mask().iter().map(|m| m.value()).collect();
                    assert_eq!(
                        mask,
                        (0..high)
                            .map(|j| E::new(u64::from(j < value), 0, 0))
                            .collect::<Vec<_>>()
                    );
                    let on = Val::free(E::new(5, 6, 7));
                    let picked = mux(one_hot.entries[0], on, Val::from(E::new(1, 2, 3))).value();
                    assert_eq!(picked == on.value(), value == low);
                    assert_eq!(one_hot.select(&vec![word(9); high - low + 1]), word(9));
                });
                assert_eq!(circuit.check(&witness, &[]), Ok(()), "{value} in {low}..={high}");
                assert!(low < high || circuit.gates.is_empty());
                circuits.push(circuit);
            }
            assert!(circuits.windows(2).all(|pair| pair[0] == pair[1]));

            let span = high - low + 1;
            let cheat = |index: usize| {
                let width = span.next_power_of_two().trailing_zeros() as usize;
                let bits = booleans(&(0..width).map(|k| index >> k & 1 == 1).collect::<Vec<_>>());
                (eq_kernel(&bits).split_off(span).into_iter()).for_each(|outside| outside.assert_eq(Val::ZERO));
            };
            let (_, honest, _) = record(|| OneHot::new(low, high, low));
            for index in span..span.next_power_of_two() {
                let ((), circuit, witness) = record(|| cheat(index));
                assert_eq!(circuit, honest);
                assert!(circuit.check(&witness, &[]).is_err(), "index {index} in {low}..={high}");
            }
        }
    }
}
