// Adapted from leanVM (https://github.com/leanEthereum/leanVM) at 6a633f64, crates/verifier/src/bus.rs.
// MIT OR Apache-2.0; see AGENTS.md.
//! Bus balance and decomposition, then the table sumcheck.

use crate::builder::Val;
use crate::class::{Counts, OneHot, mux};
use crate::multilinear::{Placements, dot, eq_kernel, index_mle, multilinear_eval, padding_weight, poly_eval};
use crate::transcript::{Transcript, sumcheck, switched_sumcheck};
use leanvm_verifier::layout::{
    BUS_BITS, BYTECODE_FINAL_COUNTERS, BusBlock, Form, Layout, MEMORY_0, MEMORY_1, MEMORY_2, MEMORY_FINAL_COUNTERS,
    OP_JUMP, SEP_BYTECODE, SEP_MEM, SEP_STATE, Table, gpow,
};
use leanvm_verifier::{E, N_BUS_TREES as N_TREES};
use std::collections::BTreeMap;

/// The layer slots of the batched GKR over the bus depths of a range. Slot `i` is layer `i` of each class. The root
/// layer takes one variable at an odd depth and two at an even depth, each later slot two. `active[i]` switches slot
/// `i + 1`, and the last round of a later slot runs at an even depth only.
struct GkrSlots {
    depth: usize,
    even: Val,
    active: Vec<Val>,
}

impl GkrSlots {
    fn new(depth: &OneHot) -> Self {
        let even: Vec<Val> = (depth.low..=depth.high())
            .map(|d| Val::from(E::new(u64::from(d % 2 == 0), 0, 0)))
            .collect();
        let below = depth.mask();
        Self {
            depth: depth.high(),
            even: depth.select(&even),
            active: (1..depth.high().div_ceil(2)).map(|slot| below[2 * slot]).collect(),
        }
    }
}

/// The batched GKR returns the count root, its point zeta and the leaf values of all [`N_TREES`] trees at zeta. Zeta
/// has the largest depth of the range and is zero past the depth of the class.
fn verify_gkr_grand_products(slots: &GkrSlots, transcript: &mut Transcript) -> (Val, Vec<Val>, Vec<Val>) {
    let (shared, count) = (transcript.next_scalar(), transcript.next_scalar());
    let values = vec![shared, shared, count];
    let combiner = transcript.sample();
    let claim = poly_eval(&values, combiner);
    let odd = Val::ONE + slots.even;
    let keep = (values.clone(), vec![Val::ZERO; 2]);
    let root = transcript.switched(odd, keep, |t| children(t, &values, claim, combiner, 1));
    let (mut values, mut point) = transcript.switched(slots.even, root, |t| children(t, &values, claim, combiner, 2));

    for &active in &slots.active {
        let keep = (values.clone(), [&point[..], &[Val::ZERO; 2]].concat());
        (values, point) = transcript.switched(active, keep, |t| layer(t, slots.even, &values, &point));
    }
    point.truncate(slots.depth);
    (count, point, values)
}

/// A layer after the root samples its combiner, runs a round for each coordinate of the point, the last one at an even
/// depth only, and reads the children of two levels.
fn layer(transcript: &mut Transcript, even: Val, values: &[Val], point: &[Val]) -> (Vec<Val>, Vec<Val>) {
    let combiner = transcript.sample();
    let claim = poly_eval(values, combiner);
    let (&last, rest) = point.split_last().expect("a point below the root layer");
    let rounds: Vec<(Val, Option<Val>)> = (rest.iter().map(|&p| (Val::ONE, Some(p))))
        .chain([(even, Some(last))])
        .collect();
    let (x, claim) = switched_sumcheck(transcript, claim, 5, &rounds);
    let (values, y) = children(transcript, values, claim, combiner, 2);
    (values, [y, x].concat())
}

/// Reads each tree's children of a step, checks their products against the claim, and evaluates them at `y`, padded to
/// two coordinates. Inside an inactive step the children of a tree are its value, then ones, so the check holds.
fn children(
    transcript: &mut Transcript,
    values: &[Val],
    claim: Val,
    combiner: Val,
    step: usize,
) -> (Vec<Val>, Vec<Val>) {
    let children: Vec<Vec<Val>> = (values.iter())
        .map(|value| {
            let padding = |at: usize| if at == 0 { value.value() } else { E::ONE };
            (0..1 << step)
                .map(|at| transcript.next_scalar_or(padding(at)))
                .collect()
        })
        .collect();
    let products: Vec<Val> = children.iter().map(|child| child.iter().copied().product()).collect();
    claim.assert_eq(poly_eval(&products, combiner));
    let y = transcript.samples(step);
    let values = children.iter().map(|child| multilinear_eval(child, &y)).collect();
    (values, [y, vec![Val::ZERO; 2 - step]].concat())
}

/// The first coordinates of `point` that `mask` covers, zero where the mask is zero.
fn masked(point: &[Val], mask: &[Val]) -> Vec<Val> {
    point.iter().zip(mask).map(|(&p, &m)| p * m).collect()
}

/// A polynomial of degree at most 2 in a table's columns whose coefficients are circuit values.
#[derive(Clone, Default)]
pub struct SymForm(BTreeMap<Vec<usize>, Val>);

impl SymForm {
    fn constant(value: Val) -> Self {
        Self(BTreeMap::from([(vec![], value)]))
    }

    fn add_terms<'a>(&mut self, terms: impl Iterator<Item = (&'a [usize], Val)>, weight: Val) {
        for (monomial, coefficient) in terms {
            *self.0.entry(monomial.to_vec()).or_default() += weight * coefficient;
        }
    }

    fn add_form(&mut self, form: &Form, weight: Val) {
        self.add_terms(form.terms().map(|(monomial, c)| (monomial, Val::from(c))), weight);
    }

    fn add_scaled(&mut self, other: &SymForm, weight: Val) {
        self.add_terms(other.0.iter().map(|(monomial, &c)| (&monomial[..], c)), weight);
    }

    fn evaluate(&self, column: &[Val]) -> Val {
        (self.0.iter())
            .map(|(monomial, &c)| monomial.iter().fold(c, |acc, &index| acc * column[index]))
            .sum()
    }
}

pub struct ColumnClaim {
    pub column: usize,
    pub point: Vec<Val>,
    pub value: Val,
}

/// Each bus tree has its blocks, framework fingerprints, tuple weights and beta.
type Side<'a> = (&'a [BusBlock], Vec<Val>, &'a [Val], Val);

pub struct BusResult {
    pub claims: Vec<ColumnClaim>,
    pub bytecode_point: Vec<Val>,
    pub bytecode_value: Val,
    pub point: Vec<Val>,
    pub forms: Vec<Vec<SymForm>>,
    pub totals: Vec<Val>,
}

/// The verifier reads the fingerprint, the batched GKR, the framework columns at zeta, then the bytecode share and its
/// sumcheck. Each entry in `rows` gives one table's row count in bits. `layout` is the layout of the largest class of
/// the range.
pub fn verify_bus_balance(
    layout: &Layout,
    counts: &Counts,
    placements: &Placements,
    rows: &[Vec<Val>],
    transcript: &mut Transcript,
) -> BusResult {
    let weights = transcript.samples(1 << BUS_BITS);
    let beta = transcript.sample();
    let slots = GkrSlots::new(&counts.stacking.depth);
    let (count_root, point, tree_values) = verify_gkr_grand_products(&slots, transcript);
    count_root.assert_nonzero();

    let memory_low = &masked(&point, &counts.memory.mask());
    let bytecode_low = &point[..layout.log_bytecode];
    let memory = transcript.next_scalars(3);
    let memory_final = transcript.next_scalar();
    let bytecode_final = transcript.next_scalar();
    let claim = |column: usize, point: &[Val], value: Val| ColumnClaim {
        column,
        point: point.to_vec(),
        value,
    };
    let mut claims: Vec<ColumnClaim> = [MEMORY_0, MEMORY_1, MEMORY_2]
        .map(|column| claim(column, memory_low, memory[column]))
        .into();
    claims.push(claim(MEMORY_FINAL_COUNTERS, memory_low, memory_final));
    claims.push(claim(BYTECODE_FINAL_COUNTERS, bytecode_low, bytecode_final));
    let memory_index = index_mle(memory_low);
    let bytecode_index = index_mle(bytecode_low);

    let bytecode_share = transcript.next_scalar();
    let (slot_point, claim) = sumcheck(transcript, bytecode_share, 3, &[None; BUS_BITS]);
    let bytecode_value = transcript.next_scalar();
    let bytecode_point = [bytecode_low, &slot_point].concat();
    claim.assert_eq(dot(&eq_kernel(&slot_point), &weights) * bytecode_value);

    let framework = |pc: Val, memory_count: Val, bytecode_count: Val| {
        let sep = |value: E| Val::from(value);
        vec![
            dot(&weights[..3], &[sep(SEP_STATE), pc, Val::from(gpow(0))]),
            dot(
                &weights[..6],
                &[
                    sep(SEP_MEM),
                    memory_index,
                    memory_count,
                    memory[0],
                    memory[1],
                    memory[2],
                ],
            ),
            dot(&weights[..3], &[sep(SEP_BYTECODE), bytecode_index, bytecode_count]) + bytecode_share,
        ]
    };

    let pads: Vec<Val> = (rows.iter().zip(&counts.heights))
        .map(|(bits, height)| padding_weight(&masked(&point, &height.mask()), bits))
        .collect();
    let final_pc = Val::from(gpow((1 << layout.log_bytecode) - 1));
    let sides: [Side; N_TREES] = [
        (
            &layout.push,
            framework(Val::from(gpow(0)), Val::ONE, Val::ONE),
            &weights,
            beta,
        ),
        (
            &layout.pull,
            framework(final_pc, memory_final, bytecode_final),
            &weights,
            beta,
        ),
        (&layout.count, vec![], &[Val::ONE], Val::ZERO),
    ];

    let mut totals = Vec::new();
    let mut forms = vec![vec![SymForm::default(); N_TREES]; layout.tables.len()];
    for (side, (blocks, framework_fingerprints, side_weights, side_beta)) in sides.into_iter().enumerate() {
        let [framework_selectors, table_selectors] = placements.bus_selectors(side, &point);
        let shifted: Vec<Val> = framework_fingerprints.iter().map(|&f| side_beta + f).collect();
        let known = dot(&framework_selectors, &shifted);
        let mut padding_rows = Val::ZERO;
        for (&selector, block) in table_selectors.iter().zip(blocks) {
            let mut block_form = SymForm::constant(side_beta);
            for (slot, coordinate) in block.coordinates.iter().enumerate() {
                block_form.add_form(coordinate, side_weights[slot]);
            }
            forms[block.owner][side].add_scaled(&block_form, selector);
            let padding: Vec<Val> = layout.tables[block.owner]
                .padding
                .iter()
                .map(|&p| Val::from(p))
                .collect();
            padding_rows += selector * pads[block.owner] * (block_form.evaluate(&padding) + Val::ONE);
        }
        let ones_padding = framework_selectors.into_iter().chain(table_selectors).sum::<Val>() + Val::ONE;
        totals.push(tree_values[side] + known + ones_padding + padding_rows);
    }

    BusResult {
        claims,
        bytecode_point,
        bytecode_value,
        point,
        forms,
        totals,
    }
}

/// Only JUMP contributes table constraints. They are `b + v_cond w` and `v_cond (b + 1)`.
pub fn constraints(table: &Table, columns: &[Val]) -> Vec<Val> {
    if table.opcode != OP_JUMP {
        return vec![];
    }
    let [condition, inverse, flag] = ["v_cond", "w", "b"].map(|name| {
        columns[table
            .columns
            .iter()
            .position(|column| column == name)
            .expect("a JUMP column")]
    });
    vec![flag + condition * inverse, condition * (flag + Val::ONE)]
}

/// A table's point, and its columns' evaluations there.
pub type TableEvaluations = (Vec<Val>, Vec<Val>);

/// The table sumcheck at the heights of `counts`. It runs a round for each variable of the largest height of the range,
/// the rounds past the largest height of the class first and inactive. Each table's point has the length of its
/// largest height, zero past its height.
pub fn table_sumcheck(
    tables: &[Table],
    counts: &Counts,
    bus_forms: &[Vec<SymForm>],
    constraint_powers: &[Val],
    form_powers: &[Val],
    equality_point: &[Val],
    target: Val,
    transcript: &mut Transcript,
) -> Vec<TableEvaluations> {
    let below: Vec<Vec<Val>> = counts.heights.iter().map(OneHot::mask).collect();
    let n_rounds = counts.heights.iter().map(OneHot::high).max().unwrap_or(0);
    let inside = |table: usize, variable: usize| below[table].get(variable).copied().unwrap_or(Val::ZERO);
    // `[variable < H]` for the largest height `H` of the class.
    let active: Vec<Val> = (0..n_rounds)
        .map(|variable| {
            let each: Vec<Val> = (0..tables.len()).map(|table| inside(table, variable)).collect();
            if each.contains(&Val::ONE) {
                Val::ONE
            } else {
                Val::ONE + each.into_iter().map(|a| Val::ONE + a).product::<Val>()
            }
        })
        .collect();
    let rounds: Vec<(Val, Option<Val>)> = active.iter().rev().map(|&sel| (sel, None)).collect();
    let (challenges, claim) = switched_sumcheck(transcript, target, 4, &rounds);
    let point: Vec<Val> = challenges.into_iter().rev().collect();
    let mut weights = vec![Val::ONE; tables.len()];
    for (variable, (&challenge, &active)) in point.iter().zip(&active).enumerate() {
        let equality = Val::ONE + equality_point[variable] + challenge;
        let outside = challenge + Val::ONE + active;
        for (table, weight) in weights.iter_mut().enumerate() {
            *weight *= mux(inside(table, variable), equality, outside);
        }
    }

    let mut rows = Vec::with_capacity(tables.len());
    for (table, mask) in tables.iter().zip(&below) {
        let point = masked(&point, mask);
        let values = transcript.next_scalars(table.width());
        rows.push((point, values));
    }
    let mut terminal = Val::ZERO;
    let mut cursor = 0;
    for (((table, (_, evaluations)), forms), &weight) in tables.iter().zip(&rows).zip(bus_forms).zip(&weights) {
        let table_constraints = constraints(table, evaluations);
        assert_eq!(table_constraints.len(), table.n_constraints());
        let summand = dot(
            &constraint_powers[cursor..cursor + table_constraints.len()],
            &table_constraints,
        );
        let form_values: Vec<Val> = forms.iter().map(|form| form.evaluate(evaluations)).collect();
        terminal += weight * (summand + dot(form_powers, &form_values));
        cursor += table_constraints.len();
    }
    terminal.assert_eq(claim);
    rows
}
