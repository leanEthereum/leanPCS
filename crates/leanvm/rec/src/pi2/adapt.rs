// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The circuit compiler's description (`crate::circuit::spec`, the PIOP-facing interface) as the PIOP's
//! [`Circuit`], and its public inputs as the stream's public data.
//!
//! - Every (block, role) pair whose formula is not a forward is a [`Pair`]; a `Port` pair is marked pull-less
//!   (its positions are the holes, to which nothing pushes: the linear copy argument forces their values to zero,
//!   `docs/recursion.md`; [`adapt`] checks that no formula reads a hole).
//! - A port's push is a fingerprint of its limbs that the verifier evaluates from the public data as the proof frame
//!   carries it: three limbs (an element of `E`, a zero check) as `L_0 + Y L_1 + Y² L_2`, which is
//!   the element itself; four limbs (the statement) as `(L_0 + Y L_1) + γ (L_2 + Y L_3)`, its two 16-byte halves; five
//!   limbs (a root, a claim's hash) as `(L_0 + Y L_1 + Y² L_2) + γ (L_3 + Y L_4)`: a root's bytes `16..40`
//!   as a scalar plus `γ` times its bytes `0..16` (`spec::root_limbs`), a hash's five 8-byte words. Each binds the
//!   limbs (the first is injective on `K³`, the others for all but one `γ`), as the interface's `Σ γ^l L_l` does: its
//!   `Circuit::check` compares the limbs.
//! - The public data: the hashes `h40("leanPCS-claim", claim)` of π1's claims hashed in the circuit (40 bytes each,
//!   in the stream, `Read::Hash`; `docs/frame.md`), π1's roots (40 bytes each, as π1's stream
//!   carries them and a claim encodes them), then its claims' elements (24 bytes each); the statement is the public
//!   input, the proof frame's message, which the seed hashes with the resolved claim.

use leanvm_statement::field::K;
use primitives::field::{F64, F192};

use super::circuit::{Circuit, Coeff, Formula, Lin, Pair, PublicTerm, Read};
use super::prover::PublicValue;
use crate::circuit::compile::Inputs;
use crate::circuit::plan::WitnessPlan;
use crate::circuit::spec;

/// The fingerprint of a port's limbs, on the cells `limbs` (see the module's description).
pub fn port_formula(limbs: &[u8]) -> Formula {
    let y = Coeff::e(F192::Y);
    let coeffs = match limbs.len() {
        3 => vec![Coeff::ONE, y, Coeff::e(F192::Y * F192::Y)],
        4 => vec![Coeff::ONE, y, Coeff::gamma(1), Coeff { gamma: 1, ..y }],
        // A root, a frame payload: `(L_0 + Y L_1 + Y² L_2) + γ (L_3 + Y L_4)`.
        5 => vec![
            Coeff::ONE,
            y,
            Coeff::e(F192::Y * F192::Y),
            Coeff::gamma(1),
            Coeff { gamma: 1, ..y },
        ],
        // A hybrid cut's wide port: `Σ_k γ^k (L_{3k} + Y L_{3k+1} + Y² L_{3k+2})`.
        n if n % 3 == 0 && n >= 6 => (0..n / 3)
            .flat_map(|k| {
                let g = k as u8;
                [
                    Coeff::gamma(g),
                    Coeff { gamma: g, ..y },
                    Coeff {
                        gamma: g,
                        ..Coeff::e(F192::Y * F192::Y)
                    },
                ]
            })
            .collect(),
        n => panic!("a port of {n} limbs"),
    };
    Formula::linear(Lin {
        terms: coeffs.into_iter().zip(limbs.iter().map(|&c| c as u16)).collect(),
        constant: None,
    })
}

fn expr(poly: &spec::Poly) -> Formula {
    let mut f = Formula::default();
    for &(c, k) in &poly.linear {
        f.lin.terms.push((Coeff::k(k.0), c as u16));
    }
    for &(a, b, k) in &poly.quadratic {
        f.products
            .push((Coeff::k(k.0), Lin::cell(a as usize), Lin::cell(b as usize)));
    }
    if poly.constant != leanvm_statement::field::K(0) {
        f.lin.constant = Some(Coeff::k(poly.constant.0));
    }
    f
}

/// How many roots and elements the public inputs hold: one past the largest index the ports and the calls name.
fn public_counts(c: &spec::Circuit) -> (usize, usize) {
    let (mut roots, mut elements) = (0, 0);
    let mut see = |root: Option<u32>, element: Option<u32>| {
        if let Some(i) = root {
            roots = roots.max(i as usize + 1);
        }
        if let Some(i) = element {
            elements = elements.max(i as usize + 1);
        }
    };
    for p in &c.ports {
        match p.source {
            spec::Source::Root(i) => see(Some(i), None),
            spec::Source::ClaimHash(i) => assert!((i as usize) < c.hashed.len(), "a hashed claim's hash"),
            spec::Source::Element(i) => see(None, Some(i)),
            _ => {}
        }
    }
    for w in c.calls.iter().flatten() {
        match *w {
            spec::CallWord::Root(i) | spec::CallWord::RootTail(i) => see(Some(i), None),
            spec::CallWord::Element(i) | spec::CallWord::Pair { element: i, .. } => see(None, Some(i)),
            spec::CallWord::Const(_)
            | spec::CallWord::Side(_)
            | spec::CallWord::SidePair { .. }
            | spec::CallWord::SideRoot(_)
            | spec::CallWord::SideRootTail(_) => {}
        }
    }
    (roots, elements)
}

/// The PIOP's circuit of the interface's. Panics if a formula reads a hole (a port's own cell), whose value is not a
/// value of the circuit (zero).
pub fn adapt(c: &spec::Circuit) -> Circuit {
    let (n, width) = (c.n(), c.width());
    let mut formulas: Vec<Formula> = vec![];
    let mut pairs = vec![];
    for region in &c.regions {
        let holes: Vec<usize> = (0..width)
            .filter(|&k| matches!(region.roles[k], spec::Formula::Port(_)))
            .collect();
        for (k, f) in region.roles.iter().enumerate() {
            if let Some(&h) = f.reads().iter().find(|&&cell| holes.contains(&(cell as usize))) {
                panic!("region {}: role {k} reads the hole {h}", region.name);
            }
        }
    }
    let id = |f: Formula, formulas: &mut Vec<Formula>| match formulas.iter().position(|g| *g == f) {
        Some(i) => i,
        None => {
            formulas.push(f);
            formulas.len() - 1
        }
    };
    for block in &c.blocks {
        let region = &c.regions[block.region as usize];
        for (k, f) in region.roles.iter().enumerate() {
            let (formula, pulls) = match f {
                spec::Formula::Forward => continue,
                spec::Formula::Expr(p) => (expr(p), true),
                spec::Formula::Port(limbs) => (port_formula(limbs), false),
            };
            pairs.push(Pair {
                first_row: block.row as usize,
                log_rows: block.log_rows as usize,
                role: k,
                formula: id(formula, &mut formulas),
                pulls,
            });
        }
    }
    let (roots, elements) = public_counts(c);
    // The hashed claims' hashes (in order), then the stream's roots and elements.
    let hashes = c.hashed.len();
    // A hybrid cut's side region last (`crate::side`).
    let side_reads = c.side.as_ref().map_or(vec![], |s| s.reads.clone());
    let reads = [
        vec![Read::Hash; hashes],
        vec![Read::Root; roots],
        vec![Read::Scalar; elements],
        side_reads,
    ]
    .concat();
    let words = leanvm_statement::transcript::PAYLOAD_WORDS;
    let root_at = |i: u32| (4 + words * hashes + 2 * i as usize) as u16;
    let element_at = |i: u32| (4 + words * hashes + 2 * roots + i as usize) as u16;
    let hash_at = |i: u32| (4 + words * i as usize) as u16;
    // Side scalar `i` is the public scalar `side_at(i)`: the side region's reads, then the computed values.
    let side_at = |i: u32| (4 + words * hashes + 2 * roots + elements + i as usize) as u16;
    let y = Coeff::e(F192::Y);
    let public = c
        .ports
        .iter()
        .enumerate()
        .map(|(j, p)| {
            let terms = match p.source {
                // (S_0 + Y S_1) + γ (S_2 + Y S_3), the statement's words the scalars 0..4.
                spec::Source::Statement => vec![
                    (Coeff::ONE, 0),
                    (y, 1),
                    (Coeff::gamma(1), 2),
                    (Coeff { gamma: 1, ..y }, 3),
                ],
                // A root's scalars are its bytes 0..16 (L_4, L_3) and 16..40 (L_2, L_1, L_0): the second + γ the
                // first.
                spec::Source::Root(i) => vec![(Coeff::ONE, root_at(i) + 1), (Coeff::gamma(1), root_at(i))],
                // (H_0 + Y H_1 + Y² H_2) + γ (H_3 + Y H_4), the claim hash's five words' scalars.
                spec::Source::ClaimHash(i) => vec![
                    (Coeff::ONE, hash_at(i)),
                    (y, hash_at(i) + 1),
                    (Coeff::e(F192::Y * F192::Y), hash_at(i) + 2),
                    (Coeff::gamma(1), hash_at(i) + 3),
                    (Coeff { gamma: 1, ..y }, hash_at(i) + 4),
                ],
                spec::Source::Element(i) => vec![(Coeff::ONE, element_at(i))],
                spec::Source::Zero | spec::Source::Pad => vec![],
                spec::Source::Side(i) => vec![(Coeff::ONE, side_at(i))],
                // As a root: its bytes `16..40` + γ its bytes `0..16`.
                spec::Source::SideRoot(i) => vec![(Coeff::ONE, side_at(i) + 1), (Coeff::gamma(1), side_at(i))],
                spec::Source::SideWide(i, count) => (0..count)
                    .map(|k| (Coeff::gamma(k), side_at(i + k as u32)))
                    .collect(),
            };
            PublicTerm {
                tag: (n + j) as u32,
                value: Lin { terms, constant: None },
            }
        })
        .collect();
    let mut kappa = vec![F64::ZERO; n];
    for &(i, k) in &c.kappa {
        kappa[i as usize] = F64(k.0);
    }
    Circuit {
        log_n: c.log_n as usize,
        log_row: c.log_width as usize,
        formulas,
        pairs,
        sigma: c.sigma.clone(),
        kappa,
        reads,
        public,
        side: c.side.clone(),
    }
}

/// The witness in the prover's field.
pub fn witness(w: &[K]) -> Vec<F64> {
    w.iter().map(|k| F64(k.0)).collect()
}

/// The witness in the prover's field and the public inputs, replayed from `plan` (`circuit::plan`): those of
/// `circuit::compile::pi2` on `inputs`, through [`witness`], with neither the compiler nor the copy.
pub fn replay(plan: &WitnessPlan, inputs: &Inputs) -> (Vec<F64>, spec::PublicInputs) {
    plan.witness_with(inputs, |k| F64(k.0))
}

/// The public input and the public values: the hashed claims' hashes, the roots (40 bytes each), then the elements;
/// with a hybrid cut, then its side region's reads (`side_reads`: `SideSpec::reads`).
pub fn public_values(public: &spec::PublicInputs) -> ([u8; 32], Vec<PublicValue>) {
    public_values_with(public, &[])
}

/// [`public_values`] of a circuit whose side region's reads are `side_reads` (`SideSpec::reads`, read from the
/// public inputs' side scalars).
pub fn public_values_with(public: &spec::PublicInputs, side_reads: &[Read]) -> ([u8; 32], Vec<PublicValue>) {
    let mut side = public.side.iter();
    let mut scalar = || *side.next().expect("a side scalar");
    let side_values: Vec<PublicValue> = side_reads
        .iter()
        .map(|r| match r {
            Read::Scalar => {
                let x = scalar();
                PublicValue::Scalar(F192::new(x.c0, x.c1, x.c2))
            }
            Read::Root => {
                let (head, low) = (scalar(), scalar());
                let head = leanvm_statement::transcript::scalar_bytes(head);
                let low = leanvm_statement::transcript::scalar_bytes(low);
                let mut root = [0u8; 40];
                root[..16].copy_from_slice(&head[8..]);
                root[16..].copy_from_slice(&low);
                PublicValue::Root(root)
            }
            Read::Integer(_) => PublicValue::Integer(scalar().c0),
            other => panic!("a side read {other:?}"),
        })
        .collect();
    let values = (public.claim_hashes.iter())
        .map(|&h| PublicValue::Hash(h))
        .chain(public.roots.iter().map(|&r| PublicValue::Root(r)))
        .chain(
            public
                .elements
                .iter()
                .map(|x| PublicValue::Scalar(F192::new(x.c0, x.c1, x.c2))),
        )
        .chain(side_values)
        .collect();
    (public.statement, values)
}
