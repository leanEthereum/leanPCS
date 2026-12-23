// Part of this repository (from the adversarial review of the leanPCS switch). MIT OR Apache-2.0; see AGENTS.md.
//! An audit of π2's compiled circuit from its description alone (`spec::Circuit`: regions, blocks, σ, κ, ports),
//! without the layout framework, on the real π1 proofs (`crates/leanvm/univariate/tests/vectors/`): it would catch
//! an under-constrained value that the compiler's own checks (`Circuit::check` on the honest witness) cannot see.
//!
//! 1. Determinism: every cell a port reads is, through σ's chains, a function of (a) bit self-loops `b = b²`,
//!    (b) forward-only cycles (free values), by an acyclic graph of expression slots; no other self-reference.
//! 2. An independent evaluator recomputes the whole witness from the bits and the free values: equal to the
//!    compiler's.
//! 3. Every bit in the ports' cone reaches (structurally) a zero port or the statement's; a sample of bits flipped
//!    and the witness re-evaluated is otherwise valid and fails at a zero port.
//! 3b. Targeted cheats: a non-bit at a fused bit's and a copied bit's self-loop; a wrong value pushed by D8t's Θ rows
//!    (a `b`, a `C`), its Χ rows (a χ output, a `D`), a last round's D unit and a fused XOR slot, each kept consistent
//!    downstream: rejected at the slot.
//! 4. On the real, a flipped and a random stream, the circuit's claim hashes are `h40("leanPCS-claim", ·)` of the claims an
//!    independent path encodes (`eval::call_inputs`: the recorded graph evaluated, `Claim::words`, the reference
//!    encoder).
//!
//! 5. S32 (rows of 32, `audit_s32_*`, `docs/night/s32gas.md`): 1–4 on π1-rec4's real proofs,
//!    and from the description alone every S32 role's formula against an independent transcription, each round's θ
//!    sums a cycle of 64 rows (one row a slice), ρπ's wiring (lane `l` of slice `z` to lane `π(l)` of slice
//!    `z + ρ(l)` of the next round's rows), ι's ones exactly at `RC_j`'s bits; a wrong push at every role of the
//!    `theta`, `slice` and `chi` rows, ι's one zeroed and a spare zero made one, each kept consistent downstream:
//!    rejected at the slot; two ρπ wires swapped: the circuit, re-evaluated on the same bits, fails.
//!
//! Ignored (each compiles a `2^24` circuit, S32's `2^23`, and re-evaluates it several times):
//! `cargo test --release -p leanvm_rec --test circuit_audit -- --ignored --nocapture`

#[path = "../../univariate/tests/vectors/mod.rs"]
mod vectors;

use leanvm_rec::circuit::compile::{Compiled, Inputs, LOG_WIDTH, S32_LOG_WIDTH, S64_LOG_WIDTH, pi2};
use leanvm_rec::circuit::spec::{Failure, Formula, Source};
use leanvm_rec::eval::evaluate;
use leanvm_statement::field::K;
use leanvm_statement::shapes::PROGRAM_IV;
use leanvm_statement::transcript::keccak_seed;
use leanvm_univariate::contract::{NAME, Recorded, record_verifier_with};

mod support;

use std::collections::HashMap;

use support::{Audit, FREE, Force, HOLE, xorshift};

fn compiled(recorded: &Recorded, public: [u8; 32], stream: &[u8], log_width: u8) -> Compiled {
    pi2(
        recorded,
        &Inputs {
            program_iv: PROGRAM_IV,
            public,
            stream,
        },
        log_width,
    )
}

fn audit(name: &str, flips: usize, log_width: u8) {
    let v = vectors::committed(name);
    let variant = vectors::variant_of(&v.config);
    let recorded = record_verifier_with(&v.shape, variant, &vectors::setup_roots(&v));
    let stream = v.calldata[vectors::PI1_STREAM_AT..].to_vec();
    let c = compiled(&recorded, v.public, &stream, log_width);
    let circuit = &c.finished.circuit;
    let honest = &c.finished.witness;
    assert_eq!(circuit.check(honest, &c.public), Ok(()));
    let a = Audit::new(circuit);
    let n = circuit.n();

    // 2. The evaluator reproduces the compiler's witness from the bits and the free values alone.
    let again = a.evaluate(honest, &HashMap::new());
    let differing = (0..n).filter(|&i| again[i] != honest[i]).count();
    assert_eq!(
        differing, 0,
        "{name}: the witness is the formulas' on its bits and free values"
    );

    // 1, 3. The ports' cone.
    let masks = a.port_masks();
    let in_cone = |p: usize| masks[p] != [0, 0];
    let mut zero_mask = [0u128; 2];
    let mut statement_mask = [0u128; 2];
    let mut hash_mask = [0u128; 2];
    for (j, port) in circuit.ports.iter().enumerate() {
        let m = match port.source {
            Source::Zero => &mut zero_mask,
            Source::Statement => &mut statement_mask,
            Source::ClaimHash(_) => &mut hash_mask,
            _ => continue,
        };
        m[j / 128] |= 1 << (j % 128);
    }
    let and = |x: [u128; 2], y: [u128; 2]| [x[0] & y[0], x[1] & y[1]];
    let ones = |x: [u128; 2]| x[0].count_ones() + x[1].count_ones();
    let mut bits = Vec::new();
    let mut by_region: std::collections::BTreeMap<String, usize> = Default::default();
    let (mut other_self, mut free_cells, mut ordinary) = (0usize, 0usize, 0usize);
    let mut free_cycles = std::collections::BTreeSet::new();
    let (mut unchecked, mut element_like, mut hash_and_zero_only) = (0usize, Vec::new(), 0usize);
    for p in 0..n {
        if !in_cone(p) {
            continue;
        }
        match (a.origin[p] == FREE && a.kind[p] == 0, a.kind[p]) {
            (true, _) => {
                free_cells += 1;
                // The free value's cycle, named by its least position (σ walks it back to `p`).
                let (mut q, mut least) = (circuit.sigma[p] as usize, p);
                while q != p {
                    least = least.min(q);
                    q = circuit.sigma[q] as usize;
                }
                free_cycles.insert(least);
            }
            (_, 1) => ordinary += 1,
            (_, 2) => {
                bits.push(p);
                *by_region.entry(a.region(p).to_string()).or_default() += 1;
                assert!(honest[p] == K(0) || honest[p] == K(1));
                let zeros = ones(and(masks[p], zero_mask));
                let statement = ones(and(masks[p], statement_mask));
                if zeros == 0 && statement == 0 {
                    unchecked += 1;
                }
                if zeros == 1 && ones(masks[p]) == zeros + ones(and(masks[p], hash_mask)) {
                    element_like.push(p);
                }
                if ones(masks[p]) == zeros + ones(and(masks[p], hash_mask)) {
                    hash_and_zero_only += 1;
                }
            }
            (_, 3) => other_self += 1,
            _ => {}
        }
    }
    println!(
        "{name}: N = 2^{}, {} ports ({} zero, {} claim payloads); cone: {ordinary} ordinary slots, {} bits {by_region:?}, \
         {free_cells} cells of {} free cycles, {other_self} other self-references",
        circuit.log_n,
        circuit.ports.len(),
        ones(zero_mask),
        ones(hash_mask),
        bits.len(),
        free_cycles.len()
    );
    println!(
        "{name}: bits reaching no zero port and not the statement: {unchecked}; bits reaching one zero port and claim \
         payloads only: {} ({} elements' worth); bits reaching zero ports and payloads only: {hash_and_zero_only}",
        element_like.len(),
        element_like.len() / 192
    );
    assert_eq!(other_self, 0, "{name}: a non-bit self-reference in the ports' cone");
    // The free values the ports read are the compiler's (`Stats::free_values`), nine: the limbs of π1's three 24-byte
    // stream scalars never hashed. Another would be a value no formula constrains.
    assert_eq!(
        free_cycles.len(),
        c.finished.stats.free_values,
        "{name}: the free cycles in the ports' cone"
    );
    assert_eq!(c.finished.stats.free_values, 9, "{name}: the free values");
    assert_eq!(
        unchecked, 0,
        "{name}: a bit in the cone that no zero port and no statement reads"
    );

    // 3. Bits flipped, the witness re-evaluated: valid but for the public side, and a zero port catches it.
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    let mut caught_by: std::collections::BTreeMap<String, usize> = Default::default();
    for k in 0..flips {
        let pool = if k % 2 == 0 && !element_like.is_empty() {
            &element_like
        } else {
            &bits
        };
        let p = pool[xorshift(&mut seed) as usize % pool.len()];
        let mut given = honest.clone();
        given[p] = given[p] + K(1);
        let w = a.evaluate(&given, &HashMap::new());
        let public = a.public_of(&w, &c.public);
        let payloads_changed = public.claim_hashes != c.public.claim_hashes;
        match circuit.check(&w, &public) {
            Err(Failure::Public { port, .. }) => {
                assert_eq!(
                    circuit.ports[port as usize].source,
                    Source::Zero,
                    "only a zero port is left to fail"
                );
                *caught_by
                    .entry(format!(
                        "zero port (payloads {})",
                        if payloads_changed { "changed" } else { "unchanged" }
                    ))
                    .or_default() += 1;
            }
            other => panic!(
                "{name}: bit {p} ({}) flipped: {other:?}; payloads changed: {payloads_changed}",
                a.region(p)
            ),
        }
    }
    println!("{name}: {flips} bits flipped and re-evaluated: {caught_by:?}");

    // 3b. Targeted: a non-bit at a fused bit's and a copied bit's self-loop; a wrong value pushed by a Θ row (a b, a C),
    // a Χ row (a χ output, a D), a last round's D unit and a fused XOR slot, each kept consistent downstream.
    for region in ["bit+xor", "bit+copy"] {
        let targets: Vec<usize> = bits.iter().copied().filter(|&p| a.region(p) == region).collect();
        for k in 0..3 {
            let p = targets[xorshift(&mut seed) as usize % targets.len()];
            let mut given = honest.clone();
            given[p] = K(2 + k);
            let w = a.evaluate(&given, &HashMap::new());
            let public = a.public_of(&w, &c.public);
            match circuit.check(&w, &public) {
                Err(Failure::Push { position, .. }) => {
                    assert_eq!(a.origin[position as usize], p as u32, "the bit's own loop rejects it")
                }
                other => panic!("{name}: a non-bit at {p} ({region}): {other:?}"),
            }
        }
    }
    let w16 = a.w;
    let pick = |seed: &mut u64, region: &str, role: usize| -> usize {
        let slots: Vec<usize> = (0..n)
            .filter(|&p| p % w16 == role && in_cone(p) && a.kind[p] == 1 && a.region(p) == region)
            .collect();
        assert!(!slots.is_empty(), "{region} role {role} in the cone");
        slots[xorshift(seed) as usize % slots.len()]
    };
    // D8t's Keccak-f rows' roles (S32's every role: `audit_s32`), and the fused XOR slots.
    let targets: Vec<(&str, usize)> = if log_width == LOG_WIDTH {
        vec![
            ("keccak8/theta", 0usize),
            ("keccak8/theta", 4),
            ("keccak8/theta", 5),
            ("keccak8/theta", 6),
            ("keccak8/chi", 0),
            ("keccak8/chi", 3),
            ("keccak8/chi", 5),
            ("keccak8/d", 2),
            ("bit+xor", 1),
            ("bit+xor", 7),
        ]
    } else {
        vec![("bit+xor", 1), ("bit+xor", 7), ("bit+xor", 9), ("bit+xor", 31)]
    };
    for (region, role) in targets {
        for _ in 0..3 {
            let p = pick(&mut seed, region, role);
            let w = a.evaluate(honest, &HashMap::from([(p, Force::Add(K(1)))]));
            let public = a.public_of(&w, &c.public);
            match circuit.check(&w, &public) {
                Err(Failure::Push { position, .. }) => {
                    assert_eq!(position as usize, p, "the slot's own formula rejects it")
                }
                other => panic!("{name}: a wrong push at {p} ({region} role {role}): {other:?}"),
            }
        }
    }
    let pushes = if log_width == LOG_WIDTH {
        "the Θ rows' b and C, the Χ rows' χ and D, the last rounds' D units and fused XOR slots"
    } else {
        "fused XOR slots (S32's Keccak-f rows: `audit_s32`)"
    };
    println!("{name}: non-bits at bit slots and wrong pushes at {pushes}: all rejected at the slot");

    // 4. The payloads against an independent encoding, on streams that are no proof too.
    let iv = recorded.iv(&PROGRAM_IV);
    let mut flipped = stream.clone();
    flipped[stream.len() / 3] ^= 0x40;
    let random = leanvm_univariate::contract::sample_stream(stream.len(), 0xfeed_beef);
    let hashed: Vec<usize> = circuit.hashed.iter().map(|&i| i as usize).collect();
    for (label, st) in [("real", stream.clone()), ("flipped", flipped), ("random", random)] {
        let m = if label == "real" {
            None
        } else {
            Some(compiled(&recorded, v.public, &st, log_width))
        };
        let public = m.as_ref().map_or(&c.public, |m| &m.public);
        let values = evaluate(&recorded.graph, keccak_seed(&NAME, &iv, &v.public), &v.public, &st);
        let claims = leanvm_rec::eval::call_inputs(&recorded, &values, &st);
        let lens: Vec<usize> = claims.iter().map(Vec::len).collect();
        let expected: Vec<[u8; 40]> = hashed
            .iter()
            .map(|&i| leanvm_rec::statement::claim_hash(&claims[i]))
            .collect();
        assert_eq!(
            public.claim_hashes, expected,
            "{name}, {label} stream: the claims' hashes"
        );
        if let Some(m) = &m {
            assert_eq!(m.finished.circuit.sigma, circuit.sigma);
            assert_eq!(m.finished.circuit.kappa, circuit.kappa);
            assert_eq!(
                a.evaluate(&m.finished.witness, &HashMap::new()),
                m.finished.witness,
                "{label}: re-evaluated"
            );
        }
        println!(
            "{name}, {label} stream: claims of {lens:?} bytes; each hash is h40(\"leanPCS-claim\", ·) of its independent encoding"
        );
    }
}

#[test]
#[ignore]
fn audit_rec4_128() {
    vectors::deep(|| audit("keccak128_rec4", 24, LOG_WIDTH));
}

#[test]
#[ignore]
fn audit_rec4_8() {
    vectors::deep(|| audit("keccak8_rec4", 8, LOG_WIDTH));
}

#[test]
#[ignore]
fn audit_rec4_400() {
    vectors::deep(|| audit("keccak_rec4", 8, LOG_WIDTH));
}

#[test]
#[ignore]
fn audit_rec3_128() {
    vectors::deep(|| audit("keccak128_rec3", 8, LOG_WIDTH));
}

/// π2v8's constants on a real circuit (from the adversarial review of π2v8, `docs/night/rgas2.md`), from its
/// description alone: no setup constant `κ`; the `one` region is one block without a padding row, its every role the
/// constant 1, and no other formula has a constant; every live Χ row's cell 7 (ι's bit, read by role 0) holds the push
/// of a `one` slot or of the row's own role 6 (formula 0), the ones 86 a permutation; a one feeding ι made zero and a
/// spare zero feeding ι made one, kept consistent downstream, are rejected at the slot.
fn audit_v8(name: &str) {
    let v = vectors::committed(name);
    let variant = vectors::variant_of(&v.config);
    let recorded = record_verifier_with(&v.shape, variant, &vectors::setup_roots(&v));
    let stream = v.calldata[vectors::PI1_STREAM_AT..].to_vec();
    let c = compiled(&recorded, v.public, &stream, LOG_WIDTH);
    let circuit = &c.finished.circuit;
    let honest = &c.finished.witness;
    assert_eq!(circuit.check(honest, &c.public), Ok(()));
    let a = Audit::new(circuit);
    let (n, w) = (circuit.n(), a.w);
    assert_eq!(w, 8, "D8t");
    assert!(circuit.kappa.is_empty(), "{name}: a setup constant");
    let region = |name: &str| {
        circuit
            .regions
            .iter()
            .position(|r| r.name == name)
            .unwrap_or_else(|| panic!("region {name}")) as u16
    };
    let (one, chi) = (region("one"), region("keccak8/chi"));
    for (r, reg) in circuit.regions.iter().enumerate() {
        for f in &reg.roles {
            match f {
                Formula::Expr(poly) if r as u16 == one => {
                    assert!(poly.linear.is_empty() && poly.quadratic.is_empty() && poly.constant == K(1))
                }
                Formula::Expr(poly) => assert_eq!(poly.constant, K(0), "{name}: a constant in {}", reg.name),
                _ => assert_ne!(r as u16, one, "every role of the `one` region is the constant"),
            }
        }
    }
    let one_blocks: Vec<_> = circuit.blocks.iter().filter(|b| b.region == one).collect();
    assert_eq!(one_blocks.len(), 1, "{name}: the `one` region is one block");
    assert_eq!(
        1usize << one_blocks[0].log_rows,
        c.finished.stats.rows["one"],
        "{name}: no padding row of ones"
    );
    let mut ones = 0usize;
    for q in (0..n).filter(|&q| a.row_regions[q / w] == one) {
        assert_eq!(a.kind[q], 1);
        assert_eq!(honest[circuit.sigma[q] as usize], K(1), "{name}: a one's push");
        ones += 1;
    }
    let (mut by_one, mut by_spare, mut padding) = (Vec::new(), Vec::new(), 0usize);
    for row in (0..n / w).filter(|&row| a.row_regions[row] == chi) {
        let base = row * w;
        if (0..w).all(|k| circuit.sigma[base + k] as usize == base + k) {
            // A padding row: self-loops, zeros.
            assert!((0..w).all(|k| honest[base + k] == K(0)));
            padding += 1;
            continue;
        }
        let cell = base + 7;
        assert!(matches!(a.formula(cell), Formula::Forward));
        let origin = a.origin[cell];
        assert!(origin != FREE && origin != HOLE, "{name}: Χ row {row}'s cell 7 is free");
        if origin as usize == base + 6 {
            assert_eq!(honest[cell], K(0));
            by_spare.push(origin as usize);
        } else {
            assert_eq!(
                a.row_regions[origin as usize / w],
                one,
                "{name}: Χ row {row}'s cell 7 pulls neither a one nor its spare"
            );
            assert_eq!(honest[cell], K(1));
            by_one.push(origin as usize);
        }
    }
    assert_eq!(by_one.len(), 86 * c.permutations, "{name}: ι's ones, 86 a permutation");
    assert_eq!(
        by_one.len() + by_spare.len(),
        c.finished.stats.rows["keccak8/chi"],
        "{name}: every Χ row made"
    );
    println!(
        "{name}: no κ; {ones} ones in one block; {} Χ rows' cell 7: {} pull a one ({} permutations), {} their own spare zero; {padding} padding rows",
        by_one.len() + by_spare.len(),
        by_one.len(),
        c.permutations,
        by_spare.len()
    );
    let mut seed = 0x51ed_270b_9e37_79b9u64;
    for (label, pool, delta) in [
        ("a one feeding ι", &by_one, K(1)),
        ("a spare zero feeding ι", &by_spare, K(1)),
        ("a one feeding ι, a non-bit", &by_one, K(6)),
    ] {
        let p = pool[xorshift(&mut seed) as usize % pool.len()];
        assert_eq!(a.kind[p], 1);
        let wrong = a.evaluate(honest, &HashMap::from([(p, Force::Add(delta))]));
        let public = a.public_of(&wrong, &c.public);
        match circuit.check(&wrong, &public) {
            Err(Failure::Push { position, .. }) => {
                assert_eq!(position as usize, p, "the slot's own formula rejects it")
            }
            other => panic!("{name}: {label} at {p}: {other:?}"),
        }
        assert!(circuit.check(&wrong, &c.public).is_err());
    }
    println!("{name}: a one and a spare zero feeding ι changed, consistent downstream: rejected at the slot");
}

#[test]
#[ignore]
fn audit_v8_constants() {
    audit_v8("keccak128_rec4");
    audit_v8("keccak_rec4");
}

/// A polynomial as a map from monomials to coefficients (`(a, NONE)` linear, `(a, b)` with `a ≤ b`), in
/// characteristic 2 (terms cancel in pairs).
type Monomials = std::collections::BTreeMap<(u8, u8), u64>;
const LIN: u8 = u8::MAX;

fn monomials_of(poly: &leanvm_rec::circuit::spec::Poly) -> Monomials {
    let mut m = Monomials::new();
    let mut add = |k: (u8, u8), c: u64| {
        let e = m.entry(k).or_insert(0);
        *e ^= c;
    };
    for &(a, k) in &poly.linear {
        add((a, LIN), k.0);
    }
    for &(a, b, k) in &poly.quadratic {
        add((a.min(b), a.max(b)), k.0);
    }
    assert_eq!(poly.constant, K(0), "S32's formulas have no constant");
    m.retain(|_, c| *c != 0);
    m
}

/// S32's formulas, transcribed again from `docs/night/s32gas.md` §1 (lane `x + 5y` at cell `x + 5y`; `25 + x` the
/// column sums; 30 ι's bit): `χ[x, y] = c(x, y) + c(x + 2, y) + c(x + 1, y) c(x + 2, y)` (`+ c_30` at `(0, 0)`).
fn s32_expected(region: &str, role: usize) -> Monomials {
    let mut m = Monomials::new();
    let mut add = |k: (u8, u8)| {
        let e = m
            .entry((k.0.min(k.1), if k.1 == LIN { LIN } else { k.0.max(k.1) }))
            .or_insert(0);
        *e ^= 1;
    };
    let c = |x: usize, y: usize| ((x % 5) + 5 * y) as u8;
    let chi = |add: &mut dyn FnMut((u8, u8)), x: usize, y: usize, iota: bool| {
        add((c(x, y), LIN));
        add((c(x + 2, y), LIN));
        add((c(x + 1, y), c(x + 2, y)));
        if iota && x % 5 == 0 && y == 0 {
            add((30, LIN));
        }
    };
    match (region, role) {
        ("keccak32/theta" | "keccak32/slice", 0..25) => {
            let (x, y) = (role % 5, role / 5);
            let linear = region == "keccak32/theta";
            if linear {
                add((c(x, y), LIN));
            } else {
                chi(&mut add, x, y, true);
            }
            for yy in 0..5 {
                if linear {
                    add((c(x + 4, yy), LIN));
                } else {
                    chi(&mut add, x + 4, yy, true);
                }
            }
            add((25 + ((x + 1) % 5) as u8, LIN));
        }
        ("keccak32/theta" | "keccak32/slice", 25..30) => {
            let x = role - 25;
            for yy in 0..5 {
                if region == "keccak32/theta" {
                    add((c(x, yy), LIN));
                } else {
                    chi(&mut add, x, yy, true);
                }
            }
        }
        ("keccak32/chi", 0..25) => {
            let (k, x) = (role / 5, role % 5);
            let cc = |x: usize| (5 * k + x % 5) as u8;
            add((cc(x), LIN));
            add((cc(x + 2), LIN));
            add((cc(x + 1), cc(x + 2)));
            if x == 0 {
                add(((25 + k) as u8, LIN));
            }
        }
        _ => {}
    }
    m.retain(|_, c| *c != 0);
    m
}

/// The S32-specific audit (`5.` above) of π1's proof `name` in rows of 32.
fn audit_s32(name: &str) {
    use primitives::hash::{PI, RC, RHO};
    let v = vectors::committed(name);
    let variant = vectors::variant_of(&v.config);
    let recorded = record_verifier_with(&v.shape, variant, &vectors::setup_roots(&v));
    let stream = v.calldata[vectors::PI1_STREAM_AT..].to_vec();
    let c = compiled(&recorded, v.public, &stream, S32_LOG_WIDTH);
    let circuit = &c.finished.circuit;
    let honest = &c.finished.witness;
    assert_eq!(circuit.check(honest, &c.public), Ok(()));
    let a = Audit::new(circuit);
    let (n, w) = (circuit.n(), a.w);
    assert_eq!(w, 32, "S32");
    assert!(circuit.kappa.is_empty(), "{name}: a setup constant");
    let region = |r: &str| {
        circuit
            .regions
            .iter()
            .position(|x| x.name == r)
            .unwrap_or_else(|| panic!("region {r}")) as u16
    };
    let (theta, slice, chi, one) = (
        region("keccak32/theta"),
        region("keccak32/slice"),
        region("keccak32/chi"),
        region("one"),
    );

    // The formulas, role by role, against the transcription; roles 30, 31 (and a `chi` row's 25 … 31) push zero.
    for r in [theta, slice, chi] {
        let reg = &circuit.regions[r as usize];
        for (role, f) in reg.roles.iter().enumerate() {
            let Formula::Expr(poly) = f else {
                panic!("{}: role {role} is not an expression", reg.name)
            };
            let spare = role >= if r == chi { 25 } else { 30 };
            if spare {
                assert!(
                    poly.linear.is_empty() && poly.quadratic.is_empty() && poly.constant == K(0),
                    "{} role {role} spare",
                    reg.name
                );
            } else {
                assert_eq!(
                    monomials_of(poly),
                    s32_expected(&reg.name, role),
                    "{} role {role}'s formula",
                    reg.name
                );
            }
        }
    }

    // The rows: padding rows (self-loops) aside.
    let rows_of = |r: u16| -> Vec<usize> {
        (0..n / w)
            .filter(|&row| {
                a.row_regions[row] == r && !(0..w).all(|k| circuit.sigma[row * w + k] as usize == row * w + k)
            })
            .collect()
    };
    let (theta_rows, slice_rows, chi_rows) = (rows_of(theta), rows_of(slice), rows_of(chi));
    let perms = theta_rows.len() / 64;
    assert_eq!(theta_rows.len(), 64 * perms);
    assert_eq!(
        slice_rows.len(),
        23 * 64 * perms,
        "{name}: 23 slice rows a slice and permutation"
    );
    assert_eq!(perms, c.permutations, "{name}: one θ cycle a permutation");
    // The θ sums: role `25 + x` of a row pushes to cell `25 + x` of the same next row, a cycle of 64 rows a round.
    let mut next = vec![usize::MAX; n / w];
    for &row in theta_rows.iter().chain(&slice_rows) {
        let to = circuit.sigma[row * w + 25] as usize;
        assert_eq!(to % w, 25, "{name}: row {row}'s C[0] to a cell 25");
        for x in 0..5 {
            assert_eq!(
                circuit.sigma[row * w + 25 + x] as usize,
                (to / w) * w + 25 + x,
                "{name}: row {row}'s C[{x}]"
            );
        }
        assert_eq!(
            a.row_regions[to / w],
            a.row_regions[row],
            "{name}: the sums stay in their region"
        );
        next[row] = to / w;
    }
    // Each row's cycle and its index in it.
    let mut cycle = vec![usize::MAX; n / w];
    let mut index = vec![0usize; n / w];
    let mut cycles: Vec<Vec<usize>> = Vec::new();
    for &row in theta_rows.iter().chain(&slice_rows) {
        if cycle[row] != usize::MAX {
            continue;
        }
        let mut members = vec![row];
        let mut r = next[row];
        while r != row {
            members.push(r);
            r = next[r];
            assert!(members.len() <= 64, "{name}: a θ chain longer than 64");
        }
        assert_eq!(members.len(), 64, "{name}: a θ cycle of 64 rows");
        for (i, &m) in members.iter().enumerate() {
            cycle[m] = cycles.len();
            index[m] = i;
        }
        cycles.push(members);
    }
    // ρπ: lane `l` of a θ or slice row goes to cell `π(l)` of a next round's row (a slice row, or a `chi` row's plane-row
    // slot), and, within the next round's cycle, to the row `ρ(l)` past lane 0's.
    let mut succ = vec![usize::MAX; cycles.len()];
    let mut offset = vec![usize::MAX; cycles.len()];
    for &row in theta_rows.iter().chain(&slice_rows) {
        let target = |l: usize| circuit.sigma[row * w + l] as usize;
        let t0 = target(0);
        if a.row_regions[t0 / w] == chi {
            // The last round: lane `l` to a `chi` row's slot `5k + x'` (plane 0's lanes, made in every permutation; the
            // others' only when read).
            for l in (0..25).filter(|&l| PI[l] < 5) {
                let t = target(l);
                assert_eq!(a.row_regions[t / w], chi, "{name}: the last round's lane {l}");
                assert_eq!((t % w) % 5, PI[l], "{name}: the last round's ρπ, lane {l}");
            }
            continue;
        }
        assert_eq!(a.row_regions[t0 / w], slice, "{name}: lane 0 to a slice row");
        assert_eq!(t0 % w, 0);
        let (from, to) = (cycle[row], cycle[t0 / w]);
        assert!(
            succ[from] == usize::MAX || succ[from] == to,
            "{name}: one cycle's next round is one cycle"
        );
        succ[from] = to;
        let off = (index[t0 / w] + 64 - index[row]) % 64;
        assert!(
            offset[from] == usize::MAX || offset[from] == off,
            "{name}: lane 0 keeps the slice"
        );
        offset[from] = off;
        for l in 1..25 {
            let t = target(l);
            assert_eq!(a.row_regions[t / w], slice, "{name}: row {row}'s lane {l}");
            assert_eq!(t % w, PI[l], "{name}: lane {l} to cell π(l)");
            assert_eq!(cycle[t / w], to, "{name}: lane {l} to the next round");
            assert_eq!(
                index[t / w],
                (index[t0 / w] + RHO[l] as usize) % 64,
                "{name}: lane {l} rotated by ρ(l)"
            );
        }
    }
    // ι: a slice row of round `j`'s cell 30 pulls a one exactly at `RC_j`'s bits. Round 0's single one fixes slice 0.
    let mut rounds = 0;
    let mut iota_ones = 0usize;
    for (ci, members) in cycles.iter().enumerate() {
        if a.row_regions[members[0]] != theta {
            continue;
        }
        // The permutation's rounds' cycles, from θ's.
        let mut chain = Vec::new();
        let mut cur = succ[ci];
        while cur != usize::MAX {
            chain.push(cur);
            cur = succ[cur];
        }
        assert_eq!(chain.len(), 23, "{name}: 23 slice cycles after θ's");
        let pulls_one = |row: usize| -> bool {
            let cell = row * w + 30;
            let o = a.origin[cell];
            assert!(o != FREE && o != HOLE, "{name}: ι's cell is free");
            if o as usize == cell {
                assert_eq!(honest[cell], K(0));
                false
            } else {
                assert_eq!(
                    a.row_regions[o as usize / w],
                    one,
                    "{name}: ι's cell pulls neither a one nor its own zero"
                );
                assert_eq!(honest[cell], K(1));
                true
            }
        };
        // Slice z of each round, from round 0's ι (`RC_0 = 1`) and ρπ's lane 0.
        let first = &cycles[chain[0]];
        let z0: Vec<usize> = first.iter().copied().filter(|&r| pulls_one(r)).collect();
        assert_eq!(z0.len(), 1, "{name}: round 0's ι, one one");
        let mut zero_at = index[z0[0]];
        for (j, &cj) in chain.iter().enumerate() {
            for &row in &cycles[cj] {
                let z = (index[row] + 64 - zero_at) % 64;
                assert_eq!(
                    pulls_one(row),
                    RC[j] >> z & 1 == 1,
                    "{name}: round {j}'s ι at slice {z}"
                );
                iota_ones += pulls_one(row) as usize;
            }
            if j + 1 < chain.len() {
                zero_at = (zero_at + offset[cj]) % 64;
            }
            rounds += 1;
        }
    }
    assert_eq!(rounds, 23 * perms);
    let rc_ones: usize = RC[..23].iter().map(|r| r.count_ones() as usize).sum();
    assert_eq!(iota_ones, rc_ones * perms);
    // The last round's ι, in the `chi` rows: a plane-row slot's cell `25 + k` pulls a one or its own zero; the ones
    // `RC_23`'s, once a permutation.
    let mut last_ones = 0;
    for &row in &chi_rows {
        for k in 0..5 {
            let cell = row * w + 25 + k;
            let o = a.origin[cell];
            if o == FREE || o == HOLE || o as usize == cell {
                continue;
            }
            assert_eq!(a.row_regions[o as usize / w], one, "{name}: a chi row's ι cell");
            last_ones += 1;
        }
    }
    assert_eq!(
        last_ones,
        RC[23].count_ones() as usize * perms,
        "{name}: the last round's ι"
    );
    println!(
        "{name}: S32: {perms} permutations, {} θ, {} slice, {} chi rows; θ sums in cycles of 64, ρπ by π and ρ, ι at RC's \
         bits ({iota_ones} + {last_ones} ones): from the description alone",
        theta_rows.len(),
        slice_rows.len(),
        chi_rows.len()
    );

    // A wrong push at every role of the `theta`, `slice` and `chi` rows, kept consistent downstream: rejected at the slot.
    let masks = a.port_masks();
    let in_cone = |p: usize| masks[p] != [0, 0];
    let mut seed = 0x2545_f491_4f6c_dd1du64;
    let mut tried = 0;
    for (r, roles) in [(theta, 0..30), (slice, 0..30), (chi, 0..25)] {
        let rows = match r {
            x if x == theta => &theta_rows,
            x if x == slice => &slice_rows,
            _ => &chi_rows,
        };
        for role in roles {
            let slots: Vec<usize> = rows
                .iter()
                .map(|&row| row * w + role)
                .filter(|&p| in_cone(p) && a.kind[p] == 1)
                .collect();
            assert!(
                !slots.is_empty(),
                "{} role {role} in the cone",
                circuit.regions[r as usize].name
            );
            for _ in 0..2 {
                let p = slots[xorshift(&mut seed) as usize % slots.len()];
                let wrong = a.evaluate(honest, &HashMap::from([(p, Force::Add(K(1)))]));
                let public = a.public_of(&wrong, &c.public);
                match circuit.check(&wrong, &public) {
                    Err(Failure::Push { position, .. }) => {
                        assert_eq!(position as usize, p, "the slot's own formula rejects it")
                    }
                    other => panic!(
                        "{name}: a wrong push at {p} ({} role {role}): {other:?}",
                        circuit.regions[r as usize].name
                    ),
                }
                tried += 1;
            }
        }
    }
    // ι: a one feeding a slice row's ι made zero, a spare zero feeding it made one, a one made a non-bit.
    let ones_feeding: Vec<usize> = slice_rows
        .iter()
        .map(|&row| a.origin[row * w + 30] as usize)
        .filter(|&o| a.row_regions[o / w] == one)
        .collect();
    let spares_feeding: Vec<usize> = slice_rows
        .iter()
        .map(|&row| row * w + 30)
        .filter(|&cell| a.origin[cell] as usize == cell)
        .collect();
    for (label, pool, delta) in [
        ("a one feeding ι", &ones_feeding, K(1)),
        ("a spare zero feeding ι", &spares_feeding, K(1)),
        ("a one feeding ι, a non-bit", &ones_feeding, K(6)),
    ] {
        for _ in 0..3 {
            let p = pool[xorshift(&mut seed) as usize % pool.len()];
            assert_eq!(a.kind[p], 1);
            let wrong = a.evaluate(honest, &HashMap::from([(p, Force::Add(delta))]));
            let public = a.public_of(&wrong, &c.public);
            match circuit.check(&wrong, &public) {
                Err(Failure::Push { position, .. }) => {
                    assert_eq!(position as usize, p, "the slot's own formula rejects it")
                }
                other => panic!("{name}: {label} at {p}: {other:?}"),
            }
            tried += 1;
        }
    }
    println!(
        "{name}: {tried} wrong pushes (every role of the θ, slice and chi rows; ι's ones and spare zeros): rejected at the slot"
    );

    // ρπ's wiring is load-bearing: two lanes of a slice row sent to each other's targets (σ swapped), the witness
    // re-evaluated on the same bits: the circuit fails (the digests change, a port or a zero port fails).
    let mut swaps = 0;
    while swaps < 6 {
        let row = slice_rows[xorshift(&mut seed) as usize % slice_rows.len()];
        let (l1, l2) = (xorshift(&mut seed) as usize % 25, xorshift(&mut seed) as usize % 25);
        let (p1, p2) = (row * w + l1, row * w + l2);
        // The two pushes (the words their targets pull) must differ, or the swap changes nothing.
        let push = |p: usize| honest[circuit.sigma[p] as usize];
        if l1 == l2 || push(p1) == push(p2) || !in_cone(p1) || !in_cone(p2) {
            continue;
        }
        let mut bad = circuit.clone();
        bad.sigma.swap(p1, p2);
        let b = Audit::new(&bad);
        let rewired = b.evaluate(honest, &HashMap::new());
        let public = b.public_of(&rewired, &c.public);
        assert!(
            bad.check(&rewired, &c.public).is_err(),
            "{name}: lanes {l1}, {l2} of row {row} swapped: accepted"
        );
        assert!(
            public != c.public || bad.check(&rewired, &public).is_err(),
            "{name}: the swap changes what the ports read"
        );
        swaps += 1;
    }
    println!("{name}: {swaps} ρπ wire swaps (values differing), re-evaluated: rejected");
}

#[test]
#[ignore]
fn audit_s32_128() {
    vectors::deep(|| {
        audit("keccak128_rec4", 24, S32_LOG_WIDTH);
        audit_s32("keccak128_rec4");
    });
}

#[test]
#[ignore]
fn audit_s32_8() {
    vectors::deep(|| {
        audit("keccak8_rec4", 8, S32_LOG_WIDTH);
        audit_s32("keccak8_rec4");
    });
}

#[test]
#[ignore]
fn audit_s32_400() {
    vectors::deep(|| {
        audit("keccak_rec4", 8, S32_LOG_WIDTH);
        audit_s32("keccak_rec4");
    });
}

/// S64's formulas, transcribed again from `docs/night/s64.md` §1 (slice `s`'s lane `x + 5y` at cell `25s + x + 5y`;
/// `50 + x` the previous row's column sums; `55 + s` slice `s`'s ι bit): `χ_s[x, y] = c_s(x, y) + c_s(x + 2, y) +
/// c_s(x + 1, y) c_s(x + 2, y)` (`+ c_(55+s)` at `(0, 0)`); slice 0's θ adds `C[x+1]` from cell `51 + x`, slice 1's the
/// column `x + 1` of slice 0; roles `50 + x` push slice 1's column `x`; a `chi` row's ten plane-rows `5k + x`, their ι
/// at `50 + k`.
fn s64_expected(region: &str, role: usize) -> Monomials {
    let mut m = Monomials::new();
    let mut add = |k: (u8, u8)| {
        let e = m
            .entry((k.0.min(k.1), if k.1 == LIN { LIN } else { k.0.max(k.1) }))
            .or_insert(0);
        *e ^= 1;
    };
    let c = |s: usize, x: usize, y: usize| (25 * s + (x % 5) + 5 * y) as u8;
    let linear = region == "keccak64/theta";
    // χ_s[x, y] (the cell alone in the linear θ row).
    let chi = |add: &mut dyn FnMut((u8, u8)), s: usize, x: usize, y: usize| {
        add((c(s, x, y), LIN));
        if !linear {
            add((c(s, x + 2, y), LIN));
            add((c(s, x + 1, y), c(s, x + 2, y)));
            if x % 5 == 0 && y == 0 {
                add(((55 + s) as u8, LIN));
            }
        }
    };
    match (region, role) {
        ("keccak64/theta" | "keccak64/slice", 0..50) => {
            let (s, x, y) = (role / 25, role % 5, (role % 25) / 5);
            chi(&mut add, s, x, y);
            for yy in 0..5 {
                chi(&mut add, s, x + 4, yy);
            }
            if s == 0 {
                add((50 + ((x + 1) % 5) as u8, LIN));
            } else {
                for yy in 0..5 {
                    chi(&mut add, 0, x + 1, yy);
                }
            }
        }
        ("keccak64/theta" | "keccak64/slice", 50..55) => {
            for yy in 0..5 {
                chi(&mut add, 1, role - 50, yy);
            }
        }
        ("keccak64/chi", 0..50) => {
            let (k, x) = (role / 5, role % 5);
            let cc = |x: usize| (5 * k + x % 5) as u8;
            add((cc(x), LIN));
            add((cc(x + 2), LIN));
            add((cc(x + 1), cc(x + 2)));
            if x == 0 {
                add(((50 + k) as u8, LIN));
            }
        }
        _ => {}
    }
    m.retain(|_, c| *c != 0);
    m
}

/// The S64-specific audit of π1's proof `name` in rows of 64 (`docs/night/s64.md`): `audit_s32`'s checks with two
/// slices a row (slice `s` of row `r` of a round's cycle is slice `2r + s`).
fn audit_s64(name: &str) {
    use primitives::hash::{PI, RC, RHO};
    let v = vectors::committed(name);
    let variant = vectors::variant_of(&v.config);
    let recorded = record_verifier_with(&v.shape, variant, &vectors::setup_roots(&v));
    let stream = v.calldata[vectors::PI1_STREAM_AT..].to_vec();
    let c = compiled(&recorded, v.public, &stream, S64_LOG_WIDTH);
    let circuit = &c.finished.circuit;
    let honest = &c.finished.witness;
    assert_eq!(circuit.check(honest, &c.public), Ok(()));
    let a = Audit::new(circuit);
    let (n, w) = (circuit.n(), a.w);
    assert_eq!(w, 64, "S64");
    assert!(circuit.kappa.is_empty(), "{name}: a setup constant");
    let region = |r: &str| {
        circuit
            .regions
            .iter()
            .position(|x| x.name == r)
            .unwrap_or_else(|| panic!("region {r}")) as u16
    };
    let (theta, slice, chi, one) = (
        region("keccak64/theta"),
        region("keccak64/slice"),
        region("keccak64/chi"),
        region("one"),
    );

    // The formulas, role by role, against the transcription; roles 55 … 63 (a `chi` row's 50 … 63) push zero.
    for r in [theta, slice, chi] {
        let reg = &circuit.regions[r as usize];
        for (role, f) in reg.roles.iter().enumerate() {
            let Formula::Expr(poly) = f else {
                panic!("{}: role {role} is not an expression", reg.name)
            };
            if role >= if r == chi { 50 } else { 55 } {
                assert!(
                    poly.linear.is_empty() && poly.quadratic.is_empty() && poly.constant == K(0),
                    "{} role {role} spare",
                    reg.name
                );
            } else {
                assert_eq!(
                    monomials_of(poly),
                    s64_expected(&reg.name, role),
                    "{} role {role}'s formula",
                    reg.name
                );
            }
        }
    }

    // The rows: padding rows (self-loops) aside.
    let rows_of = |r: u16| -> Vec<usize> {
        (0..n / w)
            .filter(|&row| {
                a.row_regions[row] == r && !(0..w).all(|k| circuit.sigma[row * w + k] as usize == row * w + k)
            })
            .collect()
    };
    let (theta_rows, slice_rows, chi_rows) = (rows_of(theta), rows_of(slice), rows_of(chi));
    let perms = theta_rows.len() / 32;
    assert_eq!(theta_rows.len(), 32 * perms);
    assert_eq!(
        slice_rows.len(),
        23 * 32 * perms,
        "{name}: 23 · 32 slice rows a permutation"
    );
    assert_eq!(perms, c.permutations, "{name}: one θ cycle a permutation");
    // The θ sums: role `50 + x` of a row pushes to cell `50 + x` of the same next row, a cycle of 32 rows a round.
    let mut next = vec![usize::MAX; n / w];
    for &row in theta_rows.iter().chain(&slice_rows) {
        let to = circuit.sigma[row * w + 50] as usize;
        assert_eq!(to % w, 50, "{name}: row {row}'s C[0] to a cell 50");
        for x in 0..5 {
            assert_eq!(
                circuit.sigma[row * w + 50 + x] as usize,
                (to / w) * w + 50 + x,
                "{name}: row {row}'s C[{x}]"
            );
        }
        assert_eq!(
            a.row_regions[to / w],
            a.row_regions[row],
            "{name}: the sums stay in their region"
        );
        next[row] = to / w;
    }
    let mut cycle = vec![usize::MAX; n / w];
    let mut index = vec![0usize; n / w];
    let mut cycles: Vec<Vec<usize>> = Vec::new();
    for &row in theta_rows.iter().chain(&slice_rows) {
        if cycle[row] != usize::MAX {
            continue;
        }
        let mut members = vec![row];
        let mut r = next[row];
        while r != row {
            members.push(r);
            r = next[r];
            assert!(members.len() <= 32, "{name}: a θ chain longer than 32");
        }
        assert_eq!(members.len(), 32, "{name}: a θ cycle of 32 rows");
        for (i, &m) in members.iter().enumerate() {
            cycle[m] = cycles.len();
            index[m] = i;
        }
        cycles.push(members);
    }
    // A slice's place in its cycle: slice `s` of the cycle's `i`-th row is slice `2i + s`.
    let zrel = |row: usize, s: usize| 2 * index[row] + s;
    // ρπ: lane `l` of slice `s` goes to lane `π(l)` of a slice of the next round's cycle, `ρ(l)` past lane 0's.
    let mut succ = vec![usize::MAX; cycles.len()];
    let mut offset = vec![usize::MAX; cycles.len()];
    for &row in theta_rows.iter().chain(&slice_rows) {
        let target = |l: usize| circuit.sigma[row * w + l] as usize;
        if a.row_regions[target(0) / w] == chi {
            for s in 0..2 {
                for l in (0..25).filter(|&l| PI[l] < 5) {
                    let t = target(25 * s + l);
                    assert_eq!(a.row_regions[t / w], chi, "{name}: the last round's lane {l}");
                    assert_eq!((t % w) % 5, PI[l], "{name}: the last round's ρπ, lane {l}");
                }
            }
            continue;
        }
        for s in 0..2 {
            let t0 = target(25 * s);
            assert_eq!(a.row_regions[t0 / w], slice, "{name}: lane 0 to a slice row");
            assert!(t0 % w == 0 || t0 % w == 25, "{name}: lane 0 to lane 0");
            let (from, to) = (cycle[row], cycle[t0 / w]);
            assert!(
                succ[from] == usize::MAX || succ[from] == to,
                "{name}: one cycle's next round is one cycle"
            );
            succ[from] = to;
            let z0 = zrel(t0 / w, (t0 % w) / 25);
            let off = (z0 + 64 - zrel(row, s)) % 64;
            assert!(
                offset[from] == usize::MAX || offset[from] == off,
                "{name}: lane 0 keeps the slice"
            );
            offset[from] = off;
            for l in 1..25 {
                let t = target(25 * s + l);
                assert_eq!(a.row_regions[t / w], slice, "{name}: row {row}'s lane {l}");
                assert!(t % w < 50, "{name}: lane {l} to a lane cell");
                assert_eq!((t % w) % 25, PI[l], "{name}: lane {l} to cell π(l)");
                assert_eq!(cycle[t / w], to, "{name}: lane {l} to the next round");
                assert_eq!(
                    zrel(t / w, (t % w) / 25),
                    (z0 + RHO[l] as usize) % 64,
                    "{name}: lane {l} rotated by ρ(l)"
                );
            }
        }
    }
    // ι: slice `s` of a slice row of round `j` pulls a one at cell `55 + s` exactly at `RC_j`'s bits.
    let pulls_one = |row: usize, s: usize| -> bool {
        let cell = row * w + 55 + s;
        let o = a.origin[cell];
        assert!(o != FREE && o != HOLE, "{name}: ι's cell is free");
        if o as usize == cell {
            assert_eq!(honest[cell], K(0));
            false
        } else {
            assert_eq!(
                a.row_regions[o as usize / w],
                one,
                "{name}: ι's cell pulls neither a one nor its own zero"
            );
            assert_eq!(honest[cell], K(1));
            true
        }
    };
    let (mut rounds, mut iota_ones) = (0, 0usize);
    for (ci, members) in cycles.iter().enumerate() {
        if a.row_regions[members[0]] != theta {
            continue;
        }
        let mut chain = Vec::new();
        let mut cur = succ[ci];
        while cur != usize::MAX {
            chain.push(cur);
            cur = succ[cur];
        }
        assert_eq!(chain.len(), 23, "{name}: 23 slice cycles after θ's");
        let first: Vec<(usize, usize)> = cycles[chain[0]]
            .iter()
            .flat_map(|&r| [(r, 0), (r, 1)])
            .filter(|&(r, s)| pulls_one(r, s))
            .collect();
        assert_eq!(first.len(), 1, "{name}: round 0's ι, one one");
        let mut zero_at = zrel(first[0].0, first[0].1);
        for (j, &cj) in chain.iter().enumerate() {
            for &row in &cycles[cj] {
                for s in 0..2 {
                    let z = (zrel(row, s) + 64 - zero_at) % 64;
                    assert_eq!(
                        pulls_one(row, s),
                        RC[j] >> z & 1 == 1,
                        "{name}: round {j}'s ι at slice {z}"
                    );
                    iota_ones += pulls_one(row, s) as usize;
                }
            }
            if j + 1 < chain.len() {
                zero_at = (zero_at + offset[cj]) % 64;
            }
            rounds += 1;
        }
    }
    assert_eq!(rounds, 23 * perms);
    let rc_ones: usize = RC[..23].iter().map(|r| r.count_ones() as usize).sum();
    assert_eq!(iota_ones, rc_ones * perms);
    let mut last_ones = 0;
    for &row in &chi_rows {
        for k in 0..10 {
            let cell = row * w + 50 + k;
            let o = a.origin[cell];
            if o == FREE || o == HOLE || o as usize == cell {
                continue;
            }
            assert_eq!(a.row_regions[o as usize / w], one, "{name}: a chi row's ι cell");
            last_ones += 1;
        }
    }
    assert_eq!(
        last_ones,
        RC[23].count_ones() as usize * perms,
        "{name}: the last round's ι"
    );
    println!(
        "{name}: S64: {perms} permutations, {} θ, {} slice, {} chi rows; θ sums in cycles of 32, ρπ by π and ρ, ι at RC's \
         bits ({iota_ones} + {last_ones} ones): from the description alone",
        theta_rows.len(),
        slice_rows.len(),
        chi_rows.len()
    );

    // A wrong push at every role of the `theta`, `slice` and `chi` rows, kept consistent downstream: rejected at the slot.
    let masks = a.port_masks();
    let in_cone = |p: usize| masks[p] != [0, 0];
    let mut seed = 0x2545_f491_4f6c_dd1du64;
    let mut tried = 0;
    for (r, roles) in [(theta, 0..55), (slice, 0..55), (chi, 0..50)] {
        let rows = match r {
            x if x == theta => &theta_rows,
            x if x == slice => &slice_rows,
            _ => &chi_rows,
        };
        for role in roles {
            let slots: Vec<usize> = rows
                .iter()
                .map(|&row| row * w + role)
                .filter(|&p| in_cone(p) && a.kind[p] == 1)
                .collect();
            assert!(
                !slots.is_empty(),
                "{} role {role} in the cone",
                circuit.regions[r as usize].name
            );
            for _ in 0..2 {
                let p = slots[xorshift(&mut seed) as usize % slots.len()];
                let wrong = a.evaluate(honest, &HashMap::from([(p, Force::Add(K(1)))]));
                let public = a.public_of(&wrong, &c.public);
                match circuit.check(&wrong, &public) {
                    Err(Failure::Push { position, .. }) => {
                        assert_eq!(position as usize, p, "the slot's own formula rejects it")
                    }
                    other => panic!(
                        "{name}: a wrong push at {p} ({} role {role}): {other:?}",
                        circuit.regions[r as usize].name
                    ),
                }
                tried += 1;
            }
        }
    }
    // ι: a one feeding a slice row's ι made zero, a spare zero feeding it made one, a one made a non-bit (both slices).
    for s in 0..2 {
        let ones_feeding: Vec<usize> = slice_rows
            .iter()
            .map(|&row| a.origin[row * w + 55 + s] as usize)
            .filter(|&o| a.row_regions[o / w] == one)
            .collect();
        let spares_feeding: Vec<usize> = slice_rows
            .iter()
            .map(|&row| row * w + 55 + s)
            .filter(|&cell| a.origin[cell] as usize == cell)
            .collect();
        for (label, pool, delta) in [
            ("a one feeding ι", &ones_feeding, K(1)),
            ("a spare zero feeding ι", &spares_feeding, K(1)),
            ("a one feeding ι, a non-bit", &ones_feeding, K(6)),
        ] {
            for _ in 0..3 {
                let p = pool[xorshift(&mut seed) as usize % pool.len()];
                assert_eq!(a.kind[p], 1);
                let wrong = a.evaluate(honest, &HashMap::from([(p, Force::Add(delta))]));
                let public = a.public_of(&wrong, &c.public);
                match circuit.check(&wrong, &public) {
                    Err(Failure::Push { position, .. }) => {
                        assert_eq!(position as usize, p, "the slot's own formula rejects it")
                    }
                    other => panic!("{name}: {label} (slice {s}) at {p}: {other:?}"),
                }
                tried += 1;
            }
        }
    }
    println!(
        "{name}: {tried} wrong pushes (every role of the θ, slice and chi rows; ι's ones and spare zeros): rejected at the slot"
    );

    // ρπ's wiring is load-bearing: two lanes of a slice row (either slice) swapped, re-evaluated: the circuit fails.
    let mut swaps = 0;
    while swaps < 8 {
        let row = slice_rows[xorshift(&mut seed) as usize % slice_rows.len()];
        let (l1, l2) = (xorshift(&mut seed) as usize % 50, xorshift(&mut seed) as usize % 50);
        let (p1, p2) = (row * w + l1, row * w + l2);
        let push = |p: usize| honest[circuit.sigma[p] as usize];
        if l1 == l2 || push(p1) == push(p2) || !in_cone(p1) || !in_cone(p2) {
            continue;
        }
        let mut bad = circuit.clone();
        bad.sigma.swap(p1, p2);
        let b = Audit::new(&bad);
        let rewired = b.evaluate(honest, &HashMap::new());
        let public = b.public_of(&rewired, &c.public);
        assert!(
            bad.check(&rewired, &c.public).is_err(),
            "{name}: lanes {l1}, {l2} of row {row} swapped: accepted"
        );
        assert!(
            public != c.public || bad.check(&rewired, &public).is_err(),
            "{name}: the swap changes what the ports read"
        );
        swaps += 1;
    }
    println!("{name}: {swaps} ρπ wire swaps (values differing), re-evaluated: rejected");
}

#[test]
#[ignore]
fn audit_s64_8() {
    vectors::deep(|| {
        audit("keccak8_rec4", 8, S64_LOG_WIDTH);
        audit_s64("keccak8_rec4");
    });
}

#[test]
#[ignore]
fn audit_s64_128() {
    vectors::deep(|| {
        audit("keccak128_rec4", 24, S64_LOG_WIDTH);
        audit_s64("keccak128_rec4");
    });
}
