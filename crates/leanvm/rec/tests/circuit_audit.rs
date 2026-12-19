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
//! 4. On the real, a flipped and a random stream, the circuit's claim payloads are `K320` of the claims an
//!    independent path encodes (`eval::call_inputs`: the recorded graph evaluated, `Claim::words`, the reference
//!    encoder).
//!
//! Ignored (each compiles a `2^24` circuit and re-evaluates it several times):
//! `cargo test --release -p leanvm_rec --test circuit_audit -- --ignored --nocapture`

#[path = "../../univariate/tests/vectors/mod.rs"]
mod vectors;

use leanvm_rec::circuit::compile::{Compiled, Inputs, pi2};
use leanvm_rec::circuit::spec::{Circuit, Failure, Formula, PublicInputs, Source};
use leanvm_rec::eval::evaluate;
use leanvm_statement::field::K;
use leanvm_statement::shapes::PROGRAM_IV;
use leanvm_statement::transcript::keccak_seed;
use leanvm_univariate::contract::{NAME, Recorded, record_verifier_with};

const FREE: u32 = u32::MAX;
const HOLE: u32 = u32::MAX - 1;

struct Audit<'a> {
    c: &'a Circuit,
    w: usize,
    row_regions: Vec<u16>,
    kappa: Vec<K>,
    /// Per position: the expression slot whose push it holds, FREE (a forward-only cycle) or HOLE.
    origin: Vec<u32>,
    /// Per position: 0 not an expression slot, 1 an ordinary one, 2 a bit (`c^2` of itself), 3 another self-reference.
    kind: Vec<u8>,
    /// The ordinary expression slots, operands first.
    order: Vec<u32>,
}

impl<'a> Audit<'a> {
    fn formula(&self, i: usize) -> &Formula {
        self.c.formula(&self.row_regions, i)
    }

    fn new(c: &'a Circuit) -> Self {
        c.check_shape().expect("the shape");
        let (n, w) = (c.n(), c.width());
        let row_regions = c.row_regions();
        let kappa = c.kappa_column();
        let mut pred = vec![u32::MAX; n];
        for (i, &s) in c.sigma.iter().enumerate() {
            if (s as usize) < n {
                assert_eq!(pred[s as usize], u32::MAX, "sigma injective");
                pred[s as usize] = i as u32;
            }
        }
        let is_forward = |i: usize| matches!(c.formula(&row_regions, i), Formula::Forward);
        let mut origin = vec![FREE; n];
        for q in 0..n {
            let mut j = pred[q];
            if j == u32::MAX {
                assert!(matches!(c.formula(&row_regions, q), Formula::Port(_)), "only a hole has no push into it");
                origin[q] = HOLE;
                continue;
            }
            let mut free = false;
            while is_forward(j as usize) {
                if j as usize == q {
                    free = true;
                    break;
                }
                j = pred[j as usize];
                assert_ne!(j, u32::MAX, "a forward is pushed to");
            }
            origin[q] = if free { FREE } else { j };
            if !free {
                assert!(matches!(c.formula(&row_regions, j as usize), Formula::Expr(_)), "a port pushes outside");
            }
        }
        let mut kind = vec![0u8; n];
        for p in 0..n {
            let Formula::Expr(poly) = c.formula(&row_regions, p) else { continue };
            let row = p & !(w - 1);
            let selfref = poly.reads().any(|cell| origin[row + cell as usize] == p as u32);
            kind[p] = if !selfref {
                1
            } else if poly.linear.is_empty()
                && poly.quadratic == vec![((p - row) as u8, (p - row) as u8, K(1))]
                && kappa[p] == K(0)
            {
                2
            } else {
                3
            };
        }
        let mut a = Self { c, w, row_regions, kappa, origin, kind, order: Vec::new() };
        a.sort();
        a
    }

    /// The ordinary expression slots in an order where each comes after those it reads; panics on a cycle.
    fn sort(&mut self) {
        let n = self.c.n();
        let mut state = vec![0u8; n];
        let mut order = Vec::new();
        let mut stack: Vec<(u32, u8)> = Vec::new();
        for p0 in 0..n {
            if self.kind[p0] != 1 || state[p0] != 0 {
                continue;
            }
            state[p0] = 1;
            stack.push((p0 as u32, 0));
            while let Some(&(p, k)) = stack.last() {
                let p = p as usize;
                let Formula::Expr(poly) = self.formula(p) else { unreachable!() };
                let reads: Vec<u8> = poly.reads().collect();
                let row = p & !(self.w - 1);
                let mut pushed = false;
                let mut k = k as usize;
                while k < reads.len() {
                    let o = self.origin[row + reads[k] as usize];
                    k += 1;
                    if o == FREE || o == HOLE {
                        continue;
                    }
                    let o = o as usize;
                    if self.kind[o] != 1 {
                        continue;
                    }
                    match state[o] {
                        0 => {
                            stack.last_mut().expect("a frame").1 = k as u8;
                            state[o] = 1;
                            stack.push((o as u32, 0));
                            pushed = true;
                            break;
                        }
                        1 => panic!("a cycle of expression slots through {o} and {p}"),
                        _ => {}
                    }
                }
                if !pushed {
                    state[p] = 2;
                    order.push(p as u32);
                    stack.pop();
                }
            }
        }
        self.order = order;
    }

    /// The witness recomputed from `given`: its words at the bits, the other self-references, the free cycles and the
    /// holes; every other position from the formulas.
    fn evaluate(&self, given: &[K]) -> Vec<K> {
        self.evaluate_with(given, None)
    }

    /// [`Self::evaluate`], the push of one ordinary slot replaced by `forced` plus its formula's (a cheating prover's
    /// consistent witness downstream of a wrong value).
    fn evaluate_with(&self, given: &[K], forced: Option<(usize, K)>) -> Vec<K> {
        let n = self.c.n();
        let mut push = vec![K(0); n];
        let value_of = |push: &[K], q: usize| -> K {
            match self.origin[q] {
                FREE | HOLE => given[q],
                o => match self.kind[o as usize] {
                    1 => push[o as usize],
                    _ => given[o as usize],
                },
            }
        };
        let mut cells = vec![K(0); self.w];
        for &p in &self.order {
            let p = p as usize;
            let Formula::Expr(poly) = self.formula(p) else { unreachable!() };
            let row = p & !(self.w - 1);
            for cell in poly.reads() {
                cells[cell as usize] = value_of(&push, row + cell as usize);
            }
            push[p] = poly.eval(&cells) + self.kappa[p];
            if let Some((at, delta)) = forced
                && at == p
            {
                push[p] = push[p] + delta;
            }
        }
        (0..n).map(|q| value_of(&push, q)).collect()
    }

    /// Each port's limb cells.
    fn port_cells(&self) -> Vec<Vec<usize>> {
        self.c
            .ports
            .iter()
            .map(|port| {
                let Formula::Port(cells) = self.formula(port.position as usize) else { unreachable!() };
                let row = port.position as usize & !(self.w - 1);
                cells.iter().map(|&cell| row + cell as usize).collect()
            })
            .collect()
    }

    /// Per position: the ports its value reaches (bit `J % 128` of word `J / 128`).
    fn port_masks(&self) -> Vec<[u128; 2]> {
        let n = self.c.n();
        assert!(self.c.ports.len() <= 256);
        let mut mask = vec![[0u128; 2]; n];
        for (j, cells) in self.port_cells().iter().enumerate() {
            for &q in cells {
                match self.origin[q] {
                    FREE => mask[q][j / 128] |= 1 << (j % 128),
                    HOLE => panic!("a port reads a hole"),
                    o => mask[o as usize][j / 128] |= 1 << (j % 128),
                }
            }
        }
        for &p in self.order.iter().rev() {
            let p = p as usize;
            let m = mask[p];
            if m == [0, 0] {
                continue;
            }
            let Formula::Expr(poly) = self.formula(p) else { unreachable!() };
            let row = p & !(self.w - 1);
            for cell in poly.reads() {
                let q = row + cell as usize;
                let at = match self.origin[q] {
                    FREE => q,
                    HOLE => panic!("slot {p} in the ports' cone reads a hole"),
                    o => o as usize,
                };
                mask[at][0] |= m[0];
                mask[at][1] |= m[1];
            }
        }
        mask
    }
}

fn region_name(c: &Circuit, row_regions: &[u16], p: usize) -> String {
    match row_regions[p >> c.log_width] {
        u16::MAX => "(none)".into(),
        r => c.regions[r as usize].name.clone(),
    }
}

/// The public inputs the witness's ports hold (the zero ports aside).
fn public_of(c: &Circuit, a: &Audit, w: &[K], like: &PublicInputs) -> PublicInputs {
    let mut public = like.clone();
    for (port, cells) in c.ports.iter().zip(a.port_cells()) {
        let limbs: Vec<u64> = cells.iter().map(|&q| w[q].0).collect();
        match port.source {
            Source::Statement => {
                for (l, x) in limbs.iter().enumerate() {
                    public.statement[8 * l..8 * l + 8].copy_from_slice(&x.to_be_bytes());
                }
            }
            Source::ClaimHash(i) => {
                for (l, x) in limbs.iter().enumerate() {
                    public.claim_hashes[i as usize][8 * l..8 * l + 8].copy_from_slice(&x.to_be_bytes());
                }
            }
            Source::Root(i) => {
                for (l, x) in limbs.iter().enumerate() {
                    public.roots[i as usize][32 - 8 * l..40 - 8 * l].copy_from_slice(&x.to_be_bytes());
                }
            }
            Source::Element(i) => {
                public.elements[i as usize] = leanvm_statement::field::E::new(limbs[0], limbs[1], limbs[2]);
            }
            Source::Zero | Source::Pad => {}
        }
    }
    public
}

fn compiled(recorded: &Recorded, public: [u8; 32], stream: &[u8]) -> Compiled {
    pi2(recorded, &Inputs { program_iv: PROGRAM_IV, public, stream })
}

fn xorshift(seed: &mut u64) -> u64 {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 7;
    *seed ^= *seed << 17;
    *seed
}

fn audit(name: &str, flips: usize) {
    let v = vectors::committed(name);
    let variant = vectors::variant_of(&v.config);
    let recorded = record_verifier_with(&v.shape, variant, &vectors::setup_roots(&v));
    let stream = v.calldata[vectors::PI1_STREAM_AT..].to_vec();
    let c = compiled(&recorded, v.public, &stream);
    let circuit = &c.finished.circuit;
    let honest = &c.finished.witness;
    assert_eq!(circuit.check(honest, &c.public), Ok(()));
    let a = Audit::new(circuit);
    let n = circuit.n();

    // 2. The evaluator reproduces the compiler's witness from the bits and the free values alone.
    let again = a.evaluate(honest);
    let differing = (0..n).filter(|&i| again[i] != honest[i]).count();
    assert_eq!(differing, 0, "{name}: the witness is the formulas' on its bits and free values");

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
                *by_region.entry(region_name(circuit, &a.row_regions, p)).or_default() += 1;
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
    assert_eq!(free_cycles.len(), c.finished.stats.free_values, "{name}: the free cycles in the ports' cone");
    assert_eq!(c.finished.stats.free_values, 9, "{name}: the free values");
    assert_eq!(unchecked, 0, "{name}: a bit in the cone that no zero port and no statement reads");

    // 3. Bits flipped, the witness re-evaluated: valid but for the public side, and a zero port catches it.
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    let mut caught_by: std::collections::BTreeMap<String, usize> = Default::default();
    for k in 0..flips {
        let pool = if k % 2 == 0 && !element_like.is_empty() { &element_like } else { &bits };
        let p = pool[xorshift(&mut seed) as usize % pool.len()];
        let mut given = honest.clone();
        given[p] = given[p] + K(1);
        let w = a.evaluate(&given);
        let public = public_of(circuit, &a, &w, &c.public);
        let payloads_changed = public.claim_hashes != c.public.claim_hashes;
        match circuit.check(&w, &public) {
            Err(Failure::Public { port, .. }) => {
                assert_eq!(circuit.ports[port as usize].source, Source::Zero, "only a zero port is left to fail");
                *caught_by
                    .entry(format!(
                        "zero port (payloads {})",
                        if payloads_changed { "changed" } else { "unchanged" }
                    ))
                    .or_default() += 1;
            }
            other => panic!(
                "{name}: bit {p} ({}) flipped: {other:?}; payloads changed: {payloads_changed}",
                region_name(circuit, &a.row_regions, p)
            ),
        }
    }
    println!("{name}: {flips} bits flipped and re-evaluated: {caught_by:?}");

    // 3b. Targeted: a non-bit at a fused bit's and a copied bit's self-loop; a wrong value pushed by a Θ row (a b, a C),
    // a Χ row (a χ output, a D), a last round's D unit and a fused XOR slot, each kept consistent downstream.
    for region in ["bit+xor", "bit+copy"] {
        let targets: Vec<usize> =
            bits.iter().copied().filter(|&p| region_name(circuit, &a.row_regions, p) == region).collect();
        for k in 0..3 {
            let p = targets[xorshift(&mut seed) as usize % targets.len()];
            let mut given = honest.clone();
            given[p] = K(2 + k);
            let w = a.evaluate(&given);
            let public = public_of(circuit, &a, &w, &c.public);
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
            .filter(|&p| p % w16 == role && in_cone(p) && a.kind[p] == 1 && region_name(circuit, &a.row_regions, p) == region)
            .collect();
        assert!(!slots.is_empty(), "{region} role {role} in the cone");
        slots[xorshift(seed) as usize % slots.len()]
    };
    for (region, role) in [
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
    ] {
        for _ in 0..3 {
            let p = pick(&mut seed, region, role);
            let w = a.evaluate_with(honest, Some((p, K(1))));
            let public = public_of(circuit, &a, &w, &c.public);
            match circuit.check(&w, &public) {
                Err(Failure::Push { position, .. }) => assert_eq!(position as usize, p, "the slot's own formula rejects it"),
                other => panic!("{name}: a wrong push at {p} ({region} role {role}): {other:?}"),
            }
        }
    }
    println!("{name}: non-bits at bit slots and wrong pushes at the Θ rows' b and C, the Χ rows' χ and D, the last rounds' D units and fused XOR slots: all rejected at the slot");

    // 4. The payloads against an independent encoding, on streams that are no proof too.
    let iv = recorded.iv(&PROGRAM_IV);
    let mut flipped = stream.clone();
    flipped[stream.len() / 3] ^= 0x40;
    let random = leanvm_univariate::contract::sample_stream(stream.len(), 0xfeed_beef);
    let hashed: Vec<usize> = circuit.hashed.iter().map(|&i| i as usize).collect();
    for (label, st) in [("real", stream.clone()), ("flipped", flipped), ("random", random)] {
        let m = if label == "real" { None } else { Some(compiled(&recorded, v.public, &st)) };
        let public = m.as_ref().map_or(&c.public, |m| &m.public);
        let values = evaluate(&recorded.graph, keccak_seed(&NAME, &iv, &v.public), &v.public, &st);
        let claims = leanvm_rec::eval::call_inputs(&recorded, &values, &st);
        let lens: Vec<usize> = claims.iter().map(Vec::len).collect();
        let list: Vec<u8> = hashed.iter().flat_map(|&i| claims[i].clone()).collect();
        let expected: Vec<[u8; 40]> = (!hashed.is_empty()).then(|| pcs_claim::lean_pcs::k320(&list)).into_iter().collect();
        assert_eq!(public.claim_hashes, expected, "{name}, {label} stream: the payloads");
        if let Some(m) = &m {
            assert_eq!(m.finished.circuit.sigma, circuit.sigma);
            assert_eq!(m.finished.circuit.kappa, circuit.kappa);
            assert_eq!(a.evaluate(&m.finished.witness), m.finished.witness, "{label}: re-evaluated");
        }
        println!("{name}, {label} stream: claims of {lens:?} bytes; the payload is K320 of the independent encodings' list");
    }
}

#[test]
#[ignore]
fn audit_rec4_128() {
    vectors::deep(|| audit("keccak128_rec4", 24));
}

#[test]
#[ignore]
fn audit_rec4_400() {
    vectors::deep(|| audit("keccak_rec4", 8));
}

#[test]
#[ignore]
fn audit_rec3_128() {
    vectors::deep(|| audit("keccak128_rec3", 8));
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
    let c = compiled(&recorded, v.public, &stream);
    let circuit = &c.finished.circuit;
    let honest = &c.finished.witness;
    assert_eq!(circuit.check(honest, &c.public), Ok(()));
    let a = Audit::new(circuit);
    let (n, w) = (circuit.n(), a.w);
    assert_eq!(w, 8, "D8t");
    assert!(circuit.kappa.is_empty(), "{name}: a setup constant");
    let region = |name: &str| circuit.regions.iter().position(|r| r.name == name).unwrap_or_else(|| panic!("region {name}")) as u16;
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
    assert_eq!(1usize << one_blocks[0].log_rows, c.finished.stats.rows["one"], "{name}: no padding row of ones");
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
            assert_eq!(a.row_regions[origin as usize / w], one, "{name}: Χ row {row}'s cell 7 pulls neither a one nor its spare");
            assert_eq!(honest[cell], K(1));
            by_one.push(origin as usize);
        }
    }
    assert_eq!(by_one.len(), 86 * c.permutations, "{name}: ι's ones, 86 a permutation");
    assert_eq!(by_one.len() + by_spare.len(), c.finished.stats.rows["keccak8/chi"], "{name}: every Χ row made");
    println!(
        "{name}: no κ; {ones} ones in one block; {} Χ rows' cell 7: {} pull a one ({} permutations), {} their own spare zero; {padding} padding rows",
        by_one.len() + by_spare.len(),
        by_one.len(),
        c.permutations,
        by_spare.len()
    );
    let mut seed = 0x51ed_270b_9e37_79b9u64;
    for (label, pool, delta) in [("a one feeding ι", &by_one, K(1)), ("a spare zero feeding ι", &by_spare, K(1)), ("a one feeding ι, a non-bit", &by_one, K(6))] {
        let p = pool[xorshift(&mut seed) as usize % pool.len()];
        assert_eq!(a.kind[p], 1);
        let wrong = a.evaluate_with(honest, Some((p, delta)));
        let public = public_of(circuit, &a, &wrong, &c.public);
        match circuit.check(&wrong, &public) {
            Err(Failure::Push { position, .. }) => assert_eq!(position as usize, p, "the slot's own formula rejects it"),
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
