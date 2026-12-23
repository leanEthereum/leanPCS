// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! `π2`'s circuit compiled from `π1`'s recorded verifier (SPEC-REC.md §2, §10), its witness from the real Keccak VM
//! proofs (`crates/leanvm/univariate/tests/vectors/`: π1-rec4's, π1-rec3's and the main line's).
//!
//! - every position's pull equals its push, and the public side holds (`spec::Circuit::check`);
//! - the circuit's calls, on its public inputs, are exactly the vector's claims;
//! - every digest and every element is `eval::evaluate`'s;
//! - a flipped stream byte, a changed public input, a changed witness word are each caught;
//! - the layout's counts: `N`, the fill, the regions, the blocks and the selector pairs; the free values (any value
//!   the compiler leaves free but the limbs of π1's three stream scalars never hashed would be under-constrained;
//!   `tests/circuit_audit.rs` audits the circuit itself);
//! - π1's claims hashed as many as fit, the last dropped first (`keccak_rec4_128_drops_the_last_claim_first`: the
//!   reference circuit compiled within fewer positions);
//! - (`keccak_rec4_128_any_stream`, ignored) on streams that are no proof, the digests and elements still the
//!   evaluator's.
//!
//! `cargo test --release -p leanvm_rec --test circuit -- --nocapture --test-threads 1`

#[path = "../../univariate/tests/vectors/mod.rs"]
mod vectors;

use leanvm_rec::circuit::compile::{
    Compiled, Inputs, LOG_WIDTH, S16_LOG_WIDTH, S32_LOG_WIDTH, pi2, pi2_with, pi2_within,
};
use leanvm_rec::circuit::spec::{CallWord, Failure};
use leanvm_rec::eval::{Value, evaluate};
use leanvm_statement::evm::record::Node;
use leanvm_statement::field::K;
use leanvm_statement::shapes::PROGRAM_IV;
use leanvm_statement::transcript::keccak_seed;
use leanvm_univariate::contract::{NAME, Recorded, record_verifier_with};

fn compiled(recorded: &Recorded, iv: [u8; 32], public: [u8; 32], stream: &[u8]) -> Compiled {
    compiled_within(recorded, iv, public, stream, 1 << 24)
}

/// [`compiled`] within `max_positions` used positions (`compile::pi2_within`).
fn compiled_within(
    recorded: &Recorded,
    iv: [u8; 32],
    public: [u8; 32],
    stream: &[u8],
    max_positions: usize,
) -> Compiled {
    let inputs = Inputs {
        program_iv: PROGRAM_IV,
        public,
        stream,
    };
    let c = pi2_within(recorded, &inputs, max_positions, LOG_WIDTH);
    assert_eq!(
        c.pi1_iv, iv,
        "the circuit's seed hashes the recorded verifier's contract IV"
    );
    c
}

/// π1's real proof `name`: its recorded verifier, its stream and π1's contract IV.
fn real(name: &str) -> (vectors::Vector, Recorded, Vec<u8>, [u8; 32]) {
    let v = vectors::committed(name);
    let variant = vectors::variant_of(&v.config);
    // The contract binds the proof's setup commitment `F` (the third claim's).
    let roots = vectors::setup_roots(&v);
    let recorded = record_verifier_with(&v.shape, variant, &roots);
    let stream = v.calldata[vectors::PI1_STREAM_AT..].to_vec();
    let iv = recorded.iv(&PROGRAM_IV);
    (v, recorded, stream, iv)
}

/// The free values of π2's circuit on π1-rec4 and π1-rec3: the limbs of π1's three 24-byte stream scalars never hashed
/// (`compile`'s free limbs, bound by the zero checks and the claims that read them). A free value is any word the
/// witness may take: one more would be a value no formula constrains.
const FREE_VALUES: usize = 9;

/// Keccak-f's positions a permutation in D8t (`docs/night/rd8t.md`; `circuit::tests::d8_rows_a_permutation`): 320 Θ
/// rows and 320 Χ rows a round.
const KECCAK_POSITIONS: usize = 8 * 24 * 640;

/// The positions a last round's plane not made saves in D8t: its 64 Χ rows, less the 16 `d` rows of four D units that
/// make the D values those rows held.
const UNMADE_PLANE_POSITIONS: usize = 8 * (64 - 16);

fn report(name: &str, layout: &str, c: &Compiled) {
    let s = &c.finished.stats;
    println!(
        "{name} {layout}: N = 2^{} ({} positions used, {:.1}%), {} rows, {} blocks, {} selector pairs, {} regions",
        s.log_n,
        s.positions_used,
        100.0 * s.fill(),
        s.rows_used,
        s.blocks,
        s.pairs,
        s.rows.len()
    );
    println!(
        "  Keccak-256 calls {}, Keccak-f {}, packings {}, free bits (alone, with a copy) {:?}, E units (ended, copied first) mul {:?} add {:?} square {:?}",
        c.keccak_calls, c.permutations, c.packings, c.free_bits, c.arith[0], c.arith[1], c.arith[2]
    );
    println!(
        "  values {}, free {}, junk {}, free ends {}, dead slots {}, kappa {}, ports {}, forwards placed {} / unplaced {}",
        s.values,
        s.free_values,
        s.junk,
        s.free_ends,
        s.dead_slots,
        s.kappa,
        s.ports,
        s.forwards_placed,
        s.forwards_unplaced
    );
    println!(
        "  rows in blocks (padding included) {}, the verifier's formulas: {} terms, {} products; quotient 15N = 2^{:.2} words",
        s.rows_in_blocks,
        s.formula_terms,
        s.formula_products,
        (15.0f64).log2() + s.log_n as f64
    );
    let w = 1usize << s.log_width;
    for (region, rows) in &s.rows {
        println!("  {region:<22} {rows:>9} rows {:>10} positions", rows * w);
    }
}

/// A leanPCS claim's words, as the circuit's calls hold them: its root's two (its first 32 bytes, then its last 8 on
/// top of zeros), then its out-of-domain answer, point and value, each an element's word.
fn claim_words(claim: &[u8]) -> Vec<u8> {
    let c = pcs_claim::lean_pcs::PcsClaim::decode(claim).expect("a well-formed claim");
    let element = |x: primitives::field::F192| {
        let mut w = [0u8; 32];
        w[8..].copy_from_slice(&pcs_claim::element_bytes(x));
        w
    };
    let mut out = c.root[..32].to_vec();
    out.extend(c.root[32..].iter().copied().chain([0; 24]));
    for x in [c.ood].into_iter().chain(c.point.iter().copied()).chain([c.value]) {
        out.extend(element(x));
    }
    out
}

/// `(log N, the fill's bounds)` expected, π1's claims `hashed` hashed in the circuit: compiled within `max_positions`
/// used positions (`compile::pi2_within`), and checked. Returns the positions used.
fn run(name: &str, log_n: u8, fill: (f64, f64), max_positions: usize, hashed: &[u32]) -> usize {
    let (v, recorded, stream, iv) = real(name);
    let c = compiled_within(&recorded, iv, v.public, &stream, max_positions);
    let s = &c.finished.stats;
    report(name, "D8t", &c);
    assert_eq!(
        c.finished.circuit.hashed, hashed,
        "{name}: the claims hashed in the circuit"
    );
    // The counts: N, the fill, the free values, Keccak-f's positions, a block or two a region.
    assert_eq!(s.log_n, log_n, "{name}: N");
    assert_eq!(s.free_values, FREE_VALUES, "{name}: the free values");
    assert!(
        fill.0 <= s.fill() && s.fill() <= fill.1,
        "{name}: the fill {}",
        s.fill()
    );
    let keccak: usize = s
        .rows
        .iter()
        .filter(|(r, _)| r.starts_with("keccak"))
        .map(|(_, &n)| n)
        .sum();
    // Every permutation's rows, but the last rounds' planes no lane read needs.
    assert_eq!(
        keccak << s.log_width,
        c.permutations * KECCAK_POSITIONS - c.planes_unmade * UNMADE_PLANE_POSITIONS,
        "{name}: Keccak-f's positions"
    );
    // At most two blocks a region on average; three where the rows fill `2^L` but for a few (π1-rec3 at 400
    // signatures with `C1`'s claim hashed in the circuit: 99.9%, little room to pad a region to fewer blocks).
    assert!(
        s.blocks <= 3 * s.rows.len(),
        "{name}: at most three blocks a region on average"
    );
    let circuit = &c.finished.circuit;
    let w = &c.finished.witness;
    // No setup constant `κ` (π2v8, `docs/night/rgas2.md`): the setup commits `σ` alone.
    assert!(circuit.kappa.is_empty() && s.kappa == 0, "{name}: no setup constant κ");

    // Every pull equals its push, and the public side holds.
    assert_eq!(circuit.check(w, &c.public), Ok(()), "{name}: the circuit holds");
    // The calls on the public inputs are the vector's claims, word by word (root, out-of-domain answer, point,
    // value: the claims the contract packs and hashes).
    // The claims hashed in the circuit are the vector's by their hashes `h40("leanPCS-claim", c)` (π2v10); the others
    // by their words.
    let hashed: Vec<usize> = circuit.hashed.iter().map(|&i| i as usize).collect();
    let words: Vec<Vec<u8>> = (v.claims.iter().enumerate())
        .filter(|(i, _)| !hashed.contains(i))
        .map(|(_, claim)| claim_words(claim))
        .collect();
    assert_eq!(
        circuit.call_inputs(&c.public),
        words,
        "{name}: the calls are the vector's"
    );
    let hashes: Vec<[u8; 40]> = hashed
        .iter()
        .map(|&i| leanvm_rec::statement::claim_hash(&v.claims[i]))
        .collect();
    assert_eq!(
        c.public.claim_hashes, hashes,
        "{name}: the claims' hashes are the vector's claims'"
    );
    let back = circuit
        .public_from_calls(v.public, &words)
        .map(|p| leanvm_rec::circuit::spec::PublicInputs {
            claim_hashes: hashes.clone(),
            ..p
        });
    // A pair's challenge `z` is read back from its two coordinates; one alone (`y_0(z)`, a quadratic in `z`) does not
    // give it: so where an encoded call has a pair's one coordinate, its other in a claim the circuit hashes (`F`'s
    // last with `C1`'s and `C2`'s claims hashed), the calls do not give the public inputs back.
    let mut coordinates: std::collections::BTreeMap<u32, [bool; 2]> = Default::default();
    for w in circuit.calls.iter().flatten() {
        if let CallWord::Pair { element, coordinate } = *w {
            coordinates.entry(element).or_default()[coordinate as usize] = true;
        }
    }
    if coordinates.values().all(|&[y0, y1]| y0 && y1) {
        assert_eq!(
            back.as_ref(),
            Some(&c.public),
            "{name}: the public inputs are read back from the calls"
        );
    } else {
        assert_eq!(
            back, None,
            "{name}: a pair's one coordinate does not give its challenge"
        );
    }
    // The digests and the elements are the evaluator's.
    let seed = keccak_seed(&NAME, &iv, &v.public);
    let values = evaluate(&c.expanded, seed, &v.public, &stream);
    for (&id, digest) in &c.digests {
        let mut bytes = [0u8; 32];
        for (i, &d) in digest.iter().enumerate() {
            bytes[i / 8] |= (c.finished.words[d as usize].0 as u8) << (i % 8);
        }
        assert_eq!(Value::State(bytes), values[id as usize], "{name}: digest of node {id}");
    }
    for (&id, limbs) in &c.limbs {
        let x = values[id as usize].e();
        let words = limbs.map(|l| c.finished.words[l as usize]);
        assert_eq!(
            words,
            [K(x.c0), K(x.c1), K(x.c2)],
            "{name}: the limbs of node {id} ({:?})",
            c.expanded.nodes[id as usize]
        );
    }
    println!("  checked: {} digests, {} elements", c.digests.len(), c.limbs.len());

    // A changed public input is caught.
    let mut other = c.public.clone();
    other.statement[5] ^= 1;
    assert!(
        matches!(circuit.check(w, &other), Err(Failure::Public { .. })),
        "{name}: the statement"
    );
    // An element and a root, where the contract encodes a claim (none with π1's three claims hashed), and a claim's
    // hash.
    if c.public.elements.len() > 3 {
        let mut other = c.public.clone();
        other.elements[3].c1 ^= 1 << 7;
        assert!(
            matches!(circuit.check(w, &other), Err(Failure::Public { .. })),
            "{name}: an element"
        );
    }
    if !c.public.roots.is_empty() {
        let mut other = c.public.clone();
        other.roots[0][9] ^= 1;
        assert!(
            matches!(circuit.check(w, &other), Err(Failure::Public { .. })),
            "{name}: a root"
        );
    }
    for k in 0..c.public.claim_hashes.len() {
        let mut other = c.public.clone();
        other.claim_hashes[k][9] ^= 1;
        assert!(
            matches!(circuit.check(w, &other), Err(Failure::Public { .. })),
            "{name}: claim hash {k}"
        );
        // The claim's hash without the tag (π2v9's `K320` of the claim alone) is not the circuit's.
        let mut other = c.public.clone();
        other.claim_hashes[k] = pcs_claim::lean_pcs::k320(&v.claims[hashed[k]]);
        assert!(
            matches!(circuit.check(w, &other), Err(Failure::Public { .. })),
            "{name}: claim hash {k} untagged"
        );
    }
    // The hashes in another order (the statement hashes them in π1's claims' order).
    if c.public.claim_hashes.len() >= 2 {
        let mut other = c.public.clone();
        other.claim_hashes.swap(0, 1);
        assert!(
            matches!(circuit.check(w, &other), Err(Failure::Public { .. })),
            "{name}: claim hashes swapped"
        );
    }
    // A changed witness word at wired positions is caught.
    let mut seed = 0x2545_f491_4f6c_dd1du64;
    let mut bad = w.clone();
    for _ in 0..30 {
        let i = loop {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            let i = seed as usize % circuit.n();
            if circuit.sigma[i] as usize != i {
                break i;
            }
        };
        let word = bad[i];
        bad[i] = word + K(1 << (seed % 64));
        assert!(
            circuit.check(&bad, &c.public).is_err(),
            "{name}: a change at {i} is caught"
        );
        bad[i] = word;
    }
    // A flipped stream byte (hashed, and in the middle) gives another witness the public side rejects.
    let mut mutated = stream.clone();
    mutated[stream.len() / 2] ^= 1;
    let m = compiled_within(&recorded, iv, v.public, &mutated, max_positions);
    assert_eq!(
        m.finished.circuit.hashed, circuit.hashed,
        "the claims hashed do not depend on the proof"
    );
    assert_eq!(
        m.finished.circuit.sigma, circuit.sigma,
        "the circuit does not depend on the proof"
    );
    assert_eq!(
        m.finished.circuit.kappa, circuit.kappa,
        "the circuit does not depend on the proof"
    );
    assert!(
        matches!(
            circuit.check(&m.finished.witness, &c.public),
            Err(Failure::Public { .. })
        ),
        "{name}: a flipped stream byte is caught"
    );
    let zero_checks = recorded.graph.zero.len();
    let nodes = c.expanded.nodes.iter().filter(|n| matches!(n, Node::Mul(..))).count();
    println!("  mutations caught; {zero_checks} zero checks, {nodes} products in the expanded graph");
    s.positions_used
}

/// π1-rec4 at the reference shape (128 signatures), D8t: `2^24` positions at 95.5% with π1's three claims hashed
/// (each `h40("leanPCS-claim", c)`).
#[test]
fn keccak_rec4_128_d8t() {
    vectors::deep(|| run("keccak128_rec4", 24, (0.90, 0.99), 1 << 24, &[0, 1, 2]));
}

/// π1-rec4 at 400 signatures, D8t: `2^24` positions at 97.1% with π1's three claims hashed.
#[test]
fn keccak_rec4_400_d8t() {
    vectors::deep(|| run("keccak_rec4", 24, (0.90, 1.0), 1 << 24, &[0, 1, 2]));
}

/// π1-rec5 at 8 signatures (`docs/night/pi1fs.md`), D8t: the values at `t` carried in Flock's calls, 14 Keccak-f fewer
/// than π1-rec4's on the same trace; `N` stays `2^24`. Both real proofs' circuits hold, their calls are the vectors'
/// claims, and mutations are caught (`run`).
#[test]
fn keccak_rec5_8_d8t() {
    vectors::deep(|| {
        let rec5 = run("keccak8_rec5", 24, (0.70, 0.85), 1 << 24, &[0, 1, 2]);
        let rec4 = run("keccak8_rec4", 24, (0.85, 0.92), 1 << 24, &[0, 1, 2]);
        println!(
            "8 signatures, D8t: π1-rec4 {rec4} positions, π1-rec5 {rec5} ({} fewer)",
            rec4 - rec5
        );
        assert_eq!((rec4, rec5), REC5_8_D8T, "the positions used");
    });
}

/// π1-rec4's and π1-rec5's positions at 8 signatures in D8t (`keccak_rec5_8_d8t`).
const REC5_8_D8T: (usize, usize) = (14_771_440, 13_049_200);

/// π1-rec4 against π1-rec5 (`docs/night/pi1fs.md`, ignored): their recorded verifiers at 8, 128, 400 and 1,000
/// signatures compiled on sample streams (the circuit depends on the graph only) in D8t's rows and S32's, π1's three
/// claims hashed if they fit: `N` and the positions used.
#[test]
#[ignore = "compiles sixteen circuits on sample streams"]
fn rec5_budget() {
    vectors::deep(|| {
        let shapes = [
            ("8", vectors::committed("keccak8_rec4").shape),
            ("128", leanvm_rec::REFERENCE),
            ("400", vectors::committed("keccak_rec4").shape),
            (
                "1000",
                leanvm_univariate::Shape::of(&leanvm_statement::shapes::by_xmss(1000).shape),
            ),
        ];
        for (name, shape) in shapes {
            for variant in [leanvm_univariate::KECCAK_REC4, leanvm_univariate::KECCAK_REC5] {
                let recorded =
                    record_verifier_with(&shape, variant, &leanvm_univariate::contract::SetupRoots::REFERENCE);
                let stream = leanvm_univariate::contract::sample_stream(recorded.stream_len, 0x5eed);
                let inputs = Inputs {
                    program_iv: PROGRAM_IV,
                    public: [0x5a; 32],
                    stream: &stream,
                };
                for (rows, log_width) in [("D8t", LOG_WIDTH), ("S32", S32_LOG_WIDTH)] {
                    let c = pi2(&recorded, &inputs, log_width);
                    let s = &c.finished.stats;
                    println!(
                        "BUDGET {name} signatures, {:?}, {rows}: Keccak-f {}, N = 2^{}, {} positions used ({:.1}%), claims hashed {:?}",
                        variant.fs,
                        c.permutations,
                        s.log_n,
                        s.positions_used,
                        100.0 * s.fill(),
                        c.finished.circuit.hashed
                    );
                }
            }
        }
    });
}

/// π1-rec3 (the Lean's) at the reference shape: `compile::hashed_claims` gives its longer transcript room for `C1`'s
/// claim alone (D16v: 94.6%).
#[test]
fn keccak_rec3_128_d8t() {
    vectors::deep(|| run("keccak128_rec3", 24, (0.90, 0.99), 1 << 24, &[0]));
}

/// The claims hashed are as many as fit, the last dropped first: the reference circuit (π1-rec4, 128 signatures, its
/// three claims hashed) compiled within one position fewer than it uses hashes `C1`'s and `C2`'s claims, the contract
/// encoding `F`'s, and is checked as the full one is (`run`: the calls are the vector's claims, the circuit holds,
/// every mutation is caught); one position fewer again, `C1`'s alone; then none; then the compiler refuses it.
/// (`tests/pi2_real.rs`, `dropped_claim_end_to_end`, proves and verifies the first end to end.)
#[test]
fn keccak_rec4_128_drops_the_last_claim_first() {
    vectors::deep(|| {
        let (v, recorded, stream, iv) = real("keccak128_rec4");
        let within = |max_positions: usize| {
            let c = compiled_within(&recorded, iv, v.public, &stream, max_positions);
            (c.finished.circuit.hashed.clone(), c.finished.stats.positions_used)
        };
        let (hashed, three) = within(1 << 24);
        assert_eq!(hashed, [0, 1, 2]);
        let two = run("keccak128_rec4", 24, (0.85, 0.99), three - 1, &[0, 1]);
        assert!(two < three);
        let (hashed, one) = within(two - 1);
        assert_eq!(hashed, [0]);
        let (hashed, none) = within(one - 1);
        assert!(hashed.is_empty());
        println!("positions used with π1's claims hashed: [0, 1, 2] {three}, [0, 1] {two}, [0] {one}, none {none}");
        let refused = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| within(none - 1)))
            .expect_err("the compiler refuses a circuit that does not fit with no claim hashed");
        let message = refused.downcast::<String>().expect("a formatted panic");
        assert!(message.contains("none of its claims hashed"), "{message}");
    });
}

/// The circuit evaluates π1-rec4's graph on streams that are no proof (the reference's with a byte flipped, and a
/// random one): every digest and every element's limbs are the evaluator's, so the witness is the graph's on any stream,
/// not only on an accepted one; how many zero checks hold is printed.
#[test]
#[ignore = "compiles the reference circuit twice (2^24 positions)"]
fn keccak_rec4_128_any_stream() {
    vectors::deep(|| {
        let v = vectors::committed("keccak128_rec4");
        let variant = vectors::variant_of(&v.config);
        let recorded = record_verifier_with(&v.shape, variant, &vectors::setup_roots(&v));
        let stream = v.calldata[vectors::PI1_STREAM_AT..].to_vec();
        let iv = recorded.iv(&PROGRAM_IV);
        let mut flipped = stream.clone();
        flipped[stream.len() / 2] ^= 1;
        let random = leanvm_univariate::contract::sample_stream(stream.len(), 0xabcdef);
        for (label, st) in [("flipped", flipped), ("random", random)] {
            let m = compiled(&recorded, iv, v.public, &st);
            let values = evaluate(&m.expanded, keccak_seed(&NAME, &iv, &v.public), &v.public, &st);
            for (&id, digest) in &m.digests {
                let mut bytes = [0u8; 32];
                for (i, &d) in digest.iter().enumerate() {
                    bytes[i / 8] |= (m.finished.words[d as usize].0 as u8) << (i % 8);
                }
                assert_eq!(Value::State(bytes), values[id as usize], "{label}: digest of node {id}");
            }
            for (&id, limbs) in &m.limbs {
                let x = values[id as usize].e();
                let words = limbs.map(|l| m.finished.words[l as usize]);
                assert_eq!(words, [K(x.c0), K(x.c1), K(x.c2)], "{label}: limbs of node {id}");
            }
            let holding = (recorded.graph.zero.iter())
                .filter(|&&(id, _)| values[m.map[id as usize] as usize].e() == leanvm_statement::field::E::default())
                .count();
            println!(
                "{label} stream: {} digests, {} elements agree; zero checks holding {holding}/{}",
                m.digests.len(),
                m.limbs.len(),
                recorded.graph.zero.len()
            );
        }
    });
}

/// The main line (every challenge hashed, the batch one variable a round) at 32 signatures: in D16v it did not fit
/// `2^24` (`2^25` at 53.6%), which is why the recursion proves π1-rec4 (π1-rec3 before it); D8t's rows fit it in
/// `2^24`, none of its claims hashed (`compile::hashed_claims`), and its witness holds.
#[test]
fn keccak_32_d8t_fits() {
    std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(|| {
            let v = vectors::committed("keccak");
            let recorded = record_verifier_with(&v.shape, vectors::variant_of(&v.config), &vectors::setup_roots(&v));
            let stream = &v.calldata[vectors::PI1_STREAM_AT..];
            let c = compiled(&recorded, recorded.iv(&PROGRAM_IV), v.public, stream);
            report("keccak (main line, 32 signatures)", "D8t", &c);
            assert_eq!(c.finished.stats.log_n, 24);
            assert!(c.finished.circuit.hashed.is_empty());
            assert!(c.finished.circuit.kappa.is_empty(), "no setup constant κ");
            assert_eq!(c.finished.circuit.check(&c.finished.witness, &c.public), Ok(()));
        })
        .expect("a thread")
        .join()
        .expect("the main line compiles");
}

/// The budget of π2's circuit before the vectors exist (ignored): π1-rec4's recorded verifier at 128 and 400
/// signatures compiled on a sample stream (the circuit depends on the graph only), its counts and fill reported.
#[test]
#[ignore = "compiles the circuit at 128 and 400 signatures on sample streams"]
fn keccak_rec4_budget() {
    vectors::deep(|| {
        for (name, shape) in [
            ("128", leanvm_rec::REFERENCE),
            ("400", vectors::committed("keccak_rec4").shape),
        ] {
            let recorded = record_verifier_with(
                &shape,
                leanvm_univariate::KECCAK_REC4,
                &leanvm_univariate::contract::SetupRoots::REFERENCE,
            );
            let stream = leanvm_univariate::contract::sample_stream(recorded.stream_len, 0x5eed);
            let iv = recorded.iv(&PROGRAM_IV);
            let c = compiled(&recorded, iv, [0x5a; 32], &stream);
            report(&format!("rec4 at {name} signatures (sample stream)"), "D8t", &c);
        }
    });
}

/// D8t's count (`docs/night/rd8t.md`, ignored): π1-rec4's real proofs at 128 and 400 signatures compiled in rows of 8
/// (`keccak8`) with π1's three claims hashed; the circuit's pulls and pushes checked (`spec::Circuit::check`) and its
/// calls the vector's claims. (D16v's rows of 16, compared here before, are removed: 98.1% and 99.6% of `2^24`.)
#[test]
#[ignore = "compiles the real circuits at 128 and 400 signatures"]
fn d8t_counts() {
    vectors::deep(|| {
        for name in ["keccak128_rec4", "keccak_rec4"] {
            let (v, recorded, stream, _iv) = real(name);
            let inputs = Inputs {
                program_iv: PROGRAM_IV,
                public: v.public,
                stream: &stream,
            };
            let t = std::time::Instant::now();
            let c = pi2_with(&recorded, &inputs, &[0, 1, 2], LOG_WIDTH);
            report(name, "D8t", &c);
            println!("  compiled in {:.1?}", t.elapsed());
            c.finished
                .circuit
                .check(&c.finished.witness, &c.public)
                .expect("the circuit holds");
            let hashes: Vec<[u8; 40]> = v.claims[..3]
                .iter()
                .map(|c| leanvm_rec::statement::claim_hash(c))
                .collect();
            assert_eq!(c.public.claim_hashes, hashes, "{name}: the claims' hashes");
        }
    });
}

/// S32's count (`docs/night/s32gas.md`, ignored): π1-rec4's real proofs (`S32_VECTORS`, default `keccak128_rec4` and
/// `keccak_rec4`) compiled in rows of 32 (`keccak32`: one row a slice) with π1's three claims hashed; the circuit's pulls
/// and pushes checked (`spec::Circuit::check`) and its claim hashes the vector's.
#[test]
#[ignore = "compiles the real circuit in rows of 32"]
fn s32_counts() {
    vectors::deep(|| {
        let names = std::env::var("S32_VECTORS").unwrap_or_else(|_| "keccak128_rec4,keccak_rec4".into());
        for name in names.split(',') {
            let (v, recorded, stream, _iv) = real(name);
            let inputs = Inputs {
                program_iv: PROGRAM_IV,
                public: v.public,
                stream: &stream,
            };
            let t = std::time::Instant::now();
            let c = pi2(&recorded, &inputs, S32_LOG_WIDTH);
            assert_eq!(c.finished.circuit.hashed, [0, 1, 2], "{name}: π1's three claims hashed");
            report(name, "S32", &c);
            println!("  compiled in {:.1?}", t.elapsed());
            c.finished
                .circuit
                .check(&c.finished.witness, &c.public)
                .expect("the circuit holds");
            let hashes: Vec<[u8; 40]> = (0..3)
                .map(|i| leanvm_rec::statement::claim_hash(&v.claims[i]))
                .collect();
            assert_eq!(c.public.claim_hashes, hashes, "{name}: the claim hashes");
        }
    });
}

/// S16's count (`docs/night/s16.md`, ignored): π1-rec4's real proofs (`S16_VECTORS`, default `keccak8_rec4` and
/// `keccak128_rec4`) compiled in rows of 16 (`keccak16`: four rows a slice) with π1's three claims hashed; the circuit's
/// pulls and pushes checked (`spec::Circuit::check`) and its claim hashes the vector's. At 8 signatures it needs `2^24`
/// positions, as D8t: S16 reaches `2^23` only below about 79 permutations.
#[test]
#[ignore = "compiles the real circuit in rows of 16"]
fn s16_counts() {
    vectors::deep(|| {
        let names = std::env::var("S16_VECTORS").unwrap_or_else(|_| "keccak8_rec4,keccak128_rec4".into());
        for name in names.split(',') {
            let (v, recorded, stream, _iv) = real(name);
            let inputs = Inputs {
                program_iv: PROGRAM_IV,
                public: v.public,
                stream: &stream,
            };
            let t = std::time::Instant::now();
            let c = pi2(&recorded, &inputs, S16_LOG_WIDTH);
            assert_eq!(c.finished.circuit.hashed, [0, 1, 2], "{name}: π1's three claims hashed");
            assert_eq!(c.finished.circuit.log_n, 24, "{name}: 2^24 positions in rows of 16");
            report(name, "S16", &c);
            println!("  compiled in {:.1?}", t.elapsed());
            c.finished
                .circuit
                .check(&c.finished.witness, &c.public)
                .expect("the circuit holds");
            let hashes: Vec<[u8; 40]> = (0..3)
                .map(|i| leanvm_rec::statement::claim_hash(&v.claims[i]))
                .collect();
            assert_eq!(c.public.claim_hashes, hashes, "{name}: the claim hashes");
        }
    });
}
