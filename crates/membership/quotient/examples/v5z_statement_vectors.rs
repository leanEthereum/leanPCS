// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! Test vectors for the differential test of membership **v5z** (`docs/membership.md`; the Lean side is `formal/`'s
//! `lake exe membership-differential`, `formal/Proofs/all/Test/MembershipDifferential.lean`): statements and proofs,
//! honest and tampered, with what the Rust verifier makes of them.
//!
//! `cargo run --release -p quotient --example v5z_statement_vectors -- OUT [--index] [--full]`; with `--plain`, the
//! `R` lines of the plain variant v5p instead ([`Variant::Plain`], for `formal/`'s `lake exe plain-differential`):
//! random streams at `2^13` to `2^24` rows (v5p takes `2^14` to `2^23`), an honest plain proof on `small14` and its
//! stream with each scalar changed.
//!
//! - `R log_rows index_root index_ood msg LEN s_1 .. s_LEN VERDICT`: the reduction alone
//!   ([`v5z::verifier::verify`]) on a raw stream, `VERDICT` = `REJECT` or `ACCEPT wroot wood troot tood CLAIM CLAIM
//!   CLAIM` (the witness, wiring and copy claims, `CLAIM` = `npoints p_1 .. value`). Random 11-scalar streams (and a
//!   few of other lengths, or with a root's first scalar whose `c2` is nonzero) at `2^12` to `2^23` rows (v5z takes
//!   `2^14` to `2^22`), and the honest proofs' streams.
//! - `P`: whole proofs (`R`'s head, then the three openings, witness / wiring / copy, then `ACCEPT` or `REJECT`, the
//!   Rust verifier's verdict on them): the honest proof on `small14` and its tampered variants (each asserted
//!   rejected); with `--full`, also on the membership circuit.
//! - `I name log_rows used_rows n_inputs index_root index_ood`: v5z's index commitment of a circuit.
//! - `K name variant terms resolved doubles unseeded double_poles`: [`half::peel`]'s counts, [`half::seeded`] and
//!   [`half::double_poles`] on the wiring `padded` ([`half::padded_sigma`]) or `plain` (the circuit's own `σ`).
//! - `Q name ninputs inputbytes.. seed key LEN stream.. OPENING OPENING OPENING`: the honest prover: its input bits
//!   as bytes, the seed given to [`prove_with_seed_insecure`], the key [`Randomness::derive_insecure`] makes of
//!   it, the reduction's stream it sends, and the three openings [`open`] makes (witness / wiring / copy) in `P`'s
//!   form, which the Lean prover must reproduce exactly.
//! - `C key stream count w_1 .. w_count`: [`layout::random_fill`]`(key, stream)`'s first `count` words.
//! - `F log_rows index_root index_ood INPUT VERDICT`: the PIOP contract's function (`crates/membership/evm`'s
//!   `v5z::contract`, which its tests check equal to this) on the input `claim ‖ transcript` (hex), `VERDICT` =
//!   `REJECT` or `ACCEPT statement`: the input of 322 bytes, the claim's lengths `32, 40`, the statement and proof
//!   it holds ([`frame_verdict`]: the `piop_key` empty), [`verify`], then `pcs_statement` of the three claims. The
//!   random streams' inputs (a random PIOP address), with a header, a key, a length broken; the honest proofs'.
//!
//! Circuits: `small14` (320 inputs, some rows of XORs and χ gates, `msg = x`, `2^14` rows), `toy` (one node,
//! `msg = h40("membership-node", x ‖ x)`, `2^17` rows), `membership` (`2^22` rows; `I`, `K` with `--index` or `--full`;
//! `Q`, `R`, `P` with `--full`).
//!
//! An opening (`OPENING`: `NBYTES bytes`) is leanPCS's (leanVM `10a632c8`, `pcs_claim::lean_pcs`): its bytes, in
//! hex, as `lean_pcs_verifier::verify` reads them (scalars from the front, Merkle openings from the back).
//!
//! Tokens are separated by spaces: a hash (the message, a leanPCS root) is its 40 bytes in hex, an element of `E`
//! its three limbs `c0:c1:c2` in hex, a word of `K` 16 hex digits.

use std::fmt::Write as _;

use pcs_claim::{element_bytes, element_of};
use primitives::field::{F64, F192};
use quotient::circuit::{Builder, Circuit, Gates, Src, input_bits, membership, membership_inputs, public_words};
use quotient::half;
use quotient::opening::{Claim, Commitment};
use quotient::statement::{DEPTH, NODE_TAG, Secret, Statement, key_of, pair};
use quotient::transcript::{Proof, halves_root, root_halves};
use quotient::v5z::Variant;
use quotient::v5z::circuit::HalfCircuit;
use quotient::v5z::index::Index;
use quotient::v5z::layout::{self, STREAM_PADDING, STREAM_T, STREAM_W};
use quotient::v5z::prover::{Randomness, prove_plain, prove_with_seed_insecure};
use quotient::v5z::verifier::{open, stream, verify, verify_with};
use rand::{RngCore as _, SeedableRng as _, rngs::StdRng};
fn hex_hash(h: &[u8]) -> String {
    h.iter().map(|b| format!("{b:02x}")).collect()
}

fn hex_e(x: F192) -> String {
    format!("{:016x}:{:016x}:{:016x}", x.c0, x.c1, x.c2)
}

fn random_e(rng: &mut StdRng) -> F192 {
    F192::new(rng.next_u64(), rng.next_u64(), rng.next_u64())
}

fn random_hash<const N: usize>(rng: &mut StdRng) -> [u8; N] {
    std::array::from_fn(|_| rng.next_u64() as u8)
}

fn claim_tokens(out: &mut String, claim: &Claim) {
    write!(out, " {}", claim.point.len()).unwrap();
    for &x in &claim.point {
        write!(out, " {}", hex_e(x)).unwrap();
    }
    write!(out, " {}", hex_e(claim.value)).unwrap();
}

fn head(out: &mut String, tag: &str, log_rows: usize, index: &Commitment, statement: &Statement, stream: &[F192]) {
    write!(
        out,
        "{tag} {log_rows} {} {} {} {}",
        hex_hash(&index.root),
        hex_e(index.ood),
        hex_hash(&statement.msg),
        stream.len()
    )
    .unwrap();
    for &x in stream {
        write!(out, " {}", hex_e(x)).unwrap();
    }
}

/// An `R` line: the reduction's verdict on a stream.
fn reduction_line(
    variant: Variant,
    log_rows: usize,
    index: &Commitment,
    statement: &Statement,
    stream: &[F192],
) -> String {
    let mut out = String::new();
    head(&mut out, "R", log_rows, index, statement, stream);
    let proof = Proof {
        stream: stream.to_vec(),
    };
    match verify_with(variant, index, statement, &proof, log_rows) {
        Ok((commitments, claims)) => {
            out.push_str(" ACCEPT");
            for c in [commitments.witness, commitments.table] {
                write!(out, " {} {}", hex_hash(&c.root), hex_e(c.ood)).unwrap();
            }
            for claim in [&claims.witness, &claims.wiring, &claims.copy] {
                claim_tokens(&mut out, claim);
            }
        }
        Err(_) => out.push_str(" REJECT"),
    }
    out
}

/// The PIOP contract's input of a statement and a proof's stream (`evm::v5z::input`): the resolved claim, then the
/// stream as sent (a root's 40 bytes, a scalar's 24); `None` for a stream of another length or a root's first scalar
/// past 128 bits.
fn frame_input(statement: &Statement, stream: &[F192]) -> Option<Vec<u8>> {
    if stream.len() != stream::LEN {
        return None;
    }
    let mut data = statement.resolved_claim().to_vec();
    let mut j = 0;
    while j < stream::LEN {
        if [stream::WITNESS_ROOT, stream::TABLE_ROOT].contains(&j) {
            data.extend(halves_root(&[stream[j], stream[j + 1]]).ok()?);
            j += 2;
        } else {
            data.extend(element_bytes(stream[j]));
            j += 1;
        }
    }
    Some(data)
}

/// The PIOP contract's function (`evm::v5z`'s `parse`, the entry's checks, [`verify`], `pcs_statement`): the
/// statement it returns, or `None` where it reverts. The transcript from byte 74: `W`'s root and answer, `T`'s, then
/// the five revealed values.
fn frame_verdict(log_rows: usize, index: &Commitment, input: &[u8]) -> Option<[u8; 40]> {
    if input.len() != 322 || input[..2] != [32, 40] {
        return None;
    }
    let scalar = |at: usize| element_of(input[at..at + 24].try_into().unwrap());
    let mut stream = Vec::new();
    for at in [74, 138] {
        stream.extend(root_halves(input[at..at + 40].try_into().unwrap()));
        stream.push(scalar(at + 40));
    }
    stream.extend((0..5).map(|i| scalar(202 + 24 * i)));
    let statement = Statement {
        piop: input[2..34].try_into().unwrap(),
        msg: input[34..74].try_into().unwrap(),
    };
    let (commitments, claims) = verify(index, &statement, &Proof { stream }, log_rows).ok()?;
    Some(pcs_claim::lean_pcs::pcs_statement(
        &claims.pcs_claims(index, &commitments),
    ))
}

/// An `F` line.
fn frame_line(log_rows: usize, index: &Commitment, input: &[u8]) -> String {
    let verdict = match frame_verdict(log_rows, index, input) {
        Some(statement) => format!("ACCEPT {}", hex_hash(&statement)),
        None => "REJECT".into(),
    };
    format!(
        "F {log_rows} {} {} {} {verdict}",
        hex_hash(&index.root),
        hex_e(index.ood),
        hex_hash(input)
    )
}

/// `F` lines of a statement and a stream: its input, and with its header, its key or its length broken.
fn frame_lines(lines: &mut Vec<String>, log_rows: usize, index: &Commitment, statement: &Statement, stream: &[F192]) {
    let Some(input) = frame_input(statement, stream) else {
        return;
    };
    lines.push(frame_line(log_rows, index, &input));
    let mut broken = input.clone();
    broken[0] = 33;
    lines.push(frame_line(log_rows, index, &broken));
    let mut broken = input.clone();
    broken[25] ^= 1;
    lines.push(frame_line(log_rows, index, &broken));
    lines.push(frame_line(log_rows, index, &input[..input.len() - 1]));
}

/// An opening's tokens: its length, then its bytes (leanPCS's) in hex.
fn opening_tokens(out: &mut String, opening: &[u8]) {
    write!(out, " {} {}", opening.len(), hex_hash(opening)).unwrap();
}

/// A whole proof: the reduction's stream and the three openings.
#[derive(Clone)]
struct Whole {
    log_rows: usize,
    index: Commitment,
    statement: Statement,
    stream: Vec<F192>,
    openings: [Vec<u8>; 3],
}

impl Whole {
    /// The Rust verifier: the reduction, then the three openings.
    fn accepts(&self) -> bool {
        let proof = Proof {
            stream: self.stream.clone(),
        };
        let Ok((commitments, claims)) = verify(&self.index, &self.statement, &proof, self.log_rows) else {
            return false;
        };
        claims
            .pcs_claims(&self.index, &commitments)
            .iter()
            .zip(&self.openings)
            .all(|(claim, opening)| pcs_claim::lean_pcs::verify_claim(claim, opening).is_ok())
    }

    fn line(&self) -> String {
        let mut out = String::new();
        head(&mut out, "P", self.log_rows, &self.index, &self.statement, &self.stream);
        for opening in &self.openings {
            opening_tokens(&mut out, opening);
        }
        out.push_str(if self.accepts() { " ACCEPT" } else { " REJECT" });
        out
    }
}

/// The tampered variants of an honest proof, each named.
fn tampered(honest: &Whole) -> Vec<(&'static str, Whole)> {
    let mut cases: Vec<(&'static str, Whole)> = Vec::new();
    let mut add = |name, f: &dyn Fn(&mut Whole)| {
        let mut w = honest.clone();
        f(&mut w);
        cases.push((name, w));
    };
    add("value", &|w| w.stream[stream::ROW_VALUES] += F192::ONE);
    add("next", &|w| w.stream[stream::NEXT] += F192::Y);
    add("table ood", &|w| w.stream[stream::TABLE_OOD] += F192::ONE);
    add("witness root", &|w| w.stream[stream::WITNESS_ROOT].c0 ^= 1);
    add("witness ood", &|w| w.stream[stream::WITNESS_OOD].c1 ^= 1);
    add("root's first scalar past 128 bits", &|w| {
        w.stream[stream::TABLE_ROOT].c2 = 1
    });
    add("statement", &|w| w.statement.msg[3] ^= 0x10);
    add("index root", &|w| w.index.root[39] ^= 1);
    add("index ood", &|w| w.index.ood += F192::ONE);
    add("opening's first byte", &|w| w.openings[0][0] ^= 1 << 7);
    add("opening's middle byte", &|w| {
        let at = w.openings[1].len() / 2;
        w.openings[1][at] ^= 1
    });
    add("opening's last byte", &|w| *w.openings[2].last_mut().unwrap() ^= 0x10);
    add("opening truncated", &|w| {
        w.openings[1].pop();
    });
    add("opening extended", &|w| w.openings[2].push(0));
    add("openings swapped", &|w| w.openings.swap(0, 2));
    cases
}

/// A small circuit with the membership statement's shape: 320 input bits `x`, some rows of XORs and χ gates, and the
/// inputs as the public value, `msg = x`; `2^14` rows (v5z's fewest).
fn small14() -> Circuit {
    let mut b = Builder::new();
    let x: Vec<Src> = (0..320).map(|_| b.input()).collect();
    let mut acc = x[0];
    for (i, &bit) in x.iter().enumerate().skip(1) {
        acc = if i % 3 == 0 {
            b.chi(acc, bit, x[(i * 7) % 320])
        } else {
            b.xor(acc, bit)
        };
    }
    let _ = b.not(acc);
    b.finish(14, &public_words(&x))
}

/// A circuit of one node of the tree, `msg = pair(x, x) = h40("membership-node", x ‖ x)`, `x` 40 bytes (as
/// `v5z/tests.rs`'s `toy`).
fn toy() -> Circuit {
    let mut b = Builder::new();
    let x: Vec<Src> = (0..320).map(|_| b.input()).collect();
    let digest = b.h40(NODE_TAG, &[&x[..], &x[..]].concat());
    b.finish(17, &public_words(&digest))
}

/// An `I` line: a circuit's size, its inputs and v5z's index commitment, which the Lean builder must reproduce.
fn index_line(name: &str, circuit: &Circuit, commitment: &Commitment) -> String {
    format!(
        "I {name} {} {} {} {} {}",
        circuit.log_rows,
        circuit.used_rows,
        circuit.inputs.len(),
        hex_hash(&commitment.root),
        hex_e(commitment.ood)
    )
}

/// `K` lines: the pole condition's counts on a circuit's wiring, padded (v5z's) and plain.
fn peel_lines(lines: &mut Vec<String>, name: &str, circuit: &Circuit) {
    for (variant, sigma) in [
        ("padded", half::padded_sigma(circuit)),
        ("plain", circuit.sigma.clone()),
    ] {
        let p = half::peel(&sigma);
        let line = format!(
            "K {name} {variant} {} {} {} {} {}",
            p.terms,
            p.resolved,
            p.at_double_poles,
            half::seeded(&sigma),
            half::double_poles(&sigma)
        );
        println!("{line}");
        lines.push(line);
    }
}

/// A `Q` line: the honest prover's inputs (the circuit by name, its input bits as bytes, the seed, the key derived
/// from it) and the reduction's stream it sends, which the Lean prover must reproduce.
fn prover_line(
    name: &str,
    inputs: &[bool],
    seed: &[u8; 32],
    randomness: &Randomness,
    stream: &[F192],
    openings: &[Vec<u8>; 3],
) -> String {
    let mut out = format!("Q {name} {}", inputs.len());
    for byte in inputs.chunks(8) {
        let value = byte
            .iter()
            .enumerate()
            .fold(0u8, |acc, (i, &bit)| acc | (bit as u8) << i);
        write!(out, " {value:02x}").unwrap();
    }
    write!(
        out,
        " {} {} {}",
        hex_hash(seed),
        hex_hash(randomness.key()),
        stream.len()
    )
    .unwrap();
    for &x in stream {
        write!(out, " {}", hex_e(x)).unwrap();
    }
    for opening in openings {
        opening_tokens(&mut out, opening);
    }
    out
}

/// A circuit as v5z proves it: the circuit, its half form, its index and the index's commitment.
struct Setup {
    circuit: Circuit,
    half: HalfCircuit,
    index: Index,
    commitment: Commitment,
}

impl Setup {
    fn of(circuit: Circuit) -> Self {
        let half = HalfCircuit::of(&circuit);
        let index = Index::new(&half);
        let commitment = index.commitment();
        Self {
            circuit,
            half,
            index,
            commitment,
        }
    }
}

/// The honest prover's `Q` line (its stream and openings) and the reduction's `R` line on its stream; with `whole`,
/// the `P` lines (honest and tampered) too.
fn proofs(
    lines: &mut Vec<String>,
    rng: &mut StdRng,
    name: &str,
    s: &Setup,
    cases: &[(Statement, Vec<bool>)],
    whole: bool,
) {
    for (statement, inputs) in cases {
        let cells = s.circuit.cells(inputs);
        let seed: [u8; 32] = random_hash(rng);
        let randomness = Randomness::derive_insecure(&seed, &s.half, &s.commitment, statement, &cells);
        let proved = prove_with_seed_insecure(&s.half, &s.index, &s.commitment, statement, &cells, &seed);
        let stream = proved.proof.stream.clone();
        let openings = open(proved.tables, &proved.claims, &s.index);
        let claims = proved.claims.pcs_claims(&s.commitment, &proved.commitments);
        for (claim, opening) in claims.iter().zip(&openings.0) {
            pcs_claim::lean_pcs::verify_claim(claim, opening).expect("the opening holds");
        }
        let openings = openings.0;
        lines.push(prover_line(name, inputs, &seed, &randomness, &stream, &openings));
        lines.push(reduction_line(
            Variant::Zk,
            s.circuit.log_rows,
            &s.commitment,
            statement,
            &stream,
        ));
        assert!(
            lines.last().unwrap().contains(" ACCEPT "),
            "the honest reduction is accepted"
        );
        frame_lines(lines, s.circuit.log_rows, &s.commitment, statement, &stream);
        assert!(
            lines.iter().rev().nth(3).unwrap().contains(" ACCEPT "),
            "the honest frame is accepted"
        );
        if !whole {
            continue;
        }
        let honest = Whole {
            log_rows: s.circuit.log_rows,
            index: s.commitment,
            statement: *statement,
            stream,
            openings,
        };
        assert!(honest.accepts(), "the honest proof is accepted");
        lines.push(honest.line());
        for (case, w) in tampered(&honest) {
            assert!(!w.accepts(), "the tampered proof ({case}) is rejected");
            lines.push(w.line());
        }
    }
}

/// `C` lines: ChaCha12's words for a key and a stream.
fn chacha_lines(lines: &mut Vec<String>, rng: &mut StdRng) {
    let key: [u8; 32] = random_hash(rng);
    let streams = [
        STREAM_W,
        STREAM_W + 1,
        STREAM_W + 2,
        STREAM_W + 63,
        STREAM_T,
        STREAM_T + (5 << 24) + 3,
        STREAM_T + (63 << 24) + 1,
        STREAM_PADDING,
        0,
        rng.next_u64(),
    ];
    for (i, &stream) in streams.iter().enumerate() {
        for count in [1usize, 7, 16, 100, 1000] {
            // One key for the first eight streams, a fresh key a line for the last two.
            let key = if i < 8 { key } else { random_hash(rng) };
            let mut words = vec![F64::ZERO; count];
            layout::random_fill(&key, stream, &mut words);
            let mut out = format!("C {} {stream:016x} {count}", hex_hash(&key));
            for w in &words {
                write!(out, " {:016x}", w.0).unwrap();
            }
            lines.push(out);
        }
    }
}

/// The plain variant's `R` lines: random streams at every size v5p takes and the two around them, an honest plain proof
/// on `small14`, and its stream with each scalar changed.
fn plain_lines() -> Vec<String> {
    let mut rng = StdRng::seed_from_u64(0x7635_7031);
    let mut lines = Vec::new();
    for log_rows in [13, 14, 15, 17, 20, 22, 23, 24] {
        for case in 0..6 {
            let index = Commitment {
                root: random_hash(&mut rng),
                ood: random_e(&mut rng),
            };
            let statement = Statement {
                msg: random_hash(&mut rng),
                piop: [0; 32],
            };
            let l = stream::LEN;
            let len = [l, l, l, l, l - 1, l + 1][case];
            let mut stream: Vec<F192> = (0..len).map(|_| random_e(&mut rng)).collect();
            // A root's first scalar holds 128 bits (its `c2` zero), but in one case.
            if case != 3 {
                stream[stream::WITNESS_ROOT].c2 = 0;
                stream[stream::TABLE_ROOT].c2 = 0;
            }
            lines.push(reduction_line(Variant::Plain, log_rows, &index, &statement, &stream));
        }
    }
    let small = Setup::of(small14());
    let x: [u8; 40] = random_hash(&mut rng);
    let statement = Statement { msg: x, piop: [0; 32] };
    let cells = small.circuit.cells(&input_bits(&x));
    let proved = prove_plain(&small.half, &small.index, &small.commitment, &statement, cells);
    let stream = proved.proof.stream;
    let honest = reduction_line(
        Variant::Plain,
        small.half.log_rows,
        &small.commitment,
        &statement,
        &stream,
    );
    assert!(honest.contains(" ACCEPT "), "the honest plain proof is accepted");
    lines.push(honest);
    for at in 0..stream.len() {
        let mut changed = stream.clone();
        changed[at] += F192::ONE;
        lines.push(reduction_line(
            Variant::Plain,
            small.half.log_rows,
            &small.commitment,
            &statement,
            &changed,
        ));
    }
    lines
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let out = args.get(1).cloned().unwrap_or_else(|| "v5z-vectors.txt".into());
    if args.iter().any(|a| a == "--plain") {
        let lines = plain_lines();
        std::fs::write(&out, lines.join("\n") + "\n").expect("the vectors are written");
        println!("{} plain vectors written to {out}", lines.len());
        return;
    }
    let full = args.iter().any(|a| a == "--full");
    let with_index = full || args.iter().any(|a| a == "--index");
    let mut rng = StdRng::seed_from_u64(0x5A5_7E5);
    let mut lines = Vec::new();

    // The reduction on random streams, at sizes v5z takes (`2^14` to `2^22` rows) and two it does not.
    for (log_rows, count) in [(13usize, 10), (14, 20), (17, 40), (20, 20), (22, 40), (23, 10)] {
        for case in 0..count {
            let index = Commitment {
                root: random_hash::<40>(&mut rng),
                ood: random_e(&mut rng),
            };
            let statement = Statement {
                msg: random_hash(&mut rng),
                piop: [0; 32],
            };
            let mut stream: Vec<F192> = (0..stream::LEN).map(|_| random_e(&mut rng)).collect();
            for root in [stream::WITNESS_ROOT, stream::TABLE_ROOT] {
                stream[root].c2 = 0;
            }
            match case % 10 {
                3 => stream[stream::WITNESS_ROOT].c2 = 5,
                6 => stream[stream::TABLE_ROOT].c2 = 1,
                7 => {
                    stream.pop();
                }
                8 => stream.push(random_e(&mut rng)),
                9 => stream.truncate(3),
                _ => {}
            }
            lines.push(reduction_line(Variant::Zk, log_rows, &index, &statement, &stream));
            // The PIOP contract's function on the same proof, for a random PIOP contract.
            let framed = Statement {
                piop: key_of(random_hash(&mut rng)),
                ..statement
            };
            frame_lines(&mut lines, log_rows, &index, &framed, &stream);
        }
    }

    // `small14`: whole proofs, its index, its wiring's counts.
    let small = Setup::of(small14());
    let cases: Vec<(Statement, Vec<bool>)> = (0..2)
        .map(|_| {
            let x = random_hash(&mut rng);
            (Statement { msg: x, piop: [0; 32] }, input_bits(&x))
        })
        .collect();
    proofs(&mut lines, &mut rng, "small14", &small, &cases, true);
    lines.push(index_line("small14", &small.circuit, &small.commitment));
    peel_lines(&mut lines, "small14", &small.circuit);

    // `toy`: its index, its wiring's counts, one honest prover.
    let toy = Setup::of(toy());
    lines.push(index_line("toy", &toy.circuit, &toy.commitment));
    peel_lines(&mut lines, "toy", &toy.circuit);
    let x = random_hash(&mut rng);
    let statement = Statement {
        msg: pair(&x, &x),
        piop: [0; 32],
    };
    proofs(&mut lines, &mut rng, "toy", &toy, &[(statement, input_bits(&x))], false);

    // ChaCha12's streams.
    chacha_lines(&mut lines, &mut rng);

    // The membership circuit.
    if with_index {
        let start = std::time::Instant::now();
        let member = Setup::of(membership());
        println!("membership index: {:.1} s", start.elapsed().as_secs_f64());
        lines.push(index_line("membership", &member.circuit, &member.commitment));
        peel_lines(&mut lines, "membership", &member.circuit);
        if full {
            let secret = Secret {
                x: random_hash(&mut rng),
                siblings: std::array::from_fn::<_, DEPTH, _>(|_| random_hash(&mut rng)),
                directions: rng.next_u64() as u32,
            };
            let start = std::time::Instant::now();
            proofs(
                &mut lines,
                &mut rng,
                "membership",
                &member,
                &[(secret.statement(), membership_inputs(&secret))],
                true,
            );
            println!("membership proofs: {:.1} s", start.elapsed().as_secs_f64());
        }
    }

    std::fs::write(&out, lines.join("\n") + "\n").expect("the vectors are written");
    println!("{} vectors written to {out}", lines.len());
}
