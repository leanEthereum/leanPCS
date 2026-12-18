// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! Test vectors for the differential test of membership **v5z** (`docs/membership/V5Z.md`; the Lean side in
//! `formal/Statement5`): statements and proofs, honest and tampered, with what the Rust verifier makes of them, as
//! the earlier membership protocol's generator (`examples/statement_vectors.rs`, removed) wrote them.
//!
//! `cargo run --release -p quotient --example v5z_statement_vectors -- OUT [--index] [--full]`
//!
//! - `R log_rows index_root index_ood y root LEN s_1 .. s_LEN VERDICT`: the reduction alone
//!   ([`v5z::verifier::verify`]) on a raw stream, `VERDICT` = `REJECT` or `ACCEPT wroot wood troot tood CLAIM CLAIM
//!   CLAIM` (the witness, wiring and copy claims, `CLAIM` = `npoints p_1 .. value`). Random 12-scalar streams (and a
//!   few of other lengths, or with a root half whose `c2` is nonzero) at `2^12` to `2^23` rows (v5z takes `2^13` to
//!   `2^22`), and the honest proofs' streams.
//! - `P`: whole proofs (`R`'s head, then the three openings in raw form, witness / wiring / copy, then `ACCEPT` or
//!   `REJECT`, the Rust verifier's verdict on that raw form): the honest proof on `small13` and its tampered variants
//!   (each asserted rejected); with `--full`, also on the membership circuit.
//! - `I name log_rows used_rows n_inputs index_root index_ood`: v5z's index commitment of a circuit.
//! - `K name variant terms resolved doubles unseeded double_poles`: [`half::peel`]'s counts, [`half::seeded`] and
//!   [`half::double_poles`] on the wiring `padded` ([`half::padded_sigma`]) or `plain` (the circuit's own `σ`).
//! - `Q name ninputs inputbytes.. seed key LEN stream.. OPENING OPENING OPENING`: the honest prover: its input bits
//!   as bytes, the seed given to [`prove_with_seed`], the key [`Randomness::derive`] makes of it, the reduction's
//!   stream it sends, and the three openings [`open`] makes (witness / wiring / copy) in `P`'s raw form, which the
//!   Lean prover must reproduce exactly.
//! - `C key stream count w_1 .. w_count`: [`layout::random_fill`]`(key, stream)`'s first `count` words.
//!
//! Circuits: `small13` (256 inputs, some rows of XORs and χ gates, `y = root = x`, `2^13` rows), `toy` (one
//! Keccak-256, `root = H(x ‖ x)`, `2^17` rows), `membership` (`2^22` rows; `I`, `K` with `--index` or `--full`;
//! `Q`, `R`, `P` with `--full`).
//!
//! An opening's raw form (`OPENING`: `LEN scalars.. NPATHS (NWORDS words.. NSIBLINGS siblings..)..`) is the WHIR
//! stream (the root's two halves first) and every query's own Merkle path in the order the verifier reads them, the
//! pruned batches expanded ([`pcs_claim::verify_claim_paths`]): the form the Lean prover (`proveClaimWith`) makes.
//! The wire form (`PrunedMerklePaths::prune`, the rows of the distinct queried positions, sorted, and the siblings no
//! queried path rebuilds) is a function of it and of the positions, which the stream fixes: equal raw forms are equal
//! wire forms.
//!
//! Tokens are separated by spaces: a hash is 64 hex digits (its bytes in order), an element of `E` its three limbs
//! `c0:c1:c2` in hex, a word of `K` 16 hex digits.

use std::fmt::Write as _;

use fiat_shamir::merkle::Hash;
use primitives::field::{F64, F192};
use primitives::test_rng::Rng;
use quotient::circuit::{Builder, Circuit, Src, membership, membership_inputs, public_words};
use quotient::half;
use quotient::opening::{Claim, Commitment, PcsClaim, wire_proof};
use quotient::statement::{DEPTH, Secret, Statement, pair};
use quotient::transcript::Proof;
use quotient::v5z::circuit::HalfCircuit;
use quotient::v5z::index::Index;
use quotient::v5z::layout::{self, STREAM_PADDING, STREAM_T, STREAM_W};
use quotient::v5z::prover::{Randomness, prove_with_seed};
use quotient::v5z::verifier::{open, stream, verify};
use verifier::{MerkleOpenings, MerklePath};

fn hex_hash(h: &Hash) -> String {
    h.iter().map(|b| format!("{b:02x}")).collect()
}

fn hex_e(x: F192) -> String {
    format!("{:016x}:{:016x}:{:016x}", x.c0, x.c1, x.c2)
}

fn hex_ve(x: verifier::E) -> String {
    format!("{:016x}:{:016x}:{:016x}", x.c0, x.c1, x.c2)
}

fn random_e(rng: &mut Rng) -> F192 {
    F192::new(rng.next_u64(), rng.next_u64(), rng.next_u64())
}

fn random_hash(rng: &mut Rng) -> Hash {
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
        "{tag} {log_rows} {} {} {} {} {}",
        hex_hash(&index.root),
        hex_e(index.ood),
        hex_hash(&statement.y),
        hex_hash(&statement.root),
        stream.len()
    )
    .unwrap();
    for &x in stream {
        write!(out, " {}", hex_e(x)).unwrap();
    }
}

/// An `R` line: the reduction's verdict on a stream.
fn reduction_line(log_rows: usize, index: &Commitment, statement: &Statement, stream: &[F192]) -> String {
    let mut out = String::new();
    head(&mut out, "R", log_rows, index, statement, stream);
    let proof = Proof {
        stream: stream.to_vec(),
    };
    match verify(index, statement, &proof, log_rows) {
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

/// An opening in its raw form: the WHIR stream and every query's path.
#[derive(Clone)]
struct RawOpening {
    stream: Vec<verifier::E>,
    paths: Vec<MerklePath>,
}

impl RawOpening {
    fn proof(&self) -> verifier::Proof {
        let mut bytes = Vec::new();
        for path in &self.paths {
            for word in &path.leaf {
                bytes.extend_from_slice(&word.to_bytes());
            }
            for sibling in &path.siblings {
                bytes.extend_from_slice(sibling);
            }
        }
        verifier::Proof {
            stream: self.stream.clone(),
            merkle_openings: MerkleOpenings::Raw(bytes),
        }
    }

    fn tokens(&self, out: &mut String) {
        write!(out, " {}", self.stream.len()).unwrap();
        for &x in &self.stream {
            write!(out, " {}", hex_ve(x)).unwrap();
        }
        write!(out, " {}", self.paths.len()).unwrap();
        for path in &self.paths {
            write!(out, " {}", path.leaf.len()).unwrap();
            for word in &path.leaf {
                write!(out, " {:016x}", word.0).unwrap();
            }
            write!(out, " {}", path.siblings.len()).unwrap();
            for sibling in &path.siblings {
                write!(out, " {}", hex_hash(sibling)).unwrap();
            }
        }
    }
}

/// The raw form of an honest (pruned) opening: the paths the Rust verifier expands it into.
fn raw(claim: &PcsClaim, proof: &fiat_shamir::transcript::Proof) -> RawOpening {
    let wired = wire_proof(proof);
    let raw = RawOpening {
        paths: pcs_claim::verify_claim_paths(claim, &wired).expect("the opening holds"),
        stream: wired.stream,
    };
    pcs_claim::verify_claim(claim, &raw.proof()).expect("its raw form holds");
    raw
}

/// A whole proof: the reduction's stream and the three openings in raw form.
#[derive(Clone)]
struct Whole {
    log_rows: usize,
    index: Commitment,
    statement: Statement,
    stream: Vec<F192>,
    openings: [RawOpening; 3],
}

impl Whole {
    /// The Rust verifier on the raw form: the reduction, then the three openings.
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
            .all(|(claim, raw)| pcs_claim::verify_claim(claim, &raw.proof()).is_ok())
    }

    fn line(&self) -> String {
        let mut out = String::new();
        head(&mut out, "P", self.log_rows, &self.index, &self.statement, &self.stream);
        for opening in &self.openings {
            opening.tokens(&mut out);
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
    add("root not two halves", &|w| w.stream[stream::TABLE_ROOT].c2 = 1);
    add("statement", &|w| w.statement.root[3] ^= 0x10);
    add("index root", &|w| w.index.root[0] ^= 1);
    add("index ood", &|w| w.index.ood += F192::ONE);
    add("whir scalar", &|w| w.openings[0].stream[5].c1 ^= 1 << 7);
    add("whir trailing scalar", &|w| {
        w.openings[2].stream.push(verifier::E::new(0, 0, 0))
    });
    add("whir truncated", &|w| {
        w.openings[1].stream.pop();
    });
    add("leaf word", &|w| w.openings[2].paths[3].leaf[7].0 ^= 1 << 40);
    add("sibling", &|w| w.openings[1].paths[0].siblings[2][5] ^= 0x01);
    add("missing path", &|w| {
        w.openings[0].paths.pop();
    });
    add("extra path", &|w| {
        let p = w.openings[2].paths[0].clone();
        w.openings[2].paths.push(p)
    });
    add("short leaf", &|w| {
        w.openings[0].paths[1].leaf.pop();
    });
    cases
}

/// A small circuit with the membership statement's shape: 256 input bits, some rows of XORs and χ gates, and the
/// inputs as both public values, `y = root = x`; `2^13` rows (v5z's fewest).
fn small13() -> Circuit {
    let mut b = Builder::new();
    let x: Vec<Src> = (0..256).map(|_| b.input()).collect();
    let mut acc = x[0];
    for (i, &bit) in x.iter().enumerate().skip(1) {
        acc = if i % 3 == 0 {
            b.chi(acc, bit, x[(i * 7) % 256])
        } else {
            b.xor(acc, bit)
        };
    }
    let _ = b.not(acc);
    b.finish(13, &public_words(&x, &x))
}

/// A circuit of one Keccak-256 of a 64-byte block, `root = H(x ‖ x)` (as `v5z/tests.rs`'s `toy`).
fn toy() -> Circuit {
    let mut b = Builder::new();
    let x: Vec<Src> = (0..256).map(|_| b.input()).collect();
    let digest = b.keccak256_64(&[&x[..], &x[..]].concat());
    b.finish(17, &public_words(&x, &digest))
}

fn bits(x: &Hash) -> Vec<bool> {
    (0..256).map(|i| (x[i / 8] >> (i % 8)) & 1 == 1).collect()
}

/// An `I` line: a circuit's size, its inputs and v5z's index commitment, which the Lean builder must reproduce.
fn index_line(name: &str, circuit: &Circuit, commitment: &Commitment) -> String {
    format!(
        "I {name} {} {} {} {} {}",
        circuit.log_rows,
        circuit.used_rows,
        circuit.n_inputs(),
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
    seed: &Hash,
    randomness: &Randomness,
    stream: &[F192],
    openings: &[RawOpening; 3],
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
        opening.tokens(&mut out);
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
        let commitment = Commitment::of(index.commit());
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
    rng: &mut Rng,
    name: &str,
    s: &Setup,
    cases: &[(Statement, Vec<bool>)],
    whole: bool,
) {
    for (statement, inputs) in cases {
        let cells = s.circuit.cells(inputs);
        let seed = random_hash(rng);
        let randomness = Randomness::derive(&seed, &s.half, &s.commitment, statement, &cells);
        let proved = prove_with_seed(&s.half, &s.index, &s.commitment, statement, &cells, &seed);
        let stream = proved.proof.stream.clone();
        let openings = open(proved.tables, &proved.claims, &s.index);
        let claims = proved.claims.pcs_claims(&s.commitment, &proved.commitments);
        let openings: [RawOpening; 3] = std::array::from_fn(|i| raw(&claims[i], &openings.0[i]));
        lines.push(prover_line(name, inputs, &seed, &randomness, &stream, &openings));
        lines.push(reduction_line(s.circuit.log_rows, &s.commitment, statement, &stream));
        assert!(
            lines.last().unwrap().contains(" ACCEPT "),
            "the honest reduction is accepted"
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
fn chacha_lines(lines: &mut Vec<String>, rng: &mut Rng) {
    let key = random_hash(rng);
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

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let out = args.get(1).cloned().unwrap_or_else(|| "v5z-vectors.txt".into());
    let full = args.iter().any(|a| a == "--full");
    let with_index = full || args.iter().any(|a| a == "--index");
    let mut rng = Rng::new(0x5A5_7E5);
    let mut lines = Vec::new();

    // The reduction on random streams, at sizes v5z takes (`2^13` to `2^22` rows) and two it does not.
    for (log_rows, count) in [(12usize, 10), (13, 20), (17, 40), (20, 20), (22, 40), (23, 10)] {
        for case in 0..count {
            let index = Commitment {
                root: random_hash(&mut rng),
                ood: random_e(&mut rng),
            };
            let statement = Statement {
                y: random_hash(&mut rng),
                root: random_hash(&mut rng),
            };
            let mut stream: Vec<F192> = (0..stream::LEN).map(|_| random_e(&mut rng)).collect();
            for root in [stream::WITNESS_ROOT, stream::TABLE_ROOT] {
                stream[root].c2 = 0;
                stream[root + 1].c2 = 0;
            }
            match case % 10 {
                3 => stream[stream::WITNESS_ROOT + 1].c2 = 5,
                6 => stream[stream::TABLE_ROOT + 1].c2 = 1,
                7 => {
                    stream.pop();
                }
                8 => stream.push(random_e(&mut rng)),
                9 => stream.truncate(3),
                _ => {}
            }
            lines.push(reduction_line(log_rows, &index, &statement, &stream));
        }
    }

    // `small13`: whole proofs, its index, its wiring's counts.
    let small = Setup::of(small13());
    let cases: Vec<(Statement, Vec<bool>)> = (0..2)
        .map(|_| {
            let x = random_hash(&mut rng);
            (Statement { y: x, root: x }, bits(&x))
        })
        .collect();
    proofs(&mut lines, &mut rng, "small13", &small, &cases, true);
    lines.push(index_line("small13", &small.circuit, &small.commitment));
    peel_lines(&mut lines, "small13", &small.circuit);

    // `toy`: its index, its wiring's counts, one honest prover.
    let toy = Setup::of(toy());
    lines.push(index_line("toy", &toy.circuit, &toy.commitment));
    peel_lines(&mut lines, "toy", &toy.circuit);
    let x = random_hash(&mut rng);
    let statement = Statement {
        y: x,
        root: pair(&x, &x),
    };
    proofs(&mut lines, &mut rng, "toy", &toy, &[(statement, bits(&x))], false);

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
