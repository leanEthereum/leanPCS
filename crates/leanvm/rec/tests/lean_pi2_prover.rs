// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The vectors of the Lean honest prover's differential test (`formal/Proofs/all/Test/Pi2ProverDiff.lean`,
//! `lake exe pi2-prover-diff`):
//!
//! - `lean_pi2_prover_vectors`: the circuit compiler's example (`circuit::spec::example`), padded to `2^log_n`
//!   positions as `tests/pi2.rs` pads it, through `pi2::adapt`: its layout, witness, public reads, π2's IV and resolved
//!   claim, and the Rust prover's stream, π2's claims and their openings (`pi2::prover::prove`, `open`). The Lean
//!   runner reads the layout, adapts it, commits the setup, runs its prover on the same witness and compares the stream,
//!   the claims and the openings byte for byte. Besides the example as it is (its one public element a scalar read), a
//!   variant declares one hashed claim (`Read::Hash`). The circuits are
//!   of `2^10` and `2^11` positions (a commitment's words are whole lanes: `2^10` words at least).
//! - `lean_pi2_prover_real` (`PI2_VECTOR`, default `keccak8_rec4`): π2's proof of a committed π1 proof in D8t's rows
//!   (in S32's with `PI2_ROWS=32`, the block fold), as `tests/pi2_real.rs` makes it: the resolved claim, π1's public input and stream, the witness's, `W`'s and
//!   `Q`'s fingerprints (`fingerprint`), the public reads, the stream, π2's claims and their openings. The Lean runner
//!   computes the witness from its plan of the deployed circuit (`Spec.Pi2.planAt`), then the proof.
//!
//! `PI2_PROVER_OUT=$PWD/pi2_prover.txt PI2_PROVER_REAL_OUT=$PWD/pi2_prover_keccak8_rec4.txt cargo test --release -p leanvm_rec --test lean_pi2_prover -- --ignored --nocapture`

#[global_allocator]
static ALLOC: allocator::Jemalloc = allocator::Jemalloc;

#[path = "../../univariate/tests/vectors/mod.rs"]
#[allow(dead_code)]
mod vectors;

mod support;

use support::hex;

use std::fmt::Write as _;

use leanvm_rec::circuit::spec::{self, CallWord, Formula, Source};
use leanvm_rec::pi2::adapt;
use leanvm_rec::pi2::circuit::Read;
use leanvm_rec::circuit::compile::{Inputs, log_width_from_env, pi2};
use leanvm_rec::pi2::prover::{self, PublicValue, Setup, claims_hold, open, prove};
use leanvm_rec::pi2::contract;
use leanvm_rec::pi2::verifier::{Spec, stack_vars};
use leanvm_statement::shapes::PROGRAM_IV;
use primitives::field::F64;

/// The example on `2^log_n` positions (`tests/pi2.rs`'s `padded_example`).
fn padded_example(log_n: u8) -> (spec::Circuit, spec::Witness, spec::PublicInputs) {
    let (mut c, mut w, public) = spec::example();
    let (old, n) = (c.n(), 1usize << log_n);
    c.sigma = c
        .sigma
        .iter()
        .map(|&s| {
            if (s as usize) < old {
                s
            } else {
                s - old as u32 + n as u32
            }
        })
        .chain(old as u32..n as u32)
        .collect();
    c.log_n = log_n;
    w.resize(n, leanvm_statement::field::K(0));
    (c, w, public)
}

fn vector(log_n: u8, variant: bool, out: &mut String) {
    let (mut c, w, mut public) = padded_example(log_n);
    if variant {
        c.hashed = vec![0];
        public.claim_hashes = vec![[0x5a; 40]];
    }
    assert_eq!(c.check(&w, &public), Ok(()));
    let circuit = adapt::adapt(&c);
    let (public_input, values) = adapt::public_values(&public);
    let spec = Spec::of(&circuit);
    let setup = Setup::new(&circuit);
    let iv = prover::iv(
        &[0x11; leanvm_statement::transcript::STATE_BYTES],
        &circuit.digest(),
        &setup.root(),
        circuit.log_n,
    );
    let witness = adapt::witness(&w);
    let claim = leanvm_rec::pi2::contract::claim_of(&public_input);
    let proved = prove(&circuit, &spec, &setup, &iv, &claim, &values, &witness);
    assert_eq!(claims_hold(&proved, &setup), [true; 3]);
    writeln!(
        out,
        "VECTOR example {log_n}{}",
        if variant { " hashed-frame" } else { "" }
    )
    .unwrap();
    writeln!(out, "SHAPE {} {}", c.log_n, c.log_width).unwrap();
    let list = |xs: &[u32]| xs.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" ");
    writeln!(out, "HASHED {}", list(&c.hashed)).unwrap();
    for region in &c.regions {
        let roles: Vec<String> = region
            .roles
            .iter()
            .map(|f| match f {
                Formula::Forward => "F".to_string(),
                Formula::Expr(p) => {
                    let lin: Vec<String> = p.linear.iter().map(|(c, k)| format!("{c}:{:x}", k.0)).collect();
                    let quad: Vec<String> = p
                        .quadratic
                        .iter()
                        .map(|(a, b, k)| format!("{a}:{b}:{:x}", k.0))
                        .collect();
                    format!("E{};{};{:x}", lin.join(","), quad.join(","), p.constant.0)
                }
                Formula::Port(limbs) => {
                    let ls: Vec<String> = limbs.iter().map(|l| l.to_string()).collect();
                    format!("P{}", ls.join(","))
                }
            })
            .collect();
        writeln!(out, "REGION {}", roles.join(" ")).unwrap();
    }
    for b in &c.blocks {
        writeln!(out, "BLOCK {} {} {}", b.row, b.log_rows, b.region).unwrap();
    }
    let sigma: Vec<String> = c.sigma.iter().map(|s| s.to_string()).collect();
    writeln!(out, "SIGMA {}", sigma.join(" ")).unwrap();
    for (i, k) in &c.kappa {
        writeln!(out, "KAPPA {i} {:x}", k.0).unwrap();
    }
    for p in &c.ports {
        let source = match p.source {
            Source::Statement => "S".to_string(),
            Source::Root(i) => format!("R{i}"),
            Source::Element(i) => format!("L{i}"),
            Source::Zero => "Z".to_string(),
            Source::Pad => "D".to_string(),
            Source::ClaimHash(i) => format!("H{i}"),
        };
        writeln!(out, "PORT {} {source}", p.position).unwrap();
    }
    for call in &c.calls {
        let words: Vec<String> = call
            .iter()
            .map(|w| match w {
                CallWord::Const(b) => format!("C{}", hex(b)),
                CallWord::Root(i) => format!("R{i}"),
                CallWord::RootTail(i) => format!("T{i}"),
                CallWord::Element(i) => format!("L{i}"),
                CallWord::Pair { element, coordinate } => format!("P{element}:{coordinate}"),
            })
            .collect();
        writeln!(out, "CALL {}", words.join(" ")).unwrap();
    }
    let reads: Vec<String> = circuit
        .reads
        .iter()
        .map(|r| match r {
            Read::Integer(b) => format!("I{b}"),
            Read::Root => "R".to_string(),
            Read::Scalar => "S".to_string(),
            Read::Hash => "H".to_string(),
        })
        .collect();
    writeln!(out, "READS {}", reads.join(" ")).unwrap();
    let vals: Vec<String> = values
        .iter()
        .map(|v| match v {
            PublicValue::Integer(x) => format!("I{x:x}"),
            PublicValue::Root(b) => format!("R{}", hex(b)),
            PublicValue::Scalar(x) => format!("S{:x}:{:x}:{:x}", x.c0, x.c1, x.c2),
            PublicValue::Hash(b) => format!("H{}", hex(b)),
        })
        .collect();
    writeln!(out, "VALUES {}", vals.join(" ")).unwrap();
    writeln!(out, "IV {}", hex(&iv)).unwrap();
    writeln!(out, "INPUT {}", hex(&public_input)).unwrap();
    writeln!(out, "CLAIM {}", hex(&claim)).unwrap();
    let ws: Vec<String> = witness.iter().map(|x| format!("{:x}", x.0)).collect();
    writeln!(out, "WITNESS {}", ws.join(" ")).unwrap();
    writeln!(out, "SETUPROOT {}", hex(&setup.root())).unwrap();
    writeln!(out, "WROOT {}", hex(&proved.roots[0])).unwrap();
    writeln!(out, "QROOT {}", hex(&proved.roots[1])).unwrap();
    writeln!(out, "STREAM {}", hex(&proved.stream)).unwrap();
    writeln!(out, "READBYTES {}", hex(&reads_bytes(&circuit.reads, &values))).unwrap();
    write_openings(proved, &setup, circuit.log_n, out);
    writeln!(out, "END").unwrap();
}

#[test]
#[ignore]
fn lean_pi2_prover_vectors() {
    let path = std::env::var("PI2_PROVER_OUT").unwrap_or_else(|_| "pi2_prover.txt".into());
    let mut out = String::new();
    for log_n in [10u8, 11] {
        vector(log_n, false, &mut out);
    }
    vector(10, true, &mut out);
    std::fs::write(&path, out).expect("the vectors are written");
    eprintln!("wrote {path}");
}

/// The public reads' bytes as the prover sends them (`prove`'s writer): an integer's `bytes` big-endian, a root's and a
/// hash's 40 bytes, an element's 24 (`c2, c1, c0` big-endian).
fn reads_bytes(reads: &[Read], values: &[PublicValue]) -> Vec<u8> {
    let element = |x: primitives::field::F192| -> Vec<u8> {
        [x.c2, x.c1, x.c0].iter().flat_map(|l| l.to_be_bytes()).collect()
    };
    let mut out = vec![];
    for (read, value) in reads.iter().zip(values) {
        match (*read, *value) {
            (Read::Integer(bytes), PublicValue::Integer(x)) => out.extend(&x.to_be_bytes()[8 - bytes as usize..]),
            (Read::Root, PublicValue::Root(b)) => out.extend(b),
            (Read::Scalar, PublicValue::Scalar(x)) => out.extend(element(x)),
            (Read::Hash, PublicValue::Hash(b)) => out.extend(b),
            other => panic!("a public value of another kind than its read: {other:?}"),
        }
    }
    out
}

/// π2's claims (`prover::claims`) with their openings (`prover::open`), one `OPENING` line each: the claim's bytes, the
/// opening's length and Keccak-256.
fn write_openings(proved: prover::Proved, setup: &Setup, log_n: usize, out: &mut String) {
    let (reduced, roots, openings) = open(proved, setup);
    let claims = prover::claims(log_n, &reduced, &roots, &setup.root());
    for (c, p) in claims.iter().zip(&openings.proofs) {
        writeln!(out, "OPENING {} {} {}", hex(&c.encode()), p.len(), hex(&primitives::hash::hash(p))).unwrap();
    }
}

/// A fingerprint of a stack of `2^vars` words, `words` from its lane `first_lane` (of 64) on and zeros elsewhere:
/// FNV-1a over the 64-bit words, in the stack's order.
fn fingerprint(words: &[F64], first_lane: usize, vars: usize) -> u64 {
    let before = (first_lane << vars) / 64;
    let after = (1usize << vars).saturating_sub(before + words.len());
    std::iter::repeat_n(0, before)
        .chain(words.iter().map(|w| w.0))
        .chain(std::iter::repeat_n(0, after))
        .fold(0xcbf2_9ce4_8422_2325u64, |h, w| (h ^ w).wrapping_mul(0x0000_0100_0000_01b3))
}

/// The fingerprint of words held from a first lane is their whole stack's, zeros written out.
#[test]
fn a_fingerprint_is_its_stacks() {
    let (vars, first_lane) = (10usize, 20usize);
    let held: Vec<F64> = (1..=11u64 << (vars - 6)).map(|i| F64(i * 0x9E37_79B9_7F4A_7C15)).collect();
    let mut stack = vec![F64::ZERO; 1 << vars];
    let first = first_lane << (vars - 6);
    stack[first..first + held.len()].copy_from_slice(&held);
    assert_eq!(fingerprint(&held, first_lane, vars), fingerprint(&stack, 0, vars));
    assert_ne!(fingerprint(&held, first_lane, vars), fingerprint(&held, 0, vars));
}

#[test]
#[ignore]
fn lean_pi2_prover_real() {
    let name = std::env::var("PI2_VECTOR").unwrap_or_else(|_| "keccak8_rec4".into());
    let path = std::env::var("PI2_PROVER_REAL_OUT").unwrap_or_else(|_| format!("pi2_prover_{name}.txt"));
    let v = vectors::committed(&name);
    let roots = vectors::setup_roots(&v);
    let recorded = leanvm_univariate::contract::record_verifier_with(&v.shape, vectors::variant_of(&v.config), &roots);
    let stream = v.calldata[vectors::PI1_STREAM_AT..].to_vec();
    let inputs = Inputs {
        program_iv: PROGRAM_IV,
        public: v.public,
        stream: &stream,
    };
    let log_width = log_width_from_env();
    let c = pi2(&recorded, &inputs, log_width);
    let circuit = adapt::adapt(&c.finished.circuit);
    let witness = adapt::witness(&c.finished.witness);
    let (public_input, values) = adapt::public_values(&c.public);
    let spec = Spec::of(&circuit);
    let setup = Setup::new(&circuit);
    let iv = prover::iv(&c.pi1_iv, &circuit.digest(), &setup.root(), circuit.log_n);
    let claim = contract::claim_of(&public_input);
    let proved = prove(&circuit, &spec, &setup, &iv, &claim, &values, &witness);
    let [wv, qv, _] = stack_vars(circuit.log_n);
    let mut out = String::new();
    writeln!(out, "VECTOR {name}").unwrap();
    writeln!(out, "ROWS {}", if log_width == 3 { "d8t" } else { "s32" }).unwrap();
    writeln!(out, "CLAIM {}", hex(&claim)).unwrap();
    writeln!(out, "PUBLIC {}", hex(&public_input)).unwrap();
    writeln!(out, "PI1STREAM {}", hex(&stream)).unwrap();
    writeln!(out, "IV {}", hex(&iv)).unwrap();
    writeln!(out, "SETUPROOT {}", hex(&setup.root())).unwrap();
    writeln!(out, "WITNESS {:x}", fingerprint(&witness, 0, circuit.log_n)).unwrap();
    writeln!(out, "WWORDS {:x}", fingerprint(proved.witness.words(), proved.witness.first_lane(), wv)).unwrap();
    writeln!(out, "QWORDS {:x}", fingerprint(proved.quotient.words(), proved.quotient.first_lane(), qv)).unwrap();
    writeln!(out, "READBYTES {}", hex(&reads_bytes(&circuit.reads, &values))).unwrap();
    writeln!(out, "STREAM {}", hex(&proved.stream)).unwrap();
    write_openings(proved, &setup, circuit.log_n, &mut out);
    writeln!(out, "END").unwrap();
    std::fs::write(&path, out).expect("the vector is written");
    eprintln!("wrote {path}");
}
