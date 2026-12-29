// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! This repository's leanPCS against leanVM's own, `lean_pcs` at leanVM `80f9566a` (a git dependency, not the vendored
//! copy): the same commitments, claims, openings and statements, byte for byte.
//!
//! - Every opening this crate makes verifies under leanVM's `lean_pcs::verify`, and is byte-equal to the one leanVM's
//!   own prover makes on the same words at the same point; leanVM's openings verify under this crate's verifier.
//! - `pcs_statement` (the EIP draft's, `evm_link::wire`) is leanVM's `statement` at every count from 1 to 64, and
//!   both refuse 65.
//! - Ignored, by hand: the benchmarks' statement files (`mobile/aggregate`'s `.pcs`), each opening verified and each
//!   statement recomputed by leanVM:
//!
//! ```text
//! LEANVM_COMPAT_FILES=membership.pcs,a.pcs,b.pcs cargo test --release -p pcs_claim --test leanvm_compat \
//!   -- --ignored --nocapture
//! ```

use leanvm_lean_pcs as upstream;
use pcs_claim::lean_pcs::{self, PcsClaim};
use primitives::field::{F64, F192};
use rand::{RngCore as _, SeedableRng as _, rngs::StdRng};

/// leanVM's claim of the same bytes.
fn upstream_claim(claim: &PcsClaim) -> upstream::LeanPcsClaim {
    upstream::LeanPcsClaim::decode(&claim.encode()).expect("leanVM decodes the claim")
}

/// `2^n` words: `dense` leading lanes of random words, the rest zero (`64` lanes in all).
fn words(rng: &mut StdRng, n: usize, dense: usize) -> Vec<F64> {
    let lane = 1usize << (n - pcs_claim::LANE_FOLD);
    let mut w = vec![F64::ZERO; 1 << n];
    for x in &mut w[..dense * lane] {
        *x = F64(rng.next_u64());
    }
    w
}

fn point(rng: &mut StdRng, n: usize) -> Vec<F192> {
    (0..n).map(|_| F192::new(rng.next_u64(), rng.next_u64(), rng.next_u64())).collect()
}

/// This crate's opening and leanVM's, on the same words at the same point: the same claim and proof bytes, each
/// accepted by both verifiers, a flipped proof byte rejected by leanVM's.
fn agree(rng: &mut StdRng, n: usize, dense: usize) {
    let w = words(rng, n, dense);
    let committed = lean_pcs::commit(w.clone(), false);
    let claim = committed.claim_at(point(rng, n));
    let proof = lean_pcs::open(&committed, &claim);
    let theirs = upstream_claim(&claim);
    assert!(upstream::verify(&theirs, &proof), "n = {n}, {dense} lanes: leanVM rejects this crate's opening");
    // leanVM's prover at the same point (read back from its decoded claim).
    let (their_claim, their_proof) =
        upstream::open(upstream::commit(w.iter().map(|x| x.0).collect()), &theirs.point);
    assert_eq!(their_claim.encode(), claim.encode(), "n = {n}, {dense} lanes: the claims differ");
    assert_eq!(their_proof, proof, "n = {n}, {dense} lanes: the openings differ");
    assert!(lean_pcs::verify(&claim.encode(), &their_proof));
    let mut bad = proof.clone();
    let i = rng.next_u64() as usize % bad.len();
    bad[i] ^= 1;
    assert!(!upstream::verify(&theirs, &bad), "n = {n}: leanVM accepts a flipped byte {i}");
}

#[test]
fn openings_are_leanvms() {
    let mut rng = StdRng::seed_from_u64(80);
    for (n, dense) in [(16, 64), (16, 1), (17, 40), (18, 64), (19, 7), (20, 33)] {
        agree(&mut rng, n, dense);
    }
}

/// The sizes the benchmarks commit (`2^22` to `2^28`), a few lanes each.
#[test]
#[ignore = "large commitments"]
fn openings_are_leanvms_at_the_benchmarks_sizes() {
    let mut rng = StdRng::seed_from_u64(81);
    for n in 22..=28 {
        agree(&mut rng, n, 3);
    }
}

#[test]
fn statements_are_leanvms() {
    let mut rng = StdRng::seed_from_u64(82);
    let w = words(&mut rng, 16, 64);
    let committed = lean_pcs::commit(w, false);
    let claims: Vec<PcsClaim> = (0..65).map(|_| committed.claim_at(point(&mut rng, 16))).collect();
    for k in 1..=evm_link::wire::MAX_PCS_CLAIMS_PER_STATEMENT {
        let ours = evm_link::wire::pcs_statement(&claims[..k].iter().map(PcsClaim::encode).collect::<Vec<_>>());
        let theirs: Vec<_> = claims[..k].iter().map(upstream_claim).collect();
        assert_eq!(upstream::statement(&theirs), Some(ours), "{k} claims");
    }
    assert_eq!(evm_link::wire::MAX_PCS_CLAIMS_PER_STATEMENT, upstream::MAX_CLAIMS_PER_STATEMENT);
    let theirs: Vec<_> = claims.iter().map(upstream_claim).collect();
    assert_eq!(upstream::statement(&theirs), None, "65 claims");
}

/// A `u32`, little-endian, then the bytes it counts.
fn take<'a>(rest: &mut &'a [u8], len: usize) -> &'a [u8] {
    let (head, tail) = rest.split_at(len);
    *rest = tail;
    head
}

fn number(rest: &mut &[u8]) -> usize {
    u32::from_le_bytes(take(rest, 4).try_into().unwrap()) as usize
}

#[test]
#[ignore = "by hand, on the benchmarks' statement files (LEANVM_COMPAT_FILES)"]
fn the_benchmarks_statements_are_leanvms() {
    let files = std::env::var("LEANVM_COMPAT_FILES").expect("LEANVM_COMPAT_FILES: the .pcs files, comma-separated");
    for path in files.split(',').filter(|p| !p.is_empty()) {
        let bytes = std::fs::read(path).unwrap_or_else(|e| panic!("{path}: {e}"));
        let mut rest = &bytes[..];
        let statement = take(&mut rest, 40).to_vec();
        let count = number(&mut rest);
        let mut claims = Vec::with_capacity(count);
        for i in 0..count {
            let len = number(&mut rest);
            let claim = upstream::LeanPcsClaim::decode(take(&mut rest, len))
                .unwrap_or_else(|| panic!("{path}: leanVM does not decode claim {i}"));
            let len = number(&mut rest);
            assert!(upstream::verify(&claim, take(&mut rest, len)), "{path}: leanVM rejects opening {i}");
            claims.push(claim);
        }
        assert!(rest.is_empty(), "{path}: bytes after the last opening");
        assert_eq!(upstream::statement(&claims).map(|s| s.to_vec()), Some(statement), "{path}: the statement");
        eprintln!("{path}: {count} openings and the statement are leanVM's");
    }
}
