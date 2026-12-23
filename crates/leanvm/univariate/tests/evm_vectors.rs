// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The committed real π1-rec4 proofs (`tests/vectors/`), replayed with no prover and no trace: each file holds a real
//! Keccak VM proof's input and the PCS claims its openings prove. The verifier is recorded for the vector's shape and
//! setup commitment, then the Rust verifier, its checks held to account, on the proof's input:
//!
//! - gives exactly the recorded claims, in order; their commitments are the stream's (`C1`'s and `C2`'s roots and
//!   out-of-domain answers) and the setup's (`F`);
//! - on mutations fails a check or gives other claims: a byte of the stream flipped (a row count, a root, an
//!   out-of-domain answer, scalars a third and half way in, a round of the batching sumcheck, the last bytes), the
//!   public input changed; and the statement (`pcs_statement`) is not that of the claims with one left out or a byte
//!   flipped.
//!
//! π1 has no EVM contract of its own (its wide draws are no `KECCAK256`): π2's circuit runs its verifier
//! (`crates/leanvm/rec`, whose `tests/pi2_real.rs` runs π2's contract on these proofs). A vector holds no opening
//! proofs, so the claims' openings are verified where the vector is written: `tests/prove_real.rs`
//! (`prover::prove::verify`: the reduction and each opening against its claim), on the real trace.
//!
//! `cargo test --release -p leanvm_univariate --test evm_vectors -- --nocapture`

mod vectors;

use leanvm_univariate::contract::{expected_claims, record_verifier_with, rust_verifier_with};
use vectors::{PROGRAM_IV, Vector, read, setup_roots, variant_of};

fn statement(claims: &[Vec<u8>]) -> [u8; 40] {
    evm_link::wire::pcs_statement(claims)
}

/// Replay `v`.
fn replay(v: Vector) {
    let variant = variant_of(&v.config);
    // The verifier binds the proof's setup commitment `F` (the third claim's: its program's and shape's own).
    let roots = setup_roots(&v);
    let recorded = record_verifier_with(&v.shape, variant, &roots);
    assert_eq!(
        vectors::PI1_STREAM_AT + recorded.stream_len,
        v.calldata.len(),
        "{}: the input is the shape's",
        v.config
    );
    assert!(v.accepts, "{}: a vector is an accepted proof", v.config);
    assert_eq!(v.gas_straight, 0, "{}: no contract, no gas", v.config);
    // The Rust verifier, its checks held to account, gives the recorded claims; a flipped stream byte or public input
    // byte fails a check or changes a claim.
    let claims_of = |data: &[u8]| -> Option<Vec<Vec<u8>>> {
        let public: [u8; 32] = data[4..36].try_into().unwrap();
        let stream = &data[vectors::PI1_STREAM_AT..];
        let (reduced, zero, nonzero) =
            rust_verifier_with(&v.shape, &PROGRAM_IV, &roots, &public, stream, variant).ok()?;
        let holds = zero.iter().all(|x| *x == Default::default()) && nonzero.iter().all(|x| *x != Default::default());
        holds.then(|| {
            expected_claims(&recorded, &reduced, stream)
                .iter()
                .map(|c| c.encode())
                .collect()
        })
    };
    assert_eq!(
        claims_of(&v.calldata),
        Some(v.claims.clone()),
        "{}: the Rust verifier's claims",
        v.config
    );

    // The claims' commitments: `C1`'s and `C2`'s roots are the stream's 40 bytes as they are, their out-of-domain
    // answers the stream's 24 bytes after them (the prover's commitments); the setup's is `F`'s.
    assert_eq!(v.claims.len(), 3, "{}: one claim per commitment", v.config);
    for (k, claim) in v.claims.iter().enumerate() {
        let decoded = pcs_claim::lean_pcs::PcsClaim::decode(claim).expect("a well-formed claim");
        if k < 2 {
            let at = vectors::PI1_STREAM_AT + recorded.roots_at[k];
            assert_eq!(
                &v.calldata[at..at + 40],
                &decoded.root,
                "{}: claim {k}'s root is the stream's",
                v.config
            );
            assert_eq!(
                &v.calldata[at + 40..at + 64],
                &pcs_claim::element_bytes(decoded.ood),
                "{}: claim {k}'s out-of-domain answer is the stream's",
                v.config
            );
        } else {
            assert_eq!(decoded.root, roots.f, "{}: the setup claim's root is F's", v.config);
        }
    }

    // Mutations, each of which must fail a check or change the claims.
    let stream_len = recorded.stream_len;
    let flip = |at: usize| {
        let mut data = v.calldata.clone();
        data[at] ^= 1;
        data
    };
    let mutants = [
        ("a row count", vectors::PI1_STREAM_AT + 3),
        ("C1's root", vectors::PI1_STREAM_AT + 24 + 5),
        ("C1's out-of-domain answer", vectors::PI1_STREAM_AT + 24 + 32 + 3),
        ("a scalar a third in", vectors::PI1_STREAM_AT + stream_len / 3),
        ("a scalar half way", vectors::PI1_STREAM_AT + stream_len / 2),
        ("a batching round", vectors::PI1_STREAM_AT + stream_len - 200),
        ("a value of the batch's end", vectors::PI1_STREAM_AT + stream_len - 80),
        ("the last byte", vectors::PI1_STREAM_AT + stream_len - 1),
        ("the public input", 4 + 7),
    ];
    for (what, at) in mutants {
        assert_ne!(
            claims_of(&flip(at)),
            Some(v.claims.clone()),
            "{}: {what} flipped",
            v.config
        );
    }
    let honest = statement(&v.claims);
    for k in 0..v.claims.len() {
        let mut claims = v.claims.clone();
        claims.remove(k);
        assert_ne!(statement(&claims), honest, "{}: claim {k} left out", v.config);
        let mut claims = v.claims.clone();
        let last = claims[k].len() - 1;
        claims[k][last] ^= 1;
        assert_ne!(statement(&claims), honest, "{}: claim {k}'s value flipped", v.config);
    }
    println!(
        "{}: the Rust verifier gives its {} claims; {} mutations change them",
        v.config,
        v.claims.len(),
        mutants.len()
    );
}

/// Every vector file, replayed.
#[test]
fn vectors_replay() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/vectors");
    let mut files: Vec<_> = std::fs::read_dir(&dir)
        .expect("tests/vectors")
        .map(|e| e.expect("an entry").path())
        .filter(|p| p.extension().is_some_and(|x| x == "txt"))
        .collect();
    files.sort();
    assert!(!files.is_empty(), "the vectors are committed");
    for path in files {
        let v = read(&std::fs::read_to_string(&path).expect("a vector"));
        println!("{}: {} bytes of input", path.display(), v.calldata.len());
        vectors::deep(move || replay(v));
    }
}
