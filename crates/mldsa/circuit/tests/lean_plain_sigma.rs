// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The ML-DSA-87 circuit's padded wiring (`HalfCircuit::of(&circuit).sigma`, `half::padded_sigma`), for `formal/`'s
//! `lake exe plain-pole-check` (`formal/Proofs/all/Test/PlainPoleCheck.lean`), which evaluates the two checks v5p's
//! knowledge soundness takes of a circuit (`Plain.permCheck`, `Plain.poleCheck`;
//! `Plain.Soundness.knowledgeSoundness_of_checks`).
//!
//! `LEAN_PLAIN_SIGMA=OUT cargo test --release -p mldsa_circuit --test lean_plain_sigma -- --ignored`
//!
//! The file: the `4 · 2^23` successors, each four little-endian bytes.

use mldsa_circuit::circuit::build;
use mldsa_circuit::vectors::openssl;
use quotient::v5z::circuit::{HalfCircuit, pole_condition_holds};

#[test]
#[ignore = "writes the ML-DSA-87 circuit's padded wiring for formal/'s plain-pole-check: LEAN_PLAIN_SIGMA=OUT"]
fn write_lean_plain_sigma() {
    let path = std::env::var("LEAN_PLAIN_SIGMA").expect("LEAN_PLAIN_SIGMA=OUT");
    let (key, [w, _]) = openssl();
    let circuit = build(&key, &w).circuit;
    let half = HalfCircuit::of(&circuit);
    assert_eq!(half.sigma.len(), 4 << 23, "2^23 rows");
    assert!(pole_condition_holds(&half.sigma), "the Rust's pole condition");
    let bytes: Vec<u8> = half.sigma.iter().flat_map(|s| s.to_le_bytes()).collect();
    std::fs::write(&path, bytes).expect("write the wiring");
    println!("{} successors written to {path}", half.sigma.len());
}
