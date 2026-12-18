// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The test vectors for `formal/WhirBridge/Test/CheckPcs.lean`, in the form leanerVM mumbai's Lean verifier reads (the
//! scalar stream, then one full Merkle path per query: the pruned batches expanded, as `Transcript::finish` returns
//! them), of the EIP's PCS claims (`pcs_claim`, version 1: the IV `keccak256(PCS_claim)`, a zero public digest, the
//! root as the stream's first two scalars, one opening of `f(z) = ood` and `f(point) = value`):
//!
//! * `public`: an opening of a pseudo-random table of `2^15` words;
//!
//! The v5z membership proof's three openings were vectors here too; they are now leanPCS's (leanVM `acec1409`,
//! `pcs_claim::lean_pcs`: SHAKE256-320 trees, fold grinds, another transcript), which `formal/WhirBridge` (leanerVM
//! mumbai's WHIR) does not model, so they are left out until the Lean is adapted (`docs/membership/V5Z160.md`).
//!
//! Each vector carries its claim's bytes and their Keccak-256 (`claimbytes`, `payload`), its fields and out-of-domain
//! point, from which the Lean recomputes the IV and the point, and the paths `pcs_claim::verify_claim_paths` checks
//! (`pcs_claim::lean::pcs_vector`). Regenerate and check, from the repository root:
//!
//!   cargo test -p quotient --release --test whir_bridge_vector -- --ignored
//!   (cd formal/EndToEnd && lake env lean --run ../WhirBridge/Test/CheckPcs.lean ../../target/whir_bridge_vector.txt)
//!
//! The first writes `target/whir_bridge_vector.txt` (or `$WHIR_BRIDGE_VECTOR`).

use pcs_claim::lean::pcs_vector as vector;
use pcs_claim::{Codeword, commit, open as open_claim};
use primitives::field::F64;
use primitives::test_rng::Rng;

#[test]
#[ignore = "writes the vectors `formal/WhirBridge` checks; run with --ignored"]
fn whir_bridge_vector() {
    let mut rng = Rng::new(0xB41D);
    let mut out = String::new();

    let table: Vec<F64> = (0..1u64 << 15)
        .map(|k| F64((k + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(17)))
        .collect();
    let committed = commit(table, false);
    let claim = committed.claim_at(rng.ext_vec(15));
    let proof = open_claim(committed.words(), &committed, &claim, Codeword::Free);
    out += &vector("public", &claim, &proof);

    let path = std::env::var("WHIR_BRIDGE_VECTOR")
        .unwrap_or_else(|_| concat!(env!("CARGO_MANIFEST_DIR"), "/../../../target/whir_bridge_vector.txt").to_string());
    std::fs::write(&path, out).expect("write the vectors");
    println!("wrote {path}");
}
