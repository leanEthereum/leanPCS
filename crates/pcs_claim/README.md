<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->
# pcs_claim

The EIP draft's PCS claims, leanPCS's ([`docs/PCS_CLAIM.md`](../../docs/PCS_CLAIM.md)): leanVM's 160-bit plain PCS
(leanVM `10a632c8`, branch `lean-pcs-zk-for-free`), `pcs_claim::lean_pcs`: claims `1 || n || root (40) || ood || point
|| value` (`90 + 24 n` bytes), SHAKE256-320 trees, the seed `SHAKE256-320(PCS_claim)`, leanPCS's query and fold-grind
tables. Its commitments and openings are `lean_pcs_prover`'s (leanVM's, vendored in `crates/upstream`; `lean_pcs::Options`: the lanes'
shapes, zero, dense or runs of rows, the codeword kept or not, a commitment in parts; `Committed::into_parts` for words
made again before the opening); `lean_pcs_verifier` (vendored likewise) is the reference verifier, `lean_pcs::verify` the EIP's `pcs_verify`. A claim's frame payload is `K320(PCS_claim)`, 40
bytes; the EVM check of a claim declared in a frame is `evm_link::Item::DeclaredLeanClaim`. The crate's root holds the
commitments' machinery (`Committed`, `Oracle`, `FreshWords`, `evaluate_lanes`, the elements' bytes); `mask` is
the masked layout that makes a plain opening reveal nothing beyond the claim (`docs/ZK_PLAIN_WHIR.md`).

Version 1 (leanVM `c445e3d5`'s WHIR at 128 bits, Keccak-256 trees, 32-byte roots and payloads) is removed
(2026-12-18): nothing deploys it ([`docs/HISTORY.md`](../../docs/HISTORY.md)).

```sh
cargo test --release -p pcs_claim                                                 # encoding, binding, openings, EVM packing
cargo test --release -p pcs_claim -- --ignored full_size_openings_are_lean_pcs     # leanPCS at 2^24, 2^26, 2^28
cargo test --release -p pcs_claim --test evm_lean_packing -- --ignored --nocapture # gas of a leanPCS claim's check
```
