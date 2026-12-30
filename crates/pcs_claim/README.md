<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->
# pcs_claim

The EIP draft's PCS claims on leanPCS, leanVM's 160-bit plain PCS ([`docs/pcs.md`](../../docs/pcs.md)): `version ‖ n ‖
root (40) ‖ point ‖ value` (`66 + 24 n` bytes), SHAKE256-320 trees, the opening seeded by `SHAKE256-320(PCS_claim)`, its
first level in the unique-decoding regime (no out-of-domain answer). `lean_pcs` commits, claims, opens and verifies:
commitments and openings by `lean_pcs_prover` (`lean_pcs::Options`: the lanes' shapes, the codeword kept or not, a
commitment in parts, its first lane), checked by `lean_pcs_verifier`, both vendored in `crates/upstream`;
`lean_pcs::verify` is the EIP's `pcs_verify`. The crate's root holds the commitments' machinery (`Committed`,
`FreshWords`, `evaluate_lanes`, the elements' bytes); `mask` is the masked layout that makes a plain opening reveal
nothing beyond the claim ([`docs/membership.md`](../../docs/membership.md)).

```sh
cargo test --release -p pcs_claim                                                # encoding, EIP vectors, openings, statement
cargo test --release -p pcs_claim -- --ignored full_size_openings_are_lean_pcs    # leanPCS at 2^24, 2^26, 2^28
```
