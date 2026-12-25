<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->
# pcs_claim

This crate implements the GF(2^192) prototype described in [`docs/PCS_CLAIM.md`](../../docs/PCS_CLAIM.md).
The [v1 draft](../../eip-draft_leanPCS.md#pcs-claims) uses GF(2^128) and two out-of-domain answers.
Both formats start with version byte `1`. For `n = 15`, the example below emits 442 bytes. The draft encoding takes 322 bytes.

The example shows the prototype's encoding
(`version || n || root || ood || point || value`), its commitment (leanVM's WHIR root and the out-of-domain answer at a
point derived from the root), and an opening of `f(z) = ood` and `f(point) = value`. The transcript is seeded by
`keccak256(PCS_claim)`. The EVM check of a claim declared in a frame is `evm_link::Item::DeclaredClaim`.

```sh
cargo test --release -p pcs_claim                                                 # encoding, binding, openings, EVM packing
cargo test --release -p pcs_claim --test evm_packing -- --ignored --nocapture     # gas of one claim's check, by n
cargo run --release -p pcs_claim --example eip_vectors                            # prototype test case
```
