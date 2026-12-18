<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->
# pcs_claim

The EIP draft's PCS claim, version 1 ([`docs/PCS_CLAIM.md`](../../docs/PCS_CLAIM.md)): its encoding
(`version || n || root || ood || point || value`), its commitment (leanVM's WHIR root and the out-of-domain answer at a
point derived from the root), and its opening (one WHIR opening of `f(z) = ood` and `f(point) = value`, transcript
seeded by `keccak256(PCS_claim)`), with leanVM's WHIR prover and verifier unchanged. `verify` is the EIP's
`pcs_verify`. The EVM check of a claim declared in a frame is `evm_link::Item::DeclaredClaim`.

**leanPCS** (`pcs_claim::lean_pcs`): leanVM's 160-bit plain PCS (leanVM `acec1409`, branch `lean-pcs-zk-for-free`):
claims `1 || n || root (40) || ood || point || value` (`90 + 24 n` bytes), SHAKE256-320 trees, the seed
`SHAKE256-320(PCS_claim)`, leanPCS's query and fold-grind tables. This crate's prover emits its commitments and
openings byte for byte (tested against `lean_pcs_prover`); `lean_pcs_verifier` (a git dependency) is the reference
verifier. A claim's frame payload is `K320(PCS_claim)`, 40 bytes; the EVM check is
`evm_link::Item::DeclaredLeanClaim`. Version 1 (Keccak-256, 32-byte roots) stays at the crate's root for the
recursion line until it moves.

```sh
cargo test --release -p pcs_claim                                                 # encoding, binding, openings, EVM packing
cargo test --release -p pcs_claim --test evm_packing -- --ignored --nocapture     # gas of one claim's check, by n
cargo run --release -p pcs_claim --example eip_vectors                            # the EIP's test case
cargo test --release -p pcs_claim -- --ignored full_size_openings_are_lean_pcs     # leanPCS at 2^24, 2^26, 2^28
cargo test --release -p pcs_claim --test evm_lean_packing -- --ignored --nocapture # gas of a leanPCS claim's check
```
