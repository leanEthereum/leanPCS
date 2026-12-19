<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->
# evm

The membership verifier (v5c, in the module `v5z`) as an EVM contract, recorded from `quotient::v5z::verifier::reduce` and compiled
through `evm_link`, run in tests on `evm_link::machine` (revm with `FIELD_MUL` and EIP-8141's frame introspection).
ABI, deployment and `setIndexCommitment` are in `src/v5z.rs` (313 bytes of calldata, two 40-byte leanPCS roots, the last byte the frame's index; the
frame's exact length checked; its
tests prove a real `2^22`-row proof); `src/adversarial.rs` attacks it on random and tampered calldata at every circuit
size. Design: [`docs/membership/V5Z.md`](../../../docs/membership/V5Z.md), on leanPCS
[`docs/membership/V5Z160.md`](../../../docs/membership/V5Z160.md).

```sh
cargo test --release -p evm                                         # the contract == the Rust verifier, attacks
cargo test --release -p evm -- --ignored --nocapture gas_report     # gas
```
