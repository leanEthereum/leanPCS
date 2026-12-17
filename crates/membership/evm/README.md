<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->
# evm

The membership verifier as an EVM contract, recorded from `quotient::protocol::reduce` and compiled through
`evm_link`, run in tests on `evm_link::machine` (revm with `FIELD_MUL` and EIP-8141's frame introspection). ABI, deployment and `setIndexCommitment` are in
`src/quotient.rs`. Design: [`docs/membership/PROTOCOL.md`](../../../docs/membership/PROTOCOL.md).

`src/v5z.rs`: the same for v5z ([`docs/membership/V5Z.md`](../../../docs/membership/V5Z.md)), recorded from
`quotient::v5z::verifier::reduce` (321 bytes of calldata; its tests prove a real `2^22`-row v5z proof).

```sh
cargo test --release -p evm                                         # the contract == the Rust verifier, attacks
cargo test --release -p evm -- --ignored --nocapture gas_report     # gas, today's and v5z's
```
