<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->
# evm

The membership verifier (v5d, in the module `v5z`; transcript `membership-v5d`) as the PIOP contract of a leanPCS
proof frame (the EIP draft's model, [`docs/night/eipfaithful.md`](../../../docs/night/eipfaithful.md)), recorded from
`quotient::v5z::verifier::reduce` and compiled through `evm_link`, run in tests through `evm_link::machine`'s
`LEANPCS_VERIFIER` (revm with `FIELD_MUL`, EIP-8141's pure context). ABI in `src/v5z.rs`: the frame
`32 ‖ 64 ‖ piop ‖ bytes(12) ‖ y ‖ root ‖ statement ‖ transcript` (386 bytes), the contract's input the claim and the transcript (346 bytes), the
statement `pcs_statement` of its three claims returned; the circuit's commitment a constant of the code (no storage);
its tests (`src/v5z_tests.rs`) prove a real `2^22`-row proof, its openings and the block's check;
`src/adversarial.rs` attacks it on random and tampered inputs at every circuit size. Design:
[`docs/membership/V5Z.md`](../../../docs/membership/V5Z.md), on leanPCS
[`docs/membership/V5Z160.md`](../../../docs/membership/V5Z160.md).

```sh
cargo test --release -p evm                                         # the contract == the Rust verifier, attacks
cargo test --release -p evm -- --ignored --nocapture gas_report     # gas
```
