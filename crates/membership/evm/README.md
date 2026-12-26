<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->
# evm

The membership verifier (v5g, in the module `v5z`; transcript `membership-v5g`) as the PIOP contract of a leanPCS proof
frame ([`docs/frame.md`](../../../docs/frame.md)), recorded from `quotient::v5z::verifier::reduce` and compiled through
`evm_link`, run in tests through `evm_link::machine`'s `LEANPCS_VERIFIER` (revm with `FIELD_MUL`, EIP-8563's
`KECCAKF1600`, EIP-8141's pure context). ABI in `src/v5z.rs`: the frame
`32 ‖ 40 ‖ piop ‖ bytes(12) ‖ msg ‖ statement ‖ transcript` (362 bytes, `msg = h40("membership-msg", y ‖ root)`), the
contract's input the claim and the transcript (322 bytes, the transcript the stream as sent), the statement
`pcs_statement` of its three claims returned; the circuit's commitment and its transcript IV constants of the code (no
storage). `src/v5z_tests.rs` proves a real `2^22`-row proof, its openings and the block's check; `src/adversarial.rs`
attacks the contract on random and tampered inputs at every circuit size. Design:
[`docs/membership.md`](../../../docs/membership.md).

```sh
cargo test --release -p evm                                         # the contract == the Rust verifier, attacks
cargo test --release -p evm -- --ignored --nocapture gas_report     # gas
```
