<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->
# evm_link

Compiles a recorded verifier graph to straight-line EVM code and assembles it into one contract (`front`,
`assemble`) that returns the EIP draft's `pcs_statement` of its PCS claims (`Item::Statement`: the PIOP contract of a
leanPCS proof frame, `frame`; `h40`, `pcs_statement` and the claim's wire format: `wire`), or checks that a frame of PCS
claims declares them (`declared_lean_claims`: `K320` payloads; [`docs/PCS_CLAIM.md`](../../docs/PCS_CLAIM.md), "The EVM
check"). With the feature `machine`, the EVM the contracts run on in tests (`machine`: revm with `FIELD_MUL`,
EIP-8141's frame introspection, the draft's `LEANPCS_VERIFIER` in EIP-8141's pure context, per-instruction gas). Used
by `crates/membership/evm`, `crates/leanvm/statement`, `crates/leanvm/rec` and `crates/pcs_claim`.

```sh
cargo test --release -p evm_link
```
