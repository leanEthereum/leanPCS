<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->
# evm_link

Compiles a recorded verifier graph to straight-line EVM code and assembles it into one contract (`front`,
`assemble`). `wire`: the EIP draft's PCS claim encoding and `pcs_statement` (`MAX_PCS_CLAIMS_PER_STATEMENT = 16`);
`frame`: the leanPCS proof frame, the block's check and the frame's gas. With the feature `machine`, the EVM the
contracts run on in tests: revm with `FIELD_MUL` and a mock `LEANPCS_VERIFIER` running the PIOP contract in EIP-8141's
pure context, exact gas. Design: [`docs/night/eipfaithful.md`](../../docs/night/eipfaithful.md),
[`docs/PCS_CLAIM.md`](../../docs/PCS_CLAIM.md). Used by `crates/membership/evm`, `crates/leanvm/statement` and
`crates/pcs_claim`.

```sh
cargo test --release -p evm_link
```
