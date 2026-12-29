<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->
# evm_link

Compiles a recorded verifier graph to straight-line EVM code and assembles it into one contract (`front`, `assemble`).
`wire`: the EIP draft's PCS claim encoding and `pcs_statement` (`MAX_PCS_CLAIMS_PER_STATEMENT = 64`; `h40` is
SHAKE256-320, which contracts compute with `sponge` on EIP-8563's `KECCAKF1600`); `chain`: the PIOPs' Fiat–Shamir chain,
SHAKE256's sponge with the domain byte `0x02` (in contracts `sponge::Sponge::with_domain`); `frame`: the leanPCS proof
frame, the block's check and the frame's gas. With the feature `machine`, the EVM the contracts run on in tests: revm
with `FIELD_MUL`, `KECCAKF1600` and a mock `LEANPCS_VERIFIER` running the PIOP contract in EIP-8141's pure context,
exact gas. Design: [`docs/frame.md`](../../docs/frame.md), [`docs/pcs.md`](../../docs/pcs.md).

```sh
cargo test --release -p evm_link
```
