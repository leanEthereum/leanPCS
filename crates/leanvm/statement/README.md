<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# leanvm_statement

The verifier pieces generic over the scalar they compute on, shared by `leanvm_rec_1` (π1),
`leanvm_verifier_circuit` and `leanvm_rec_2` (π2):

- `transcript`: the Fiat–Shamir chain with a 40-byte state on `evm_link::chain` (SHAKE256's sponge with the domain
  byte `0x02`; `ChainChannel`, `ChainWriter`; wide draws, the pair coordinates);
- `evm`: the recorder that runs a verifier on a symbolic scalar, the nodes' code for `crates/evm_link`, its machine
  (`evm_link::machine`), the gas by phase.

```sh
cargo test --release -p leanvm_statement
```
