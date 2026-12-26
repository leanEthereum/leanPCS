<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# leanvm_statement

The Keccak VM's statement and the verifier pieces built on it, generic over the scalar they compute on, shared by
`leanvm_univariate` (π1) and `leanvm_rec` (π2):

- `layout`: the six instruction tables (leanVM `42422001`'s XOR, MUL, SET, DEREF, JUMP, and leanVM `9d50c92a3`'s
  `SHA3`), their bus flushes and constraints;
- `flock`, `flock_min`, `ring_tower`: Flock's verifier (zerocheck with a univariate skip, lincheck, ring switch with
  the map in tower order); `keccak_flock`: the Keccak-f block's walk and structured terminal
  ([`docs/pi1.md`](../../../docs/pi1.md));
- `transcript`: the Fiat–Shamir chain with a 40-byte state on `evm_link::chain` (SHAKE256's sponge with the domain
  byte `0x02`; `ChainChannel`, `ChainWriter`; wide draws, the paired sumcheck rounds);
- `evm`: the recorder that runs a verifier on a symbolic scalar, the nodes' code for `crates/evm_link`, its machine
  (`evm_link::machine`), the gas by phase;
- `shapes`: the measured workloads (leanVM `9d50c92a3`, 32 to 1,000 signatures; the reference is 128) and the
  program IV.

```sh
cargo test --release -p leanvm_statement
```
