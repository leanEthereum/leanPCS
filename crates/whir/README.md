<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->
# whir

The WHIR prover of every commitment and opening here, which emits leanPCS's bytes (leanVM `7ded2a60`'s
`lean_pcs_verifier` checks them; `crates/pcs_claim` compares them with `lean_pcs_prover`'s byte for byte). Derived from
leanVM `c445e3d5`'s `pcs`, with this repository's lane tensors on a weight never written out, batched openings, compact
and zero lanes, low-memory commitments and openings ([`docs/PERF_PROVER.md`](../../docs/PERF_PROVER.md)); its trees are
SHAKE256-320 (`transcript`, `sponge`: the batched sponge continued from a zero prefix's state, which leanVM's
`keccak256` lacks), its transcript is `fiat_shamir_prover`'s. It runs on leanVM's `primitives` and `parallel`. Kept
against leanVM's own provers: `lean_pcs_prover` is about three times slower at `2^26` and `2^28` words, opens a
commitment once and commits every lane ([`docs/MINIMAL.md`](../../docs/MINIMAL.md) §6.1).

```sh
cargo test --release -p whir
```
