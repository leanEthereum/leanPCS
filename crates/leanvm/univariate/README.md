<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# leanvm_univariate (π1)

π1-rec4, the recursion's inner proof: a univariate PIOP for the Keccak VM's statement (leanVM `9d50c92a3`): two proof
commitments and one setup commitment (each a root and an out-of-domain answer, leanPCS's, `crates/pcs_claim`), the bus
as a grand product in a committed heap, every identity checked at one point, Flock on the Keccak-f block, one PCS claim
per commitment (a point of its whole stack). Design: [`docs/pi1.md`](../../../docs/pi1.md).

- `verifier`: the verifier (`reduce`, `KECCAK_REC4`), generic over the scalar; `contract`: it recorded (the graph π2's
  circuit is compiled from, `crates/leanvm/rec`), its IV and its claims; `prover`: the prover, on traces leanVM writes
  (`prover/dump_keccak`). π1 has no EVM contract of its own: π2's circuit runs its verifier.
- `tests/vectors/` holds the committed real π1-rec4 proofs (the input and the claims): `keccak8_rec4.txt` (8
  signatures, the benchmark), `keccak128_rec4.txt` (128, the reference) and `keccak_rec4.txt` (400); replayed by
  `tests/evm_vectors.rs` against the Rust verifier, written by `tests/prove_real.rs` (`WRITE_VECTORS=<dir>`).
  `tests/lean_keccak_vectors.rs` writes the vectors of `formal/`'s `lake exe pi1-differential`
  (`formal/Proofs/all/Test/Pi1Differential.lean`).

```sh
cargo test --release -p leanvm_univariate                                    # vectors, Flock, stacks
LEANVM_TRACE=<trace> cargo test --release -p leanvm_univariate --test prove_real -- --ignored --nocapture --test-threads 1
```
