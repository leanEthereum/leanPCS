# leanVM, vendored

leanVM's crates this repository builds on, copied unchanged from [leanVM](https://github.com/leanEthereum/leanVM),
branch `lean-pcs-zk-for-free`, commit `10a632c8554e5152299b1c6fa61f9b54863a2fc4` (MIT OR Apache-2.0,
[`LICENSE-MIT`](LICENSE-MIT), [`LICENSE-APACHE`](LICENSE-APACHE); Copyright (c) 2026 leanEthereum), in leanVM's own
layout (`crates/<x>` there is `crates/upstream/<x>` here), so that they can be changed here. Each change against
upstream is listed below.

| Crate | Path | Used for |
|---|---|---|
| `primitives` | `prover/primitives` | the provers' fields, kernels, multilinear helpers, bit transposes, streaming stores |
| `parallel` | `prover/parallel` | the provers' thread pool |
| `keccak256` | `keccak256` | Keccak-256 and the trees' batched SHAKE256 |
| `pcs` | `prover/pcs` | WHIR's prover (under `lean_pcs_prover`; `pcs_claim`'s masked-layout tests) |
| `lean_pcs_prover`, `lean_pcs_verifier` | `lean_pcs/{prover,verifier}` | leanPCS: every commitment and opening, and their reference check |
| `fiat_shamir_prover` | `prover/fiat_shamir_prover` | the provers' leanPCS transcript |
| `verifier` | `verifier` | leanPCS's field, transcript and errors (as `leanvm_verifier` in this repository's crates) |
| `allocator` | `allocator` | jemalloc's configuration |
| `bench_harness`, `isa` | `bench_harness`, `isa` | the benches' and tests' harness (`isa`: its dependency) |

## Changes against upstream

- `formal/`: the three Lean files of leanVM's `formal/` that tests read (`Spec/Prover/Run.lean`,
  `Spec/Schemes/LeanPcsVerifier.lean`, `Spec/Verifier/Parameters.lean`), copied unchanged; the three paths to them
  (`fiat_shamir_prover`'s `src/lib.rs`, `lean_pcs_verifier`'s and `verifier`'s `tests/whir_table/main.rs`) point here.
