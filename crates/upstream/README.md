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
| `bench_harness` | `bench_harness` | the benches' and tests' harness: peak memory, the trace tree |

## Changes against upstream

- **Removed: what this repository does not reach** (2026-12-21):
  - the crate `isa`: its `pretty_f64`, which `bench_harness`'s trace tree prints its percentages with, is now private
    to `bench_harness/src/trace.rs`;
  - the benches of `keccak256`, `lean_pcs_prover` and `pcs`, and the dev-dependencies only they used (`pcs` keeps
    `allocator` for `mobile-benchmark`'s `examples/ntt_bench.rs`);
  - `bench_harness`'s timing (`Plan`, `Timing`, `env_usize`, `bencher_json`): `peak_rss_bytes` and the trace tree
    are left.
- `formal/`: the three Lean files of leanVM's `formal/` that tests read (`Spec/Prover/Run.lean`,
  `Spec/Schemes/LeanPcsVerifier.lean`, `Spec/Verifier/Parameters.lean`), copied unchanged but for leanPCS's tables
  below; the three paths to them (`fiat_shamir_prover`'s `src/lib.rs`, `lean_pcs_verifier`'s and `verifier`'s
  `tests/whir_table/main.rs`) point here.
- **leanPCS's WHIR shape** (2026-12-20): after level 0 the domain shrinks by 4 bits instead of 3 (level 1 at rate
  1/8 instead of 1/16), and every later level folds 5 variables instead of 4; level 0 is leanVM's (64 lanes, rate
  1/2). `verifier`'s `whir.rs` gains `Ladder` and `WhirConfig::with_ladder` (`WhirConfig::new` is `with_ladder` on
  `LEANVM_LADDER`, its constants: leanVM's own WHIR and table are unchanged); `lean_pcs_verifier`'s `LADDER` is
  leanPCS's, which `config` and the `whir_table` search read; `WHIR_QUERIES` and `WHIR_FOLD_GRINDING` are the
  search's output at that shape, as are `Spec/Schemes/LeanPcsVerifier.lean`'s `queryTable` and `foldGrindingTable`,
  and its `ladder` reads leanPCS's own `ladderShape` (`initialReduction` 4, `subsequentFold` 5, pinned by
  `whir_table`; the file is `formal/LeanPcs`'s, whose proofs state this shape);
  `lean_pcs_prover`'s pinned proof digests are the new proofs' (commitments and claims unchanged). It makes the
  membership prover's deeper levels cheaper (Galaxy S21 about 17.5 to 14.5 s, modelled) for about 2% more Keccak-f
  to verify the openings in leanVM.
