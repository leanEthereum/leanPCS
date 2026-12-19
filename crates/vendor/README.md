# Vendored code

- `leanvm-c445e3d5/`: leanVM (https://github.com/leanEthereum/leanVM) commit `c445e3d5`'s `primitives`, `parallel`
  and `pcs`: the fields and their kernels, Keccak-256 and SHAKE256-320 (SIMD), the thread pool, and the WHIR prover
  with this repository's lane tensors, low-memory paths and speedups; and `allocator`, its `bench`'s jemalloc
  configuration (`src/allocator.rs`) as a crate of its own. Package names as upstream. The prover emits
  leanPCS's commitments and openings (leanVM `7ded2a60`): its trees are SHAKE256-320 (`pcs::transcript`), its
  transcript is `7ded2a60`'s `fiat_shamir_prover` (`primitives::transcript`).
- `flock-42422001/`: leanVM commit `42422001`'s Flock prover (`crates/flock`), package `flock`, ported onto
  `leanvm-c445e3d5/`'s `primitives`, `parallel` and `pcs`. What it uses of `42422001`'s own `primitives` and `pcs` that
  `c445e3d5` lacks is copied into it (`src/field`, `src/lagrange.rs`, `src/ntt`); its transcript is a trait
  (`src/transcript.rs`, new here). Its BLAKE2s block is not vendored; the Keccak-f block (`src/keccak.rs`) and the skip
  zerocheck (`src/zerocheck/skip.rs`) are new here.

**Removed** (2026-12-18), once both lines ran on leanPCS: `c445e3d5`'s own PCS (its 128-bit profile and soundness
analysis in `pcs/src/whir_config.rs`, `config_for_rate`, its transcript and proof format, its Keccak-256 trees and
pruned paths), the unused `pcs` modules (`ring_switch`, `stack_open`, `tensor_algebra`) and benches; and three
crates, replaced by leanVM `7ded2a60`'s, git dependencies at that commit: `verifier` (by `7ded2a60`'s `verifier`,
`leanvm_verifier` here), `fiat_shamir` (by `fiat_shamir_prover`, a little faster: 1.070 s against 1.075 s for the
membership prover, 2.388 s against 2.402 s for the pipeline) and `bench` (by `bench_harness`, but for its allocator).

**Kept**, against `7ded2a60`'s equivalents (its `stable_prover/{primitives,parallel,pcs}`, restructured since):
`pcs` is this repository's prover (lane tensors on a weight never written out, batched openings, compact and zero
lanes, low-memory commitments and openings: [`../../docs/PERF_PROVER.md`](../../docs/PERF_PROVER.md)), none of which
`stable_pcs` has; `primitives` carries its field kernels (`F192` x4/x8 lanes, `mul_unreduced`), SIMD Keccak and
SHAKE256-320 batches (`hash_many_from_state`, zero-prefix states), `bits`, `stream` and `test_rng`, which every prover
here is written on (`stable_primitives` has another lane API and its Keccak in the `keccak256` crate); `parallel` has
the pinning (`topology`), `SendPtr`, `affine` and the chunked iterators those provers use, which `stable_parallel`
lacks; `flock-42422001` is π1's prover, which `7ded2a60` does not have; `allocator` (32 lines) because `7ded2a60`'s
also puts jemalloc's metadata on huge pages (`metadata_thp:auto`), which raised the pipeline's peak memory by about
0.02 GB (median 15.79 GB against 15.77, five interleaved runs on h4), for the same times.

Files are as upstream but for what their header lists; [`../../AGENTS.md`](../../AGENTS.md) has the details.
