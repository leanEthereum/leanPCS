# Vendored code

- `leanvm-c445e3d5/pcs`: leanVM (https://github.com/leanEthereum/leanVM) commit `c445e3d5`'s WHIR prover, with this
  repository's lane tensors, low-memory paths and speedups. It emits leanPCS's commitments and openings (leanVM
  `7ded2a60`): its trees are SHAKE256-320 (`pcs::transcript`, `src/sponge.rs`), its transcript is `7ded2a60`'s
  `fiat_shamir_prover` (`primitives::transcript`).
- `flock-42422001/`: leanVM commit `42422001`'s Flock prover (`crates/flock`), package `flock`, ported onto leanVM's
  `primitives` and `parallel` and `leanvm-c445e3d5/pcs`. What it uses of `42422001`'s own `primitives` and `pcs` that
  they lack is copied into it (`src/field`, `src/lagrange.rs`, `src/ntt`); its transcript is a trait
  (`src/transcript.rs`, new here). Its BLAKE2s block is not vendored; the Keccak-f block (`src/keccak.rs`) and the skip
  zerocheck (`src/zerocheck/skip.rs`) are new here.

The provers' base (`primitives`, `parallel`, `allocator`) is leanVM `7ded2a60`'s, git dependencies (its optimized
tree's `experimental_primitives` and `experimental_parallel`, and `allocator`); `c445e3d5`'s copies, vendored here
until 2026-12-18, are removed. What `pcs` keeps of `c445e3d5`'s `primitives`: the batched SHAKE256-320 continued from a
sponge state (`src/sponge.rs`), which `keccak256` lacks.

**Kept**, against leanVM's own WHIR provers: `pcs` is this repository's prover (lane tensors on a weight never written
out, batched openings, compact and zero lanes, low-memory commitments and openings:
[`../../docs/PERF_PROVER.md`](../../docs/PERF_PROVER.md)); `flock-42422001` is π1's prover, which leanVM no longer has.

Files are as upstream but for what their header lists; [`../../AGENTS.md`](../../AGENTS.md) has the details.
