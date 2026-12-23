<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# The provers: how they are measured, their memory

The figures: `AGENTS.md`, "Numbers". A prover change must keep every proof byte (and so the calldata, the claims, the
gas and every soundness argument): the membership bench prints a proof digest and `v5z::tests::proofs_are_pinned` pins
a toy circuit's; the pipeline asserts the Keccak-256 prints of π1's stream and openings and π2's stream and openings
(`REFERENCE_PRINTS`), and every pass's proofs against the first's; `pi2_real.rs` pins π2's proofs.

## Measuring

`bench.sh` reproduces the EIP draft's benchmarks: 1 (membership), 2.a and 2.b (leanVM at `XMSS=8` signatures, D8t
and S32). It writes leanVM `9d50c92a3`'s trace once (patched by `dump_keccak/apply.sh`), builds unpinned, then runs
the three provers `REPEAT` times interleaved and reports medians: the membership figure is
`cargo bench -p quotient --bench membership`'s prover total (one cold proof a run, the index excluded), the leanVM
figure the pipeline's total (`tests/pipeline.rs`, each run itself the median of 5 warm passes). Then the gas
(`gas_report`, `real_end_to_end`) and the EIP's table, whose prover column is the median plus 0.1 s a PCS claim (the
client's aggregation).

```sh
LEANVM_NUM_THREADS=8 BENCH_PIN="taskset -c 0-7" REPEAT=5 sh bench.sh
```

Hosts and flags: `AGENTS.md`, "Build and test" (`-C target-cpu=native`; the Zen 5 flags where rustc's LLVM crashes).
Phones heat up within one configuration: compare interleaved runs only ([`mobile/PHONES.md`](mobile/PHONES.md)).

## Memory

- **Membership** (`quotient::v5z::prover`): no codeword kept, the openings'
  rows encoded again; `W`'s words dropped through the reduction and made again for its opening
  (`lean_pcs::open_parts`); each table freed by its opening; `T` committed in two parts; `T`'s freed memory returned
  (`prover_alloc::release`) before `W`'s words are made again; the index without a codeword, `σ`'s coset values or
  `D_u D_v`'s coefficients (the `b` correction is added on `q`'s values). The peak is at `T`'s commitment (the index,
  the quotient's buffers and `T`'s data at once).
- **The recursion** (`pi2::prover::Memory`): `Low`, the default, commits `Q` one part at a time, keeps no codeword
  (the openings' level-0 rows encoded again) and no stack between proofs, and makes `σ` on the extension coset again
  each proof; `Fast` (`PIPELINE_FAST=1`) keeps `Q`'s codeword and stack (faster, about three times the memory). π2
  runs on its own thread from π1's stream on: its witness is replayed while π1's openings run. `PIPELINE_FILES` (by
  default on Android below 3 GiB available) puts π2's big tables in file mappings (`Setup::map_files`;
  `pcs_claim::{FileWords, SharedWords}`) so a 4 GB phone can prove.
- **`crates/prover_alloc`** (`ProverAlloc`, the provers' global allocator): leanVM's jemalloc, and on Linux the
  allocations of at least `DEFAULT_ARENA_MIB` (2 MiB; `set_arena` changes it) from one reserved range, first fit from its lowest address,
  freed ranges coalesced and kept with their pages; `release()` returns jemalloc's freed pages and the arena's free
  ranges. No arena elsewhere (macOS, non-Linux aarch64). The membership prover runs with the arena off; the low-memory
  pipeline with it on and jemalloc's `retain:false,narenas:1`, so π1's freed buffers serve π2.

## Where the time goes

About 40% of both provers is two kernels near their bounds, their counts fixed by the PCS (Merkle leaves and nodes,
codeword sizes): **Keccak-f[1600]** eight states a ZMM (`primitives::hash`, SHAKE256-320 shares its rate; about 100
cycles a permutation a core) and **the additive NTT's butterfly** (leanPCS's encode and `quotient::ntt`, shared by the
membership prover, π1 and π2; `vpclmulqdq`-bound). The rest: π2's numerators on the extension coset, Flock's bit
rounds, the commitments' memory sweeps, a cold proof's first touches. At 8 signatures π2 is about 90% of the
recursion's time (its circuit is `2^24` positions whatever π1's size; S32 halves it): `Q`'s commitment and opening
(leanPCS on `11N` words) lead, then `q` on the extension coset. On phones the encode and the trees' SHAKE256 dominate
(NEON reductions by table lookup, a NEON + scalar Keccak hybrid, SHA3's `BCAX` where the core has it).

Measured not to help: overlapping π1's openings with π2's proof (the machine is saturated), keeping every codeword
(gigabytes for tens of milliseconds), opening concurrently on OS threads, a smaller skip than 3 in Flock.

## Checks of the fast paths

`pcs_claim`'s options on `lean_pcs_prover` (lanes' shapes, codeword kept or not, a commitment in parts) against its
dense commitment and opening, byte for byte (`lean_pcs::tests`, `tests/lean_pcs_reference.rs`,
`tests/review_deployed_layouts.rs`); Flock's skip kernels against the generic ones and leanVM's at skip 6
(`tests/flock_skip.rs`); the pins above. The workspace's tests also run with
`CARGO_PROFILE_RELEASE_DEBUG_ASSERTIONS=true CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=true`.
