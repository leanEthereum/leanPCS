<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# The provers: how they are measured, their memory

The figures: `AGENTS.md`, "Numbers". A prover change must keep every proof byte (and so the calldata, the claims, the
gas and every soundness argument): the membership bench prints a proof digest and `v5z::tests::proofs_are_pinned` pins
a toy circuit's; the pipeline asserts the Keccak-256 prints of π1's stream and openings and π2's stream and openings
(`REFERENCE_PRINTS`), and every pass's proofs against the first's; `pi2_real.rs` pins π2's proofs.

## Measuring

`bench.sh` reproduces the EIP draft's benchmarks, membership, recursion Slow-Prover/Low-Gas and recursion
Fast-Prover/High-Gas (leanVM at `XMSS=8` signatures, π2 in D8t and in S32), and ML-DSA-87. It writes leanVM
`9d50c92a3`'s trace once (patched by `dump_keccak/apply.sh`), builds unpinned, then runs the four provers `REPEAT` times
interleaved and reports medians: the membership figure is `cargo bench -p quotient --bench membership`'s prover total
(one cold proof a run, the index excluded), each recursion figure the pipeline's total (`tests/pipeline.rs`, each run
itself the median of 5 warm passes), ML-DSA-87's `cargo bench -p mldsa_circuit --bench mldsa`'s (each run the median
of 3 proofs, the setup excluded). Then it exports each benchmark's statement with the openings of its claims
(`membership_statement` and `mldsa_statement`, a proof of their own; `recursion_statement`, from the same trace) and runs `mobile/aggregate` on each `REPEAT` times interleaved
(every opening proven in one leanVM proof, the default memory mode, `LEANVM_NUM_THREADS` threads; each run the median
of 5 warm proofs). Then the gas (`gas_report`, `real_end_to_end`) and the EIP's table: the prover column is the proof
plus the aggregation, each with its median time and peak memory, then the calldata, the PIOP gas, the claims and the
total.

```sh
LEANVM_NUM_THREADS=8 BENCH_PIN="taskset -c 0-7" REPEAT=3 sh bench.sh
```

Hosts and flags: `AGENTS.md`, "Build and test" (`-C target-cpu=native`; the Zen 5 flags where rustc's LLVM crashes).
Phones heat up within one configuration: compare interleaved runs only ([`mobile/PHONES.md`](mobile/PHONES.md)).

## Memory

- **Membership** (`quotient::v5z::prover`): no codeword kept, the openings' rows encoded again; `W`'s words dropped
  through the reduction and made again for its opening (`lean_pcs::open_parts`); each table freed by its opening; `T`
  committed in two parts; `T`'s freed memory returned (`prover_alloc::release`) before `W`'s words are made again; the
  index without a codeword, `σ`'s coset values or `D_u D_v`'s coefficients (the `b` correction is added on `q`'s
  values). The peak is at `T`'s commitment (the index, the quotient's buffers and `T`'s data at once).
- **The recursion** (`pi2::prover::Memory`): `Low`, the default, commits `Q` one part at a time, keeps no codeword
  (the openings' level-0 rows encoded again) and no stack between proofs, and makes `σ` on the extension coset again
  each proof; `Fast` (`PIPELINE_FAST=1`) keeps `Q`'s codeword and stack (faster, about three times the memory). π2
  runs on its own thread from π1's stream on: its witness is replayed while π1's openings run. `PIPELINE_FILES` (by
  default on Android below 3 GiB available) puts π2's big tables in file mappings (`Setup::map_files`;
  `pcs_claim::{FileWords, SharedWords}`) so a 4 GB phone can prove.
- **`crates/prover_alloc`** (`ProverAlloc`, the provers' global allocator): leanVM's jemalloc, and on Linux the
  allocations of at least `DEFAULT_ARENA_MIB` (2 MiB; `set_arena` changes it) from one reserved range, first fit from
  its lowest address, freed ranges coalesced and kept with their pages; `release()` returns jemalloc's freed pages and
  the arena's free ranges. No arena elsewhere (macOS, non-Linux aarch64). The membership prover runs with the arena off;
  the low-memory pipeline with it on and jemalloc's `retain:false,narenas:1`, so π1's freed buffers serve π2.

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

## The aggregation of the openings

`mobile/aggregate` proves a frame's openings in one leanVM node (leanVM `6a633f64`'s aggregation, vendored). Its
prover makes each opening's hints as a task of the pool, rebuilds the low-memory leaves a chunk a task, and has three
memory modes (`--memory full|medium|low|auto`, `pcs::whir::Memory`): every mode gives the same proof bytes.
Measurements: [`mobile/aggregate/README.md`](../mobile/aggregate/README.md); what changed in leanVM's code:
[`crates/upstream/README.md`](../crates/upstream/README.md).

## One process: the recursion and its aggregation (`mobile/e2e`)

A warm proof has nothing to overlap: at 8 threads the pipeline keeps 7.5 of 8 cores busy, and the aggregation keeps them
busy after its first 80 ms. A process that proves once also pays two setups that the benchmarks leave out. Each is
mostly one thread's work: π2's per-circuit setup (the compiler, the witness plan, the setup commitment: about 1.0–1.3 s
at Fast-Prover/High-Gas, 1.6–1.9 s at Slow-Prover/Low-Gas) and the aggregation guest's compilation (about 1.0–1.5 s).
`mobile/e2e` runs π1, π2 and the aggregation of the frame's openings in one process and overlaps the setups:

- the guest compiles on its own thread from the start;
- π1's proof runs while π2's setup is made (`Pipeline::new_proving`);
- the witness plan is made while the setup commitment is (`WitnessPlan::compile_with`).

```sh
LEANVM_TRACE=<trace> [PI2_ROWS=32] e2e [--repeat N] [--memory full|medium|low] [--fast] [--once] [--sequential]
```

It times the first proof from the process's start, then `--repeat` warm proofs. It prints the pipeline's four
Keccak-256 prints and the aggregate proof's. They are the separate path's (`tests/pipeline.rs`; `recursion_statement`,
then `aggregate`). `--sequential` is the baseline: the setups and the proofs one after the other, as the two processes
do. `--once` proves once, then frees the pipeline's tables and pages before the aggregation, so the peak is the
larger step's (for a phone of 4 GB, with `--memory low`).

From the process's start to the aggregate proof, with the full-memory aggregation (8 threads, `taskset -c 0-7`;
medians of 5 interleaved cold runs, a new process each):

| | sequential | overlapped |
|---|---:|---:|
| Fast-Prover/High-Gas, the Ryzen (2026-12-24) | 5.21 s | **3.72 s** (−29%) |
| Slow-Prover/Low-Gas, the Ryzen (2026-12-24) | 6.89 s | **4.90 s** (−29%) |
| Fast-Prover/High-Gas, the Core Ultra (2026-12-23, before the aggregation's speedups) | 4.19 s | **2.81 s** (−33%) |
| Slow-Prover/Low-Gas, the Core Ultra (2026-12-23, before the aggregation's speedups) | 5.51 s | **3.94 s** (−28%) |

One process holds the pipeline's tables while it aggregates. Its peak is 4.9–5.1 GB with the full-memory aggregation.
With the low-memory aggregation on the Core Ultra at Fast-Prover/High-Gas, the peak is 2.09 GB sequential, 2.24–2.31 GB
overlapped and 2.08 GB with `--once`. The gain shrinks with fewer cores: on the Core Ultra at Fast-Prover/High-Gas with
the low-memory aggregation it is −24% on 4 cores and −10% on 2. Shipping the per-circuit artifacts (π2's plan, adapted
circuit and `σ`'s commitment; the compiled guest) would take π2's setup off the cold path. That is not done.

## Checks of the fast paths

`pcs_claim`'s options on `lean_pcs_prover` (lanes' shapes, codeword kept or not, a commitment in parts, its first
lane) against its dense commitment and opening, byte for byte (`lean_pcs::tests`, `tests/lean_pcs_reference.rs`,
`tests/review_deployed_layouts.rs`); Flock's skip kernels against the generic ones and leanVM's at skip 6
(`tests/flock_skip.rs`); the pins above. The workspace's tests also run with
`CARGO_PROFILE_RELEASE_DEBUG_ASSERTIONS=true CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=true`, five excepted: tests that
hand a prover a false claim or other words, which its debug assertions refuse first (`pcs_claim`'s
`changed_openings_are_rejected`, `leanvm_rec`'s `v8_attacks`, `lean_pcs_prover`'s `a_commitment_refuses_other_words`),
an overflow in `leanvm_statement`'s `writer_and_channel_agree`, and a shape's assertion in `pcs`'s
`split_lanes_give_the_plain_encode`.
