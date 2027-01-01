<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# The provers: how they are measured, their memory

The figures: `AGENTS.md`, "Numbers". At a fixed program, height class and stock rate, a prover change must keep every
proof byte (and so the calldata, the claims, the
gas and every soundness argument): the membership bench prints a proof digest and `v5z::tests::proofs_are_pinned` pins
a toy circuit's; the pipeline prints the Keccak-256s of π1's stream and openings and of π2's stream and openings, and
asserts every pass's proofs against the first's.

## Measuring

`bench.sh` reproduces the EIP draft's benchmarks, membership, recursion Slow-Prover/Low-Gas and recursion
Fast-Prover/High-Gas (leanVM at `XMSS=8` signatures, π2 in D8t and in S32), and ML-DSA-87. It prepares the guest once
(`mobile/e2e/stock-guest`: leanVM `179bd99f`'s unified aggregation guest and signatures, the program and the witness of its execution
in one file), builds unpinned, then runs the four provers `REPEAT` times interleaved and reports medians: the
membership figure is `cargo bench -p quotient --bench membership`'s prover total (one cold proof a run, the index
excluded), each recursion figure the pipeline's total (`tests/pipeline.rs`: U, π1 and π2 with their openings, each run
itself the median of 5 warm passes), ML-DSA-87's `cargo bench -p mldsa_circuit --bench mldsa`'s (each run the median
of 3 proofs, the setup excluded). Then it exports each benchmark's statement with the openings of its claims
(`membership_statement` and `mldsa_statement`, a proof of their own; `recursion_statement`, from the same guest) and
runs `mobile/aggregate` on each `REPEAT` times interleaved (every opening proven in one leanVM proof, the default
memory mode, `LEANVM_NUM_THREADS` threads; each run the median of 5 warm proofs). Then the gas (`gas_report`,
`chain_d8t`, `chain_s32`) and the EIP's table: the prover column is the proof plus the aggregation, each with its
median time and peak memory, then the calldata, the PIOP gas, the claims and the total.

```sh
LEANVM_NUM_THREADS=8 BENCH_PIN="taskset -c 0,2,4,6,8,10,12,14" REPEAT=3 sh bench.sh
```

Hosts and flags: `AGENTS.md`, "Build and test" (`-C target-cpu=native`; the Zen 5 flags where rustc's LLVM crashes).
Phones heat up within one configuration: compare interleaved runs only ([`mobile/PHONES.md`](mobile/PHONES.md)).

## Memory

- **Membership** (`quotient::v5z::prover`): no codeword kept, the openings' rows encoded again; `W`'s words dropped
  through the reduction and made again for its opening (`lean_pcs::open_parts`); each table freed by its opening; `T`
  committed in two parts; `T`'s freed memory returned (`prover_alloc::release`) before `W`'s words are made again; the
  index without a codeword, `σ`'s coset values or `D_u D_v`'s coefficients (the `b` correction is added on `q`'s
  values). The peak is at `T`'s commitment (the index, the quotient's buffers and `T`'s data at once).
- **The recursion** (`leanvm_rec_1::prover::Memory` for π1, `pi2::prover::Memory` for π2): `Low`, the default, keeps
  no codeword of π1's `C1` or `F` (no profile keeps `C2`'s), commits π2's `Q` one part at a time, keeps no π2 codeword
  (the openings' level-0 rows encoded again) and no stack between proofs, and makes `σ` on the extension coset again
  each proof. On the row domain the low-memory prover reads the circuit's 32-bit permutation indices and computes
  their field points as needed, saving one retained field word per position. `Fast` (`PIPELINE_FAST=1`) keeps the
  permutation's field points, the first commitments' codewords for their openings and π2's `Q` stack
  (faster, about twice the peak). A separate thread replays π2's witness while π1 opens its commitments.
  `PIPELINE_FILES` (by default on Android below 3 GiB available) puts the words of π1's `C1`, `C2`
  and `F` (`Memory::Files`) and π2's big tables in file mappings (`Setup::map_files`;
  `pcs_claim::{FileWords, SharedWords}`) so a 4 GB phone can prove. Once π1's witness tables are ready, the pipeline
  releases the stock prover's and witness builder's unused pages in file-backed mode. Low-memory mode does the same
  when the stock trace has at least as many memory words as π2 has positions, as at 400 signatures in S32.
- **`crates/prover_alloc`** (`ProverAlloc`, the provers' global allocator): leanVM's jemalloc, and on Linux the
  allocations of at least `DEFAULT_ARENA_MIB` (2 MiB; `set_arena` changes it) from one reserved range, first fit from
  its lowest address, freed ranges coalesced and kept with their pages; `release()` returns jemalloc's freed pages and
  the arena's free ranges. No arena elsewhere (macOS, non-Linux aarch64). The membership prover runs with the arena off;
  the low-memory pipeline with it on and jemalloc's `retain:false,narenas:1`, so π1's freed buffers serve π2.

## Where the time goes

About 40% of the membership prover is two kernels near their bounds, their counts fixed by the PCS (Merkle leaves and
nodes, codeword sizes): **Keccak-f[1600]** eight states a ZMM (`primitives::hash`, SHAKE256-320 shares its rate; about
100 cycles a permutation a core) and **the additive NTT's butterfly** (leanPCS's encode and `quotient::ntt`, shared by
the membership prover, π1 and π2; `vpclmulqdq`-bound). The rest: the commitments' memory sweeps, a cold proof's first
touches. At 8, 128 and 400 signatures, U uses rate 1/2. π1 uses 1,024 packs and `2^18` gate rows.
π2 uses `2^23` positions in D8t and `2^22` in S32.
At eight signatures, π2 and its openings took about 77% of the chain time in D8t and 62% in S32
(low memory, i9-13900K, `tests/pipeline.rs`, 8 threads, a quiet machine, load 1.5–5.7). π1 and its openings took
0.319 s and 0.269 s in the two folds.
On phones the encode and the trees' SHAKE256 dominate (NEON reductions by table lookup, a NEON + scalar Keccak hybrid,
SHA3's `BCAX` where the core has it).

Measured not to help: keeping every codeword (gigabytes for tens of milliseconds), opening concurrently on OS threads
(π1's three openings: about 0.03 s faster, 300 to 390 MiB more peak).

## The aggregation of the openings

`mobile/aggregate` proves a frame's openings in one leanVM node (leanVM's aggregation, branch `lean-pcs`). Its
prover makes each opening's hints as a task of the pool, rebuilds the low-memory leaves a chunk a task, and has three
memory modes (`--memory full|medium|low|auto`, `pcs::whir::Memory`): every mode gives the same proof bytes.
Measurements: [`mobile/aggregate/README.md`](../mobile/aggregate/README.md).

## One process: the recursion and its aggregation (`mobile/e2e`)

A process that proves once pays two setups that the benchmarks leave out. Each is mostly one thread's work: the
pipeline's per-deployment setup (π1's setup and recorded verifier, π2's compiler, witness plan and setup commitment)
and the aggregation's setup (the parse of the guest that the build embeds). The pipeline reads the stock rate and the execution
sizes from the prepared guest. At eight signatures the setup took 1.48 s in S32 and 1.37 s in D8t
(i9-13900K, 8 threads, load 10.4–36.0, medians of three `per circuit` measurements).
`mobile/e2e` runs U, π1, π2 and the aggregation of the frame's openings in one process and overlaps the setups:

- the guest is parsed on its own thread from the start;
- U's and π1's proofs run while π2's setup is made (`Pipeline::new_proving`).

```sh
LEANVM_GUEST=<prepared guest> [PI2_ROWS=32] e2e [--repeat N] [--memory full|medium|low] [--fast] [--once] [--sequential]
```

It times the first proof from the process's start, then `--repeat` warm proofs. It prints the pipeline's four
Keccak-256 prints and the aggregate proof's. They are the separate path's (`tests/pipeline.rs`; `recursion_statement`,
then `aggregate`). `--sequential` is the baseline: the setups and the proofs one after the other, as the two processes
do. `--once` proves once, then frees the pipeline's tables and pages before the aggregation, so the peak is the
larger step's (for a phone of 4 GB, with `--memory low`).

From the process's start to the end of the first proof, at eight signatures with `--memory low --once`, the overlap
took 2.548 s in D8t and 1.841 s in S32. With U's and π1's proofs after π2's setup, it took 2.893 s and 2.018 s. The
process peak was 1.86 GB and 1.75 GB, against 1.90 GB and 1.71 GB (i9-13900K, 8 threads, three interleaved cold runs
each, medians, load 3.3–4.6).

Without `--once`, the process keeps the pipeline's tables while it aggregates. The pipeline builds its artifacts at each
start (π1's setup, its recorded verifier and the cell of each witness word, π2's plan, adapted circuit, verifier
specification, digest, IV and calls, `σ`'s words and their commitment). The aggregation parses its guest once in each
process.

## Checks of the fast paths

`pcs_claim`'s options on `lean_pcs` (lanes' shapes, codeword kept or not, a commitment in parts, its first
lane) against its dense commitment and opening, byte for byte (`lean_pcs::tests`, `tests/lean_pcs_reference.rs`,
`tests/review_deployed_layouts.rs`); the pins above. The workspace's tests also run with
`CARGO_PROFILE_RELEASE_DEBUG_ASSERTIONS=true CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=true`, three excepted: tests that
hand a prover a false claim or other words, which its debug assertions refuse first (`pcs_claim`'s
`changed_openings_are_rejected`, `leanvm_rec_2`'s `v8_attacks`), and an overflow in `leanvm_statement`'s
`writer_and_channel_agree`.
