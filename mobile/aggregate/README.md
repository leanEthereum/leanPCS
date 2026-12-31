# The benchmarks' openings, aggregated by leanVM

What the block's recursive proof does for the benchmarks' proof frames: one leanVM proof that every opening of their
leanPCS statements is valid. The transaction carries a frame; its PIOP contract returns a statement, the
`pcs_statement` of its claims; leanVM's guest verifies each claim's opening and attests the statement.

- **Export**: a benchmark's statement with the openings of its claims, as one file
  (`pcs_claim::lean_pcs::statement_file`): the 40-byte statement, then the number of claims, then each claim's bytes
  and its opening's, each after its length (`u32`, little-endian). The statement is what the contract returns,
  computed by running it on the proof's input in EIP-8141's pure context.
  - membership (3 claims): `crates/membership/evm/examples/membership_statement.rs`;
  - recursion Slow-Prover/Low-Gas and Fast-Prover/High-Gas (6 claims each: π1's three, then π2's three):
    `crates/leanvm/rec/examples/recursion_statement.rs`, on an 8-signature trace, `PI2_ROWS=32` for
    Fast-Prover/High-Gas.
- **Aggregate** (this directory): leanVM's aggregation (branch `lean-pcs-zk-for-free` at `6a633f64`, vendored in
  [`crates/upstream`](../../crates/upstream/README.md)), called as leanVM's API `lean_vm` calls it, with the
  provers' allocator (`prover_alloc`). It checks each opening with leanVM's `lean_pcs_verifier::verify` and each
  file's statement with its `statement` (byte-equal: the contracts' statement is the one leanVM attests), proves
  every file's statement in one node of `aggregation::aggregate` (no signatures, no children), verifies the proof,
  and prints its size and Keccak-256, the time (the setup apart, the median of the warm proofs after a cold one) and
  the peak resident memory. A node takes at most 64 openings (`RAW_PCS_WEIGHT`). The proof is the same in every
  memory mode. Its guest is leanVM `6a633f64`'s but for `h40`, SHAKE256-320 since 2026-12-25, leanPCS's commitment
  without an out-of-domain answer since 2026-12-28, and the level-0 leaves of leanVM's pull request 1289 since
  2026-12-30 (below), so its proofs are no longer leanVM's.

```sh
RUSTFLAGS="-C target-cpu=native" cargo run --release -p evm --example membership_statement -- membership.pcs
LEANVM_TRACE=<trace> RUSTFLAGS="-C target-cpu=native" cargo run --release -p leanvm_rec --example recursion_statement -- a.pcs
PI2_ROWS=32 LEANVM_TRACE=<trace> RUSTFLAGS="-C target-cpu=native" cargo run --release -p leanvm_rec --example recursion_statement -- b.pcs
RUSTFLAGS="-C target-cpu=native" cargo build --release --locked -p aggregate
taskset -c 0-7 target/release/aggregate --threads 8 --repeat 5 membership.pcs b.pcs   # one node, two statements
BENCH=aggregate NDK=/path/to/android-ndk-r27c sh mobile/android/build.sh               # -> aggregate_base (Android)
```

`bench.sh` does both for each benchmark, one statement a node, and reports the proof plus its aggregation as the EIP
draft's prover time ([`docs/prover.md`](../../docs/prover.md)).

Options: `--threads N` (0, the default: leanVM's count), `--repeat N` (warm proofs, 5), `--memory
full|medium|low|auto` (`dispatch::TieredProver::set_memory`, `full` by default: the same proof, a lower peak, slower;
[`crates/upstream/README.md`](../../crates/upstream/README.md)); `--low-memory` is `--memory low`, `--log-inv-rate R`
(1, the default, to 4: a smaller proof, slower), `--keep I,J,...` (a measurement: only those openings of each file,
under their own statement). `BENCH_TRACING=1` prints the last proof's trace tree. The first proof's line gives the
guest's rows by table: the aggregation's cost is a step function of them, since its tables are padded to powers of
two. `medium` is for phones of 8 GB (3.7 GB available), `low` for those of 4 GB; `auto` picks by `MemAvailable`:
`full` from 6 GiB, `medium` from 3.5 GiB, else `low`.

x86 (AMD Ryzen 7 PRO 8700GE, 8 threads, `taskset -c 0-7`; 2026-12-24, before `h40`'s SHAKE256, below; medians of 5
interleaved runs, each the median of 3 warm proofs; Fast-Prover/High-Gas one run; the process's peak resident memory).
Every mode gives the same proof bytes. The current figures: AGENTS.md, "Numbers".

| | Membership (3 openings) | Recursion, Slow-Prover/Low-Gas (6) | Recursion, Fast-Prover/High-Gas (6) |
|---|---|---|---|
| `full` (default) | 0.47 s, 2.20 GB | 0.89 s, 4.14 GB | 0.85 s, 4.15 GB |
| `medium` | 0.53 s, 1.52 GB | 0.97 s, 2.81 GB | 0.96 s, 2.80 GB |
| `low` | 0.62 s, **0.88 GB** | 1.17 s, **1.54 GB** | 1.16 s, **1.54 GB** |

The host was shared with other jobs during these runs: the runs of one configuration spread by up to 15%.

**`h40` by SHAKE256-320** (2026-12-25; [`crates/upstream`](../../crates/upstream/README.md)): one SHAKE256 sponge
a claim's hash and the statement's, in place of two Keccak-256 last blocks. The guest runs 55 to 115 cycles and 4 to 7
`KECCAK` rows fewer on the three statements (2,065,128 cycles to 2,065,023 for Slow-Prover/Low-Gas), and no table's
padded size changes, so the times are the same within the host's noise. AMD EPYC 9355P, 8 threads (`taskset -c
0-7`), medians of 6 interleaved runs before and after, each the median of 5 warm proofs, statements of the same
openings:

| | Membership (3 openings) | Slow-Prover/Low-Gas (6) | Fast-Prover/High-Gas, the block fold (6) |
|---|---|---|---|
| `full` | 0.256 s (0.253 before) | 0.456 s (0.458) | 0.454 s (0.506; fastest runs 0.452 and 0.449) |
| `medium` | 0.287 s (0.280; fastest 0.278 and 0.279) | 0.524 s (0.512; fastest 0.510 and 0.508) | 0.509 s (0.518) |
| `low` | 0.363 s (0.364) | 0.699 s (0.677; fastest 0.680 and 0.672) | 0.679 s (0.674) |
| proof | 312,616 B | 325,680 B | 325,616 B |

The peak resident memory is unchanged (2.20 / 4.15 / 4.14 GB in `full`, 0.88 / 1.55 / 1.55 GB in `low`).

**No out-of-domain answer: leanPCS's level 0 in the unique-decoding regime** (2026-12-28;
[`crates/upstream`](../../crates/upstream/README.md)): a claim loses its 24-byte answer and an opening its `epsilon`,
but level 0 opens 345 rows (287–292 before), so the guest runs about 10–12% more cycles an opening. Apple M4 Max, 8
threads, `full` (`bench.sh`, medians of 3 interleaved runs, each the median of 5 warm proofs): membership 0.464 s,
Slow-Prover/Low-Gas 0.881 s, Fast-Prover/High-Gas 0.881 s, ML-DSA-87 0.464 s (0.44 / 0.82 / 0.82 / 0.43 s before);
proofs 319,304 / 332,912 / 332,176 / 318,280 B; peak 2.61 / 4.91 / 4.91 / 2.61 GB (ML-DSA-87's circuit then on `2^23`
rows).

**A level-0 leaf is the committed lanes, lane 0 first** (2026-12-30, as leanVM's pull request 1289;
[`crates/upstream`](../../crates/upstream/README.md)): leanPCS's leaves list their 64 lanes from lane 0, and the
aggregate proof's own are the lanes its stack fills (38 of 64 on these statements). The guest runs the same
instructions an opening: the statements' cycles move by 0.14% at most (ML-DSA-87's 1,165,273 to 1,166,860), their
openings being other bytes, whose paths meet elsewhere (membership's proof draws its masks afresh, so its count moves
by 0.05% from one run to the next). No
table's padded size changes, and a leaf of 38 lanes is three Keccak-f blocks as before (its 26 lanes of zeros held one
whole block, absorbed once for all leaves). AMD EPYC 9355P, 8 threads (`taskset -c 0-7`), `full`, 13 interleaved runs
before (`main` at `102871508`, ML-DSA-87's circuit on `2^22` rows) and after, each the median of 5 warm proofs on its
own code's statements; the host was shared with other jobs, so the fastest run, then the runs' median (ML-DSA-87's of
24 more runs, the order alternating: its 13 gave 0.248 s, 0.252 s and 0.251 s, 0.258 s):

| | Membership (3 openings) | Slow-Prover/Low-Gas (6) | Fast-Prover/High-Gas (6) | ML-DSA-87 (3) |
|---|---|---|---|---|
| before | 0.254 s, 0.259 s | 0.459 s, 0.478 s | 0.456 s, 0.476 s | 0.249 s, 0.256 s |
| after | 0.253 s, 0.260 s | 0.459 s, 0.478 s | 0.454 s, 0.475 s | 0.250 s, 0.257 s |
| peak memory, before and after | 2.34 GB | 4.46 GB | 4.45 GB | 2.33 GB |

The recursion and its aggregation in one process, their setups overlapped (from a cold start, the same proofs):
[`mobile/e2e`](../e2e/src/main.rs), [`docs/prover.md`](../../docs/prover.md). `BENCH=e2e sh mobile/android/build.sh`
builds it for Android.
