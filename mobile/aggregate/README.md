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
    `crates/leanvm/rec_2/examples/recursion_statement.rs`, on a prepared guest of 8 signatures (`LEANVM_GUEST`),
    `PI2_ROWS=32` for Fast-Prover/High-Gas.
- **Aggregate** (this directory): leanVM's aggregation (branch `lean-pcs`), called as leanVM's API `lean_vm` calls
  it, with the provers' allocator (`prover_alloc`). It checks each opening with leanVM's `lean_pcs::verify` and each
  file's statement with its `statement` (byte-equal: the contracts' statement is the one leanVM attests), proves
  the file's statement in one node of `aggregation::aggregate` (no signatures, no children), verifies the proof,
  and prints its size and Keccak-256, the time (the setup apart, the median of the warm proofs after a cold one) and
  the peak resident memory. A node takes one statement of at most 64 openings (`lean_pcs::MAX_CLAIMS_PER_STATEMENT`).
  More statements need parent nodes, which this binary does not build. The proof is the same in every memory mode.
  Its guest is leanVM's. The build of leanVM's `aggregation` crate (a git dependency) embeds the compiled guest. Its
  build script takes `guest/compiled.txt` from the checkout if it has the hash in `guest/digests.txt`, else downloads
  `guest-<digest>.txt` from the release `compiled-guests` of leanVM's GitHub repository and checks its hash, else
  compiles the guest with Lean. At run time the process only parses the embedded guest.

```sh
RUSTFLAGS="-C target-cpu=native" cargo run --release -p evm --example membership_statement -- membership.pcs
LEANVM_GUEST=<prepared guest> RUSTFLAGS="-C target-cpu=native" cargo run --release -p leanvm_rec_2 --example recursion_statement -- a.pcs
PI2_ROWS=32 LEANVM_GUEST=<prepared guest> RUSTFLAGS="-C target-cpu=native" cargo run --release -p leanvm_rec_2 --example recursion_statement -- b.pcs
RUSTFLAGS="-C target-cpu=native" cargo build --release --locked -p aggregate
taskset -c 0-7 target/release/aggregate --threads 8 --repeat 5 membership.pcs         # one node, one statement
BENCH=aggregate NDK=/path/to/android-ndk-r27c sh mobile/android/build.sh               # -> aggregate_base (Android)
```

`bench.sh` does both for each benchmark, one statement a node, and reports the proof plus its aggregation as the EIP
draft's prover time ([`docs/prover.md`](../../docs/prover.md)).

Options: `--threads N` (0, the default: leanVM's count), `--repeat N` (warm proofs, 5), `--memory
full|medium|low|auto` (`dispatch::TieredProver::set_memory`, `full` by default: the same proof, a lower peak, slower);
`--low-memory` is `--memory low`, `--log-inv-rate R`
(1, the default, to 4: a smaller proof, slower), `--keep I,J,...` (a measurement: only those openings of each file,
under their own statement). `BENCH_TRACING=1` prints the last proof's trace tree. The first proof's line gives the
guest's rows by table: the aggregation's cost is a step function of them, since its tables are padded to powers of
two. `medium` is for phones of 8 GB (3.7 GB available), `low` for those of 4 GB; `auto` picks by `MemAvailable`:
`full` from 6 GiB, `medium` from 3.5 GiB, else `low`.

leanVM's guest at the pin in `Cargo.toml`, on x86 (Intel Core i9-13900K, 8 threads; the median of 3 interleaved
rounds on a quiet host, each the median of 5 warm proofs; the process's peak resident memory). Every mode gives the
same proof bytes.

| | Membership (3 openings) | Slow-Prover/Low-Gas (6) | Fast-Prover/High-Gas (6) | ML-DSA-87 (3) |
|---|---|---|---|---|
| `full` (default) | 0.435 s, 1.87 GiB | 0.801 s, 3.58 GiB | 0.796 s, 3.58 GiB | 0.421 s, 1.86 GiB |
| `medium` | 0.481 s, 1.37 GiB | 0.894 s, 2.58 GiB | 0.889 s, 2.57 GiB | 0.468 s, 1.36 GiB |
| `low` | 0.538 s, **0.69 GiB** | 0.997 s, **1.19 GiB** | 0.990 s, **1.18 GiB** | 0.524 s, **0.68 GiB** |
| proof | 342,048 B | 354,584 B | 354,232 B | 340,384 B |
| guest cycles | 1,051,849 | 1,983,294 | 1,964,255 | 1,018,116 |

On the same host and in the same run leanVM's guest takes 27% to 30% less time and has a peak 19% to 24% lower in
each mode against the guest vendored then (leanVM `6a633f64`'s, the figures below). For membership the guest vendored then runs 1,202,079 cycles and commits
39,682,048 words, where leanVM's guest commits 30,375,936. Its proof is smaller (318,408 B), because its stack is
`2^26` words with 38 of 64 lanes in use, where leanVM's guest has `2^25` with 58, and each opened row carries the
lanes in use. On macOS in the `low` mode the opposite holds for the
recursions (Apple M2 Pro, leanVM's guest on upstream `main` at `4747573c`): the peak is 3.36 and 3.41 GiB, against
2.83 and 2.81 GiB for the guest vendored then.

x86 (AMD Ryzen 7 PRO 8700GE, 8 threads, `taskset -c 0-7`; 2026-12-24, the guest vendored then, before `h40`'s
SHAKE256, below; medians of 5 interleaved runs, each the median of 3 warm proofs; Fast-Prover/High-Gas one run; the
process's peak resident memory). Every mode gives the same proof bytes. The current figures are in the table above.

| | Membership (3 openings) | Recursion, Slow-Prover/Low-Gas (6) | Recursion, Fast-Prover/High-Gas (6) |
|---|---|---|---|
| `full` (default) | 0.47 s, 2.20 GB | 0.89 s, 4.14 GB | 0.85 s, 4.15 GB |
| `medium` | 0.53 s, 1.52 GB | 0.97 s, 2.81 GB | 0.96 s, 2.80 GB |
| `low` | 0.62 s, **0.88 GB** | 1.17 s, **1.54 GB** | 1.16 s, **1.54 GB** |

The host was shared with other jobs during these runs: the runs of one configuration spread by up to 15%.

**`h40` by SHAKE256-320** (2026-12-25; the guest vendored then, leanVM `6a633f64`'s): one SHAKE256 sponge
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
the guest vendored then): a claim loses its 24-byte answer and an opening its `epsilon`,
but level 0 opens 345 rows (287–292 before), so the guest runs about 10–12% more cycles an opening. Apple M4 Max, 8
threads, `full` (`bench.sh`, medians of 3 interleaved runs, each the median of 5 warm proofs): membership 0.464 s,
Slow-Prover/Low-Gas 0.881 s, Fast-Prover/High-Gas 0.881 s, ML-DSA-87 0.464 s (0.44 / 0.82 / 0.82 / 0.43 s before);
proofs 319,304 / 332,912 / 332,176 / 318,280 B; peak 2.61 / 4.91 / 4.91 / 2.61 GB (ML-DSA-87's circuit then on `2^23`
rows).

**A level-0 leaf is the committed lanes, lane 0 first** (2026-12-30, as leanVM's pull request 1289;
the guest vendored then): leanPCS's leaves list their 64 lanes from lane 0, and the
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
