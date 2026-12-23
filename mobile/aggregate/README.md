# The benchmarks' openings, aggregated by leanVM

What the block's recursive proof does for the benchmarks' proof frames: one leanVM proof that every opening of their
leanPCS statements is valid. The transaction carries a frame; its PIOP contract returns a statement, the
`pcs_statement` of its claims; leanVM's guest verifies each claim's opening and attests the statement.

- **Export**: a benchmark's statement with the openings of its claims, as one file
  (`pcs_claim::lean_pcs::statement_file`): the 40-byte statement, then the number of claims, then each claim's bytes
  and its opening's, each after its length (`u32`, little-endian). The statement is what the contract returns,
  computed by running it on the proof's input in EIP-8141's pure context.
  - membership (3 claims): `crates/membership/evm/examples/membership_statement.rs`;
  - leanVM 2.a and 2.b (6 claims: π1's three, then π2's three): `crates/leanvm/rec/examples/recursion_statement.rs`,
    on an 8-signature trace, `PI2_ROWS=32` for 2.b.
- **Aggregate** (this directory): leanVM's aggregation (branch `lean-pcs-zk-for-free` at `6a633f64`, vendored in
  [`crates/upstream`](../../crates/upstream/README.md)), called as leanVM's API `lean_vm` calls it, with the
  provers' allocator (`prover_alloc`). It checks each opening with leanVM's `lean_pcs_verifier::verify` and each
  file's statement with its `statement` (byte-equal: the contracts' statement is the one leanVM attests), proves
  every file's statement in one node of `aggregation::aggregate` (no signatures, no children), verifies the proof,
  and prints its size and Keccak-256, the time (the setup apart, the median of the warm proofs after a cold one) and
  the peak resident memory. A node takes at most 16 openings (`RAW_PCS_WEIGHT`). The proof is byte-identical to
  leanVM `6a633f64`'s, in every memory mode.

```sh
RUSTFLAGS="-C target-cpu=native" cargo run --release -p evm --example membership_statement -- membership.pcs
LEANVM_TRACE=<trace> RUSTFLAGS="-C target-cpu=native" cargo run --release -p leanvm_rec --example recursion_statement -- a.pcs
PI2_ROWS=32 LEANVM_TRACE=<trace> RUSTFLAGS="-C target-cpu=native" cargo run --release -p leanvm_rec --example recursion_statement -- b.pcs
RUSTFLAGS="-C target-cpu=native" cargo build --release --locked -p aggregate
taskset -c 0-7 target/release/aggregate --threads 8 --repeat 5 membership.pcs b.pcs   # one node, two statements
BENCH=aggregate NDK=/path/to/android-ndk-r27c sh mobile/android/build.sh               # -> aggregate_base (Android)
```

Options: `--threads N` (0, the default: leanVM's count), `--repeat N` (warm proofs, 5), `--memory
full|medium|low|auto` (`dispatch::TieredProver::set_memory`, `full` by default: the same proof, a lower peak, slower;
[`crates/upstream/README.md`](../../crates/upstream/README.md)); `--low-memory` is `--memory low`, `--log-inv-rate R`
(1, the default, to 4: a smaller proof, slower), `--keep I,J,...` (a measurement: only those openings of each file,
under their own statement). `BENCH_TRACING=1` prints the last proof's trace tree; the first proof's line gives the
guest's rows by table ([`docs/night/e2e.md`](../../docs/night/e2e.md)). `medium` is for phones of 8 GB (3.7 GB
available), `low` for those of 4 GB; `auto` picks by `MemAvailable`: `full` from 6 GiB, `medium` from 3.5 GiB, else
`low`.

x86 (AMD Ryzen 7 PRO 8700GE, 8 threads, `taskset -c 0-7`; 2026-12-23; the median of 3 warm proofs, the process's peak
resident memory), the same proofs in both modes and as leanVM `6a633f64`'s:

| | Membership (3 openings) | 2.a (6) | 2.b (6) |
|---|---|---|---|
| default | 0.47 s, 2.19 GB | 0.89 s, 4.13 GB | 0.89 s, 4.13 GB |
| `--low-memory` | 0.68 s, **0.88 GB** | 1.38 s, **1.53 GB** | 1.38 s, **1.53 GB** |
| leanVM `6a633f64`'s `--low-memory` (jemalloc) | 0.47 s, 2.27 GB | 0.95 s, 2.92 GB | 0.95 s, 2.92 GB |

Since the prover changes of [`docs/night/e2e.md`](../../docs/night/e2e.md) (2026-12-23; the same proofs), on an Intel
Core Ultra 7 265 (8 P-cores), 2.b: full 0.810 → 0.796 s (4.49 GB), `--memory medium` 0.870 s (3.15 GB), low
1.127 → 0.967 s (1.55 GB). A statement of five openings would aggregate 31% faster than one of six (the same note).
