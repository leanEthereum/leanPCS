# The commitments' encode on the Galaxy S21

What the encode of leanPCS's commitments (`crates/upstream/prover/pcs/src/ntt`) does differently on the phone, and why.
The proofs are the same (digest `85e92d224768f48d`, on the phone and under qemu-aarch64); the x86 prover is unchanged
(an AMD EPYC 9575F, 8 threads, medians of 5: 1.064-1.065 s before, 1.066-1.067 s after).

## What the S21 is bound by

One baseline run with `BENCH_TRACING=1` and `simpleperf stat` (Device Farm, 8 threads, 20.5 s):

- The commitments are most of the time: `T`'s 7.6 s, `W`'s 1.8 s, the deeper levels' extension encodes 5.5 s
  (`T`'s level 1 alone 2.4 s), the openings' rebuilds 1.4 s.
- The big cores run at about two thirds of their top clock (A78 1.62 of 2.42 GHz, X1 1.86 of 2.84) with an IPC of 2.5
  (A78) and 3.5 (X1); the L3 refills come to about 1.7 GB/s. The phone is bound by its power budget and by compute,
  not by DRAM bandwidth: what pays is fewer instructions.
- Cycles: Keccak (the trees) 34%, the NTT's butterflies 33%, `Stage::fill` 5% (7% after the changes below: its
  reads are a cache line a 4 KiB page, a TLB miss each).

## Changes

1. **The NEON product's reduction by a lookup** (`kernels.rs`, `neon::reduce_pair_tbl`, now the default `NTT_RED=tbl`
   off macOS). `q_i = H_i * 0x1B` by PMULL2 straight from the products (no zip first), its high word `O_i < 8`, and
   `O_i * 0x1B` by one `TBL`: twelve instructions a two-lane butterfly without EOR3, where the shift fold takes
   seventeen. One Cortex-A78, an L2-resident encode (`ntt_bench`, `2^9 x 48`, rate 1/2): 0.41 ms -> 0.29 ms (-29%);
   Cortex-A55 1.59 -> 1.39 ms; eight threads, `2^19 x 48`: 212 -> 178 ms.
2. **The padding lanes are not transformed** (`Plan::pad`, `run_layers_skipping`). A lane-major message of `n` lanes
   is encoded in rows of `n` rounded up to 8 words, the first ones zero (`W`: 42 in 48, `T`: 35 in 40). The NEON
   sweeps leave out the words a mask says are zero (writing zeros where a sweep copies), in the gathered passes' stage
   rows and in the deep pass: about 8% of the base encodes' butterflies.
3. **Sweeps that prune** (`layers.rs`, `live_radix`). When only some rows are wanted (a commitment in parts, an
   opening's rebuild), a sweep fuses only layers whose blocks are all live, so a dead block is skipped one layer
   earlier: `T`'s parts compute 12 layers' worth a coset instead of 14.
4. **Small tasks for unequal cores** (`stage.rs`, `octet_tasks`, aarch64 only). A lane-major gathered pass (and an
   opening's rebuild) takes one octet of lanes of a residue batch a task, not all of them: a task of `T` took 0.3 s on
   an A55, which the last task of a pass made every big core wait for.
5. Software prefetch of the strided reads of `Stage::fill` and of a gathered pass's rows (aarch64 only): no measurable
   effect, kept as harmless.

Tried and dropped: a smaller deep sub-block for the A78's 512 KiB L2 (2^16 words: the W-like encode 364 -> 392 ms);
transparent huge pages through jemalloc's `thp:always` on Android (18.2 -> 20.4 s: the kernel gives few huge pages and
the faults cost more).

## Numbers (S21, Device Farm, 8 threads, `REPEAT=1`, interleaved in one job)

| job | baseline (mobile-benchmark `8bf39430`) | this branch |
|---|---|---|
| j4 (1 + 2 + 3 + 5) | 18.12, 18.48, 19.22 | 16.81, 17.57, 17.78, 18.09, 18.40 |
| j5 (all) | 18.22, 18.20, 18.78 | 16.93, 17.29, 17.85 |
| j6 (all; a slower device) | (27.59), 21.92, 22.87 | 22.69, 21.39, 21.18 |

About -1.0 s (-5.5%); run-to-run noise about 0.5 s, the phone slowing as it heats up.

**`T` in one part a coset** (`v5z::prover::T_PARTS = 1`, its own commit): `T`'s codeword encoded by halves, not in two
parts a half, saves two passes over its 1.1 GiB message (the gathered pass's fills) and two layers' worth of
butterflies a coset. j6: 20.33, 20.64, 20.53 s, -0.8 s more; peak memory 2.9 GiB against 2.5 (x86 max RSS 3,053,640 KB
against 2,540,252), under the 3.0 GiB cap but close to it; x86 prover 1.077 -> 1.039 s.
