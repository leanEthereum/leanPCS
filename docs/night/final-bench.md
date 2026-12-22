# Final benchmark of the night: baseline `4689893f` against `night-opt` `49b857f3`

**Status (2026-12-21).** A measurement of 2026-12-19, before the list hash, the proof frame and `crates/whir`'s
removal: its gas rows are of the frame-of-claims model (history), its prover rows `crates/whir`'s. Current figures:
`AGENTS.md`, "Numbers".

Tag `finalbench`. Both commits built from `git archive` copies with the same flags, binaries copied to the
benchmark hosts; 8 threads (`LEANVM_NUM_THREADS=8`), `taskset -c 0-7` (Intel Core Ultra 7 265: its 8 P-cores; AMD EPYC 9355P: 8 cores),
**5 runs of each, interleaved, medians** (the recursion pipeline's run is itself the median of 3
warm passes, `PIPELINE_REPEAT=3`). AVX2 build (Core Ultra, Arrow Lake): `-C target-cpu=x86-64-v3 -C
target-feature=+pclmulqdq,+vpclmulqdq,+gfni,+aes`. AVX-512 build (EPYC, Zen 5): the AGENTS.md flags. Gas and calldata
from `gas_report` and `real_end_to_end` (same on any host). Memory: the benchmark's own peak and
`/usr/bin/time -v` max RSS agree for membership; for the pipeline, "peak RSS" is the warm passes' resident peak as the
test prints it. Night-opt defaults to its low-memory pipeline; `PIPELINE_FAST=1` is its fast mode.

## ZK Merkle membership (v5z → v5c)

"prover total" is the bench's witness .. openings (the setup index, 0.34 s, is built once and excluded, as in the
baseline's figure).

| | baseline 4689893f | night-opt 49b857f3 |
|---|---|---|
| Core Ultra AVX2, prover total | 2.313 s | **2.071 s** |
| Core Ultra reduction / openings | 1.210 / 1.088 s | 1.192 / 0.864 s |
| EPYC AVX-512, prover total | 1.041 s | 1.066 s |
| EPYC reduction / openings | 0.554 / 0.475 s | 0.596 / 0.458 s |
| peak memory (both hosts; max RSS) | 4.34 GiB (4.34) | **2.39 GiB (2.39)** |
| calldata | 337 B (3 zero) | **313 B** (2 zero) |
| gas, floor-bound, with frame and PCS gas | 37,312 | **35,776** |
| execution gas / standard / PIOP's frame alone | 16,305 / 31,597 / 21,661 | 16,232 / 31,152 / 21,216 |
| contract code, deployment gas | 4,977 B, 1,173,668 | 4,912 B, 1,159,671 |
| revealed field elements | 8 | 7 |

AVX2: -10.5% time, -45% memory. AVX-512: +2.4% time (reduction 0.554 -> 0.596 s, openings faster), -45% memory.

## leanVM by recursion (128 signatures, trace -> π1-rec4 -> π2 -> openings)

Phases are medians over the 5 runs of each run's median of 3 warm passes; the total is the pipeline's, with the
π2 witness replay overlapping the π1 openings (so it is not the sum of the rows).

| | baseline 4689893f | night-opt, default (low memory) | night-opt, `PIPELINE_FAST=1` |
|---|---|---|---|
| **Core Ultra AVX2** π1-rec4 proof | 1.932 s | 1.497 s | 1.500 s |
| π1-rec4 openings | 0.411 s | 0.494 s | 0.419 s |
| π2 proof | 1.403 s | 1.340 s | 1.102 s |
| π2 openings | 1.128 s | 0.746 s | 0.661 s |
| **Core Ultra total** | 4.879 s | **4.081 s** (-16%) | **3.683 s** (-25%) |
| Core Ultra warm resident peak (max RSS of the process) | 15.82 GB (15.45) | **4.04 GB** (4.01) | 9.68 GB (11.18) |
| Core Ultra live peak, warm pass | n/a (not printed) | 3.58 GB | 7.65 GB |
| **EPYC AVX-512** π1-rec4 proof | 0.852 s | 0.859 s | 0.877 s |
| π1-rec4 openings | 0.188 s | 0.275 s | 0.195 s |
| π2 proof | 0.712 s | 0.640 s | 0.569 s |
| π2 openings | 0.533 s | 0.409 s | 0.314 s |
| **EPYC total** | 2.289 s | **2.183 s** (-5%) | **1.956 s** (-15%) |
| EPYC warm resident peak | 15.76 GB (15.39) | 4.04 GB (4.01) | 9.69 GB (11.20) |

| | baseline 4689893f | night-opt |
|---|---|---|
| calldata | 593 B (2 zero) | **377 B** (1 zero) |
| PCS claims (π1's 3 + π2's) | 7 | 6 |
| frame of PCS claims, pcs_gas | 281 B, 12,000 | 241 B, 11,000 |
| execution gas (verifying build) | 34,345 | 21,932 |
| standard / floor, PIOP alone | 43,809 / 37,952 | 27,952 / 24,128 |
| standard / floor with frame and pcs_gas | 60,293 / 67,936 | 42,796 / 50,552 |
| **gas** | 67,936 | **50,552** (-25.6%) |
| π2 circuit | D16v | D8t |
| contract code | 15,539 B | 9,936 B |
| in-test (EPYC AVX-512) π2 prove+open, peak RSS of that test | 0.8 + 0.5 s, 12.28 GB | 0.4 + 0.3 s, 8.11 GB |
| π2's openings (W, setup, Q ...) | 396,024 / 414,160 / 485,088 / 487,048 B | 396,864 / 395,664 / 485,928 B |

## Notes

- Spread across the 5 runs is under 1% for every figure except the pipeline's fast-mode RSS (9.2 to 9.7 GB, the
  allocator's timing); the Core Ultra's load average (4 to 5) is the benchmark's own 8 threads.
- The low-memory defaults cost: membership on AVX-512 (+2.4%), π1's openings in the low-memory pipeline
  (+0.08 s on both hosts, recovered in fast mode). On AVX2 both are net wins.
- The `time -v` max RSS of the fast pipeline (11.2 GB) is above the warm-pass peak (9.7 GB): it includes the
  first, cold pass and the per-circuit setup.
- All gas figures exclude the 21,000 base and the frame's per-frame costs, as in AGENTS.md.
