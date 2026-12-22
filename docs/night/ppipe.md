<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# The recursion's pipeline on phones: threads, overlap, memory (2026-12-22)

The benchmark: `crates/leanvm/rec/tests/pipeline.rs` at 8 signatures (leanVM's trace of `--xmss 8`, π2 still at
`2^24` positions), its warm passes' median `total` unless said. Nothing here changes a proof: the provers' code is
untouched, the pipeline checks every pass's proofs against the first's, and the phones' are x86's byte for byte.
Phones on AWS Device Farm (S25: SM8750, 6 × 3.53 GHz + 2 × 4.47 GHz Oryon, 12 GB; A56: Exynos 1580, 4 × A720 +
4 × A520, 8 GB; S21: SM8350, X1 + 3 × A78 + 4 × A55, 8 GB). x86: Intel Core Ultra 7 265, `taskset -c 0-7`.

## 1. Where the time goes

x86, 8 threads, low memory: **1.97–2.04 s**: π1 to its stream 0.15, π1's openings 0.08 (π2's witness replayed
meanwhile, 0.01), π2's proof 1.38 (`W` 0.10, `h` 0.12, `q` on the extension coset 0.53, `Q`'s table and commitment
0.61), π2's openings 0.44 (`Q` 0.35). π2 is 90% of it at 8 signatures: its circuit is `2^24` positions whatever π1's
size. The phones take 2.7× (S25), 7.5–8× (A56, S21) as long, π2's proof and `Q`'s opening a larger share.

## 2. Thermal state first

The S25 and S21 throttle within one configuration: the S21 went from 37 °C to 66 °C during its first (80 s), and the
same binary and settings took 15.99 s first, 17.90 s last; on the S25, back-to-back runs drift 20–35%. Comparisons
below are interleaved, with 40 s idle between runs where marked. One consequence: on the S25 the arena on Android
(`dc0a1200`) is **no faster** (A/B interleaved, 40 s apart: 5.43 / 5.52 / 5.54 / 5.58 s without, 5.37 / 5.48 / 5.56 s
with); what it buys is memory, 4.26 → 3.37 GB resident. The cold first pass (printed apart now: a phone's single
proof) is as fast as the warm ones: S25 5.16–5.31 s, A56 14.7–17.2 s.

## 3. Threads on big.LITTLE

| Threads | A56 (cool throughout) | S21 (hot after the first) |
|---|---|---|
| 8 | 15.93, 15.94 | 15.99 (cool), 17.90 (hot) |
| 7 | 15.72 | 18.46 |
| 6 | 15.39 | 18.86 |
| 4 on the big cores (`taskset f0`) | **14.64** | 18.02 |
| 4 unpinned | 14.78 | 20.93 |

On the A56 the A520s slow the dispatches' ends: 4 threads on the A720s are 8% faster than 8. On the S21 the A55s
still add throughput: a default pool sized to the cores of at least half the largest `cpu_capacity` (S21: 325 for
the A55s, 828 and 1024; S25: 765 and 1024, all kept), kept on them by `sched_setaffinity` (branch
`swarm-pipeline-topology-rejected`), took **20.4–21.7 s against 18.0–18.1 s** for 8 threads, interleaved, 40 s
apart, at 44–48 °C (the earlier 18.02 against 17.90 s was at 61–66 °C, throttled to the same speed). No rule on
`cpu_capacity` fits both phones (the A56's capacities were not read): **rejected; the default stays every core**. An
app may pin 4 threads to the big cores on the A56 (`LEANVM_NUM_THREADS=4`, `taskset`): 15.9 → 14.6 s.

## 4. Overlap

π2's proof not waiting for π1's openings (a switch, removed: no gain): x86 1.98 vs 1.97 s (4 interleaved rounds), A56 16.03
vs 15.93 s, S21 17.93 vs 17.90 s (hot). The two provers share one pool whose dispatches serialize; π1's openings are
4% of the total. Kept as a switch, rejected.

## 5. Memory mode

The fast provers (`PIPELINE_FAST`: `Q`'s codeword and stack kept, `σ` on the extension coset kept) on the S25,
interleaved: **4.61 / 4.69 s** against 5.37–5.56 s low-memory (−15%), resident 6.34 GB against 3.37, no swap (6.7 GB
available before, 1.48 GB at the least). x86: 1.71 against 2.04 s, 6.6 GB. On the 8 GB phones (3.7 GB available)
only the low-memory provers fit: 3.4 GB resident, at least 1.0–1.1 GB left available, swap used ≤ 8 MB. So the
pipeline runs the fast provers on Android when `MemAvailable` is at least 6 GiB (`PIPELINE_LOW` to refuse); x86's
default stays low-memory. `Q` in four parts and four sub-cosets: −0.17 GB live, −0.25 GB resident, +0.15 s on x86
(rejected). Clearing π2's `Q` stack each low-memory proof (a parallel pass over 1.5 GB, ≤ 36 ms on x86) could be
skipped, but `leanvm_rec` forbids `unsafe`: left.

## 6. The per-circuit setup

Outside the timed total (π1's `F` and recorded verifier, π2's circuit, witness plan, spec, setup commitment, IV):
x86 1.56 s, S25 1.6–2.7 s, A56 3.8–4.2 s, S21 3.6–5.9 s (thermal), of which compiling π2's circuit and its plan is
two thirds. It depends on the shape alone: an app computes it once and caches it (about 0.5 GB: the adapted circuit
0.2 GB, the plan 0.05 GB, `σ` on `V` and the setup's words 0.27 GB; not implemented), or recomputes it per launch.

## 7. Per phone (8 signatures, low memory unless said)

| | before (8 threads) | after (defaults) |
|---|---|---|
| S25 | 5.4–5.6 s, 3.4 GB | 4.6–4.7 s (fast, 6.3 GB) |
| A56 | 15.9 s, 3.4 GB | unchanged; 14.6 s with 4 threads on the A720s |
| S21 | 16.0 s cool, 17.9–18.1 s warm | unchanged (8 threads, low memory) |
