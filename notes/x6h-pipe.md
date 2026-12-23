<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# `x6h-pipe`: the recursion end to end as a system (π1, π2, the aggregation), the same proofs

Base: `zk-with-basic-WHIR` `7e391f8e`, benchmark 2 at 8 leanXMSS signatures (2.a, D8t; 2.b, S32 with the sumcheck
fold). The question: with no protocol change (every proof byte and so the gas unchanged), what does the pipeline gain
as a system: overlapping independent work, reusing setups, memory traffic, scheduling. **Nothing here changes a proof**:
the pipeline's four prints (`42060b4b`, `6b89896b`, `e5f59ace`, `40dee505` at 2.b) and the aggregate proof's
(`e50b14a8`, 331,760 B) are the baseline's in every mode, `leanvm_rec`'s tests pass, and `pi2_real`'s pins at 8
signatures hold (D8t 570 B, 41,480 gas; S32 906 B, 62,984 gas).

## 0. Result

- **A warm proof has nothing to overlap**: at 8 threads the pipeline keeps 7.5 of 8 cores busy from its first
  millisecond to its last (§1), and the aggregation all but 80 ms of its 0.87 s. The warm end-to-end time is the sum
  of its parts (2.b: 1.14 + 0.85 = 1.99 s on the Core Ultra), unchanged here.
- **A process that proves once pays two setups the benchmarks leave out**, each about as long as the proof it serves
  and each one thread's work: π2's per-circuit setup (the compiler, the witness plan, the setup commitment: 1.04 s at
  2.b, 1.65 s at 2.a) and the aggregation guest's compilation (1.00 s). From the process's start to the aggregate
  proof, 2.b takes 4.19 s, of which the warm proof is 1.99 s.
- **`mobile/e2e` runs the recursion and its aggregation in one process and overlaps the setups** (§2): the guest
  compiles on its own thread from the start, π1's proof runs while π2's setup is made, and the witness plan is made
  while the setup commitment is. Medians of 5 interleaved cold runs (a new process each), 8 threads, `taskset -c 0-7`:

| from the process's start to the aggregate proof | sequential | overlapped | |
|---|---:|---:|---:|
| 2.b, the Core Ultra | 4.185 s | **2.813 s** | −32.8% |
| 2.a, the Core Ultra | 5.507 s | **3.939 s** | −28.5% |
| 2.b, low-memory aggregation, the Core Ultra | 4.436 s | **3.079 s** | −30.6% |
| 2.b, the Ryzen | 5.285 s | **3.620 s** | −31.5% |
| 2.a, the Ryzen | 6.961 s | **4.838 s** | −30.5% |
| 2.b, low-memory aggregation, the Ryzen (3 runs) | 6.561 s | **4.730 s** | −27.9% |

  "Sequential" is the same binary with `--sequential`: π2's setup, the proof, the guest's compilation, the
  aggregation, one after the other, as the benchmarks' two processes do. Gas, frames, proofs: unchanged (2.a 570 B,
  41,480; 2.b 906 B, 62,984).
- Status: measured on x86 (both hosts shared with other runs; medians of interleaved runs). Not run on a phone; §4
  estimates.

## 1. The timeline at 8 threads

The process's on-CPU time sampled every 2 ms (the threads' `schedstat`), 20 ms buckets, the Core Ultra, 2.b:

- **The pipeline, a warm pass (1.19 s)**: 7.5 cores busy on average (7.47–7.60 over four passes), 5 to 8 in every
  bucket; no serial phase (π1 to
  its stream 0.140 s, its openings 0.071 s, π2's proof 0.715 s, its openings 0.261 s). π2's witness replay (4 ms) and
  the Fiat–Shamir are invisible. So nothing waits for a core that another step could have used: overlapping π1's
  openings with π2's proof, or π2's openings with one another, only reorders a saturated machine (measured before:
  `docs/prover.md`). The big allocations are already on huge pages (`prover_alloc`'s arena and jemalloc both ask for
  them) and already reused between steps (a cold pass is 1.20 s against 1.19 s warm).
- **The aggregation, a warm proof (0.87 s, 7 openings, full memory)**: about 80 ms at one core at its start (the
  node's witness from the openings, then the guest's execution), then 7 to 8 cores. That serial start is 9% of the
  aggregation and 4% of the end-to-end time. Branch `x5h-e2e` already makes the openings' witness in parallel
  (55 → 11 ms on the Ryzen); the guest's execution needs every opening, the last of which (`Q`'s) is the last thing
  the pipeline makes, so it cannot start early without a resumable executor. Not done: an estimated 30 ms at most.
- **The setups**: one core each. π2's (1.04 s at 2.b): the compiler's `Builder::finish_keeping` about 0.30 s, the
  plan (`WitnessPlan::of`) about 0.36 s, then the adapted circuit, its digest (0.11 s of serial Keccak), the spec and
  `σ`'s commitment 0.23 s. The guest's (1.00 s): leanVM's compiler, of which 22% the verifier's portable `clmul` and 8%
  its Keccak-f (the guest's baked constants), not parsing.

## 2. One process, the setups overlapped

`mobile/e2e` (`LEANVM_TRACE=<trace> e2e [--repeat N] [--low-memory] [--fast] [--once] [--sequential]`, `PI2_ROWS=32`
for 2.b) is the pipeline (`leanvm_rec::pipeline`) and then `mobile/aggregate`'s node on the pass's claims and
openings, in memory (no statement file). It times the first proof from the process's start, then warm proofs. The
checks (π2's contract returns the statement; the openings verify; the aggregate proof verifies and attests the
statement) are outside the timing.

What is overlapped, and why it is safe (the three are independent computations with the same results):

1. **The guest's compilation on its own thread from the start** (`aggregate::compile_guest`: leanVM's
   `unified_guest`, a `OnceLock`). It ends (1.07 s) before the pipeline does, so the aggregation never waits for it.
2. **π1's proof while π2's per-circuit setup is made** (`Pipeline::new_proving`): π1 needs only its own side of the
   setup (the trace placed, `F`'s commitment, the recorded verifier: 0.04 s); its proof (0.21 s on the pool) hides
   under π2's setup. π2's part of a proof (`Pipeline::prove2`, shared with `Pipeline::prove`) then runs on π1's
   stream.
3. **The witness plan while the rest of π2's setup is made** (`WitnessPlan::compile_with`): once the circuit is
   compiled, its plan (and the check that the plan replays the compilation) and what the setup makes of the circuit
   (adapted form, spec, `σ`'s commitment, digest, IV) do not depend on each other. π2's setup: 1.04 → 0.85 s at 2.b,
   1.65 → 1.28 s at 2.a.

The Core Ultra, 2.b, one run's breakdown (seconds from the process's start):

| | sequential | overlapped |
|---|---:|---:|
| π1's side of the setup | 0.04 | 0.05 |
| π2's setup done | 1.08 | 0.90 |
| the guest compiled | 3.25 (1.00 s, after the proof) | 1.07 (hidden) |
| π1 and π2 proved | 2.23 | 1.88 |
| the aggregate proof | 4.17 | 2.81 |

What remains on the overlapped path is π2's setup (0.85 s on one core, six cores idle), the proof (0.97 s) and the
aggregation (0.93 s cold, 0.85 s warm). `Pipeline::new` and `Pipeline::prove` compute what they did (the pipeline's
test is unchanged: 1.186 s before, 1.178–1.200 s after).

**Fewer cores.** The setups' threads take cores from the pool where there are few (the Core Ultra, 2.b,
low-memory aggregation, medians of 3 cold runs): on 4 cores and 4 threads 5.995 → 4.585 s (−23.5%); on 2 cores and 2
threads 9.038 → 8.106 s (−10.3%). The gain shrinks with the idle cores it uses, and stays positive at 2.

**Memory.** One process holds the pipeline's tables and pages while it aggregates:

| 2.b, the Core Ultra, peak resident | two processes | `e2e` | `e2e --once` |
|---|---:|---:|---:|
| full-memory aggregation | 1.86 then 4.83 GB | 5.45 GB | 4.89 GB |
| low-memory aggregation | 1.86 then 1.63 GB | 2.09 GB sequential, 2.24–2.31 GB overlapped | 2.08 GB |

`--once` proves once, then frees the pipeline (its setup's tables) and returns its pages (`prover_alloc::release`)
before the aggregation: the peak is the larger step's, for 60 ms (3.138 s against 3.079 s, low memory). The
overlapped low-memory peak without it is 0.2 GB over the sequential one. A phone of 4 GB (1.5–1.7 GB available)
does not hold 2.08 GB: there the pipeline's file mappings (`PIPELINE_FILES`) are still needed, which `e2e` does not
set (`Options::files`).

**`--fast`** (the pipeline's fast provers, codewords kept) under the full-memory aggregation: warm end to end
2.08 → 1.95 s and 2.11 → 1.92 s on the Core Ultra (−6% to −9%), 2.73 → 2.58 s on the Ryzen (medians of 3, a busy
host; −6%), for 0.9 GB more (5.45 → 6.3 GB): the known trade (`PIPELINE_FAST`), now measured with the aggregation in the same process.

## 3. What does not gain

- **Overlapping the warm proof's steps** (π1's openings with π2's proof, the openings on OS threads): the machine is
  saturated (§1); bounded by the 6% of idle core-time, which is spread thinly over the whole pass.
- **Aggregating π1's three openings while π2 proves**: a node proves one statement whole, and its prover needs the
  whole trace; only the openings' witness could be made early (an estimated 35 ms of one core on the Core Ultra for
  six of the seven), which `x5h-e2e` already removes by making it in parallel.
- **Huge pages, page reuse**: already there (§1).
- **jemalloc's `retain:false,narenas:1` in `e2e`** (the pipeline's test sets them): the peak 2.00 → 1.96 GB
  (`--once`, low memory), within the noise in time; not kept.
- **Compiling π2's circuit on π1's real stream to skip the plan in a process that proves once**: the proof could
  start 0.12 s earlier at the price of a second compilation in parallel and a pass without a plan; not done.

## 4. Phones (estimates, not measured)

The phones' figures (PHONES.md) are warm proofs with both setups apart, like the hosts'. A phone app that proves once
from a cold start pays the setups too, unless it ships them. Both are one thread's work, so they scale with a core's
speed, not with the eight cores' (2.b's warm proof is 2.2 times the Core Ultra's on a Galaxy S25, about 7 times on a
Galaxy A56). Assuming one big core at 1.5 times the Core Ultra's time on an S25 and 3 times on an A56 (assumed, not
measured):

| 2.b, from a cold start | sequential | overlapped |
|---|---:|---:|
| Galaxy S25 (warm proof 4.8 s) | 4.8 + 2.1 · 1.5 ≈ 7.9 s | 4.8 + 0.9 · 1.5 ≈ 6.2 s (−22%) |
| Galaxy A56 (warm proof 14.6 s) | 14.6 + 2.1 · 3 ≈ 20.9 s | 14.6 + 0.9 · 3 ≈ 17.3 s (−17%) |

The saving is the two setups' serial time less π2's critical path: about 1.2 s of the Core Ultra's time, so 1.8 s
(S25) to 3.7 s (A56) under that assumption; a little less where the setups' threads take a big core from the pool
(§2, fewer cores). `BENCH=e2e sh mobile/android/build.sh` builds it (the script's branch is not yet run).

## 5. Next

- **Ship the per-circuit artifacts** (π2's plan, adapted circuit and `σ`'s commitment; the compiled guest): they
  depend on the program and the shape only. That removes π2's 0.85 s from the cold path (2.81 → about 2.0 s at 2.b on
  the Core Ultra, the warm figure) and needs a serialization of `WitnessPlan`, `Circuit`, `Setup` and leanVM's
  `Program`, each checked against its digest on load.
- **π2's setup itself**: `WitnessPlan::of` and `Builder::finish_keeping` are serial passes over the circuit's
  positions with `HashMap<u32, _>` lookups under SipHash and a serial Keccak digest; their per-permutation loops are
  independent but for the templates' deduplication. Worth about 0.3 s of the cold path.
- **Run `e2e` on the phones** (the cold figure and `--once`'s peak), with the pipeline's file mappings on 4 GB.
- `x5h-e2e`'s aggregation changes (parallel witness, the medium memory mode) compose with this: they touch leanVM's
  vendored crates and `mobile/aggregate`'s driver, not the pipeline.
