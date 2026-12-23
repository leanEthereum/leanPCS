<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# `e2e`: the recursion's end-to-end prover (π1, π2, the aggregation of the openings)

Base: `zk-with-basic-WHIR` `e4725d84`, benchmark 2 at 8 leanXMSS signatures: 2.a (π2 in D8t's rows of 8, 41,480
gas) and 2.b (S32's rows of 32, 78,344 gas). The end-to-end prover is the pipeline (π1-rec4, its three openings,
π2, its three openings: `crates/leanvm/rec/tests/pipeline.rs`) and then the aggregation of the frame's six leanPCS
openings into one leanVM proof (`mobile/aggregate`, leanVM's aggregation vendored in `crates/upstream`). **Nothing
here changes a proof**: the pipeline is untouched, and every aggregate proof is byte-identical to leanVM `6a633f64`'s
(the Keccak-256 of the proof: `ec63983c` membership, `bff06a47` 2.a, `75b32cec` 2.b, in every memory mode).

## 0. Result

Intel Core Ultra 7 265 (8 P-cores, `taskset -c 0-7`, 8 threads), 8 signatures. The pipeline's figure is the median of
its 5 warm passes; the aggregation's (2.b's statement file; 2.a's measures the same) the median of 5 warm proofs, its
setup (the guest's compilation, 1.3 s) apart, from runs of the baseline and the change interleaved, each started on
idle cores (the host was shared: only the rounds whose passes agree within 2% are kept, two of four):

| | before | after |
|---|---:|---:|
| pipeline 2.a / 2.b (unchanged) | 1.97 / 1.17 s | 1.97 / 1.17 s |
| aggregation, full memory (4.49 GB) | 0.810 s | **0.796 s** (−1.7%) |
| aggregation, medium memory (new; 3.15 GB) | (none) | **0.870 s** |
| aggregation, low memory (1.55 GB) | 1.127 s | **0.967 s** (−14%) |
| **2.b end to end**, full / medium / low | 1.98 / – / 2.30 s | **1.97 / 2.04 / 2.14 s** |
| **2.a end to end**, full / medium / low | 2.78 / – / 3.10 s | **2.77 / 2.84 / 2.94 s** |

The aggregation is 40–50% of 2.b's end-to-end time, and its cost is a step function of the number of openings: **a
statement of five claims aggregates 31% faster than one of six** (§2). No protocol of five claims fits the gas cap
(§2.3): what would get there is leanVM's guest taking about 6.5% fewer `MUL` rows an opening (§2.2).

## 1. Where the time goes

**The pipeline** (2.b, the Core Ultra): π1 to its stream 0.142 s, π1's three openings 0.071 s (π2's witness,
0.004–0.014 s, replayed meanwhile), π2's proof 0.722 s, its three openings 0.233 s; 1.17 s. 2.a: π2 1.33 s and its
openings 0.43 s, 1.97 s. π1 and its openings are 18% of 2.b, 11% of 2.a; π2's witness is not on the critical path.

**The aggregation** (one leanVM node, 6 openings; `BENCH_TRACING=1 aggregate …`; an AMD Ryzen 7 PRO 8700GE, the
Ryzen, 8 threads, before the changes of §3; full memory 0.88 s):

| phase | full | low |
|---|---:|---:|
| the node's witness (the openings' hints), one thread | 55 ms | 55 ms |
| the guest's execution (`Execute program`), one thread | 65 ms | 65 ms |
| the trace's columns (`Build witness`) | 25 ms | 25 ms |
| commitment (encode `2^22` × 40 lanes, SHAKE256 tree) | 223 ms | 291 ms |
| bus: leaves and GKR | 131 ms | 485 ms |
| constraints, Keccak reduction | 144 ms | 143 ms |
| WHIR opening (level 1's encode 95 ms) | 235 ms | 302 ms |

On the whole run (`perf`, low memory) about 30% of the cycles are the trees' SHAKE256 (`hash_many_from_state_uninit`)
and 13% the encodes: leanVM's kernels, which the proof fixes. The guest at 6 openings: 2.05M cycles, rows `XOR
491,453`, `MUL 557,935`, `SET 272,623`, `DEREF 538,559`, `JUMP 144,348`, `KECCAK 41,338`; 70.98M words committed.

## 2. The number of claims

### 2.1 The aggregation is a step function of the openings

`aggregate --keep I,J,…` aggregates only some openings of a statement file, under their own statement (a
measurement). 2.b's openings (π1's `C1`, `C2`, `F` at 23 variables; π2's `W` and setup at 23, `Q` at 27), on the
Ryzen, 8 threads, leanVM's code unchanged:

| openings | full | low | peak full / low | `MUL` rows (table) | committed words |
|---|---:|---:|---|---:|---:|
| 6 | 0.881 s | 1.368 s | 4.13 / 1.53 GB | 557,935 (`2^20`) | 70,975,488 |
| 5 (any one dropped) | **0.609 s** | **0.941 s** | 2.96 / 1.10 GB | 466,763 (`2^19`) | 51,314,688 |
| 4 | 0.509 s | 0.750 s | 2.34 / 0.93 GB | 375,704 | 39,682,048 |
| 3 | 0.455 s | 0.666 s | 2.18 / 0.89 GB | 284,410 | 35,749,888 |

(leanVM's code unchanged: the step is in the guest's rows, which §3's changes leave alone.) Six openings put three
of the guest's tables just past a power of two: `MUL` 557,935 > `2^19 = 524,288` (6.4% over),
`DEREF` 538,559 (2.7%), `SET` 272,623 > `2^18` (4.0%); the committed words follow. Five openings are under all three:
**−31% for one claim fewer** (−0.27 s full, −0.43 s low on x86; on the phones, whose aggregation is 2.0 s (S25) to
7.2 s (S21) at 6 openings, about −0.6 to −2.2 s).

### 2.2 What an opening costs the guest

leanVM's `print_pcs_opening_costs` (`PCS_MAX=28`): an opening of `2^n` words, its claim included, in the guest:

| `n` | 16 | 19 | 20 | 22 | 23 | 24 | 26 | 27 | 28 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| cycles (k) | 237 | 279 | 289 | 323 | 329 | 333 | 356 | 379 | 391 |
| `MUL` rows (k) | 68.7 | 79.3 | 81.3 | 89.5 | 91.0 | 91.2 | 97.4 | 102.1 | 105.5 |

An opening costs nearly the same at any size (the 286–292 level-0 queries dominate), so smaller commitments do not
help: π1's three at 19 variables instead of 23 would save 35k `MUL` rows, just the margin, and their sizes are fixed
by the program (`F`, the bytecode) and π1's stacks. **The lever is leanVM's guest**: about 6.5% fewer `MUL` rows an
opening (and 2.7% `DEREF`, 4% `SET`) would aggregate any statement of six claims, both of benchmark 2's, as fast as
five. That is leanVM's to change (the guest is transcribed in its `formal/`), and
the aggregate proofs would change with it.

### 2.3 Fewer claims in the protocol: none within the gas cap

A claim is a commitment opened at one point; leanPCS opens one commitment a claim. Six is the minimum of this
architecture: two rounds of proof commitments in each of π1 and π2 and a setup each.

- **π2's `W` and `Q` in one commitment**: `Q` is computed after `α, γ`, which are drawn from `W`'s root. No.
- **π1's `C1` and `C2`**: `C2` (the product heap and quotients) follows the bus challenges, drawn from `C1`'s root.
  No. `F` cannot join `C1` (SPEC §13: a prover's commitment loses the setup's honesty, `L = 1`).
- **π2's setup into `W`**: the setup's claim is exact only because the setup is honest; in `W` the prover would choose
  it. No.
- **The two setups in one fixed commitment `S = [F; σ]`** (`m + 1` variables): its two claims are at independent
  points (π1's batch point, π2's `t`), so one claim needs a reduction after `t`, in π2's transcript: the restriction
  of `S` to the line through both points, `m + 1` coefficients, about `m · 24` B, and the contract needs π1's point
  and `F`'s value to check it (π1's claims are only hashed in the frame: 23 · 24 B more). About **+1.06 KB of
  calldata, +68,000 gas**: 2.a would pay about 110K, over the 70K cap.
- **π1 with one proof commitment** (the bus by GKR instead of a committed heap) moves the bus into π1's transcript:
  many more Keccak-f in π2's circuit, which is the prover's own lever (`s32gas.md`).
- **π1's claim hashes** (about 18 Keccak-f in π2's circuit) do not change `N`: 2.a is at `2^24` and 2.b at `2^23`
  either way (6.36M of 8.39M positions at 2.b), so dropping them buys no prover time.

## 3. The aggregation's prover: what changed (the same proofs)

In the vendored leanVM (`crates/upstream`, listed in its README):

1. **The openings' hints in parallel** (`aggregation`'s `node.rs`, `hints.rs`): a node built each statement's
   openings' witness one after the other, 55 ms on one thread for six openings; each opening is now a task of the
   pool, assembled in the statement's order (`lean_pcs_opening_hints`, `lean_pcs_statement_hints`): 55 → 11 ms in the
   trace, 0.810 → 0.790 s full and 1.127 → 1.110 s low. The same hints, so the same proof.
2. **The low-memory leaf rebuild a chunk a task** (`lean_vm_core`'s `LeafWindows::build`): a window of `2^18` leaves
   holds a few of the plan's tasks (`2^15` leaves each), so a few threads built it and the others waited; now each
   chunk of `2^11` rows with leaves in the window is a task. The four passes over the windows (levels, rounds 0 and
   1, the fold): 68, 60, 68, 100 ms → 40, 31, 40, 71 ms; low memory 1.110 → 0.983 s. `leaf::tests` checks every
   window's leaves against the stored ones.
3. **Cache-sized folds without streaming stores** (`gkr.rs`, `STREAM_MIN_BYTES`): the GKR's fold publishes its layer
   with streaming stores, right for a layer that leaves the cache before it is read, wrong for a low-memory window's
   (3 MB a tree), read again at once. A layer under 32 MiB is stored as usual: low memory 0.983 → 0.967 s.
4. **A medium memory mode** (`pcs::whir::Memory`, `dispatch::TieredProver::set_memory`, `aggregate --memory
   medium`): level 0 as in low memory (no codeword kept, encoded in two parts a coset), the bus's leaf level and the
   deeper levels' codewords kept as in full memory. Peak 3.15 GB, between full's 4.49 GB and low's 1.55 GB; it is
   what an 8 GB phone (3.7 GB available) can hold, and what leanVM's own low-memory mode was (it keeps no level-0
   codeword over 1 GiB). `lean_vm_core`'s `low_memory` test proves the fixture in the three modes: the same bytes.

What each part of the low-memory mode costs and buys (the Core Ultra, 6 openings, with change 1; full 0.797 s,
4.49 GB):

| kept in low memory | time | peak |
|---|---:|---:|
| nothing (low) | 1.103 s | 1.55 GB |
| the deeper levels' codewords | 1.084 s | 2.00 GB |
| the leaf windows folded once, from round 1 to the fold (half the leaf level) | 1.039 s | 2.21 GB |
| both | 1.034 s | 2.20 GB |
| the bus's leaf level and the deeper codewords (**medium**) | 0.875 s | 3.15 GB |
| level 0's codeword too (full) | 0.797 s | 4.49 GB |

The half-level kept (one rebuild fewer) is not worth its 0.66 GB: not kept.

## 4. Pipelining

- **The aggregation while π2 proves**: the node proves one statement of six claims, its guest's execution reads the
  openings' hints in order, and the leanVM prover needs the whole trace; only the hints of π1's openings could be made
  early, 5 ms after change 1. The serial part left is the guest's execution, 65 ms, which needs every opening.
- **Two nodes** (π1's openings in a child while π2 proves): a statement is attested whole, and a child costs its
  verification in the parent's guest (weight 8,200 against 12,500 an opening). No.
- **π2's proof while π1's openings run**: measured before, no gain (`ppipe.md` §4): one pool, π1's openings 4%.

So the end-to-end time is the sum of its parts; the gains are in the parts.

## 5. Phones (estimates)

Not run on a phone (x86's gains are 2–14%, from the same kernels). PHONES.md's aggregation at 6 openings ran leanVM's
own low-memory mode (2.9 GB peak, before this repository's low mode replaced it on 2026-12-23): S25 2.0 s, A56
6.0 s, S21 7.2 s; this repository's low mode: iPhone 13 8.0 s (2.b), A14 5G 18.0 s.

- **4 GB phones** (low memory): x86's −14% would give the iPhone 13 about 6.9 s (2.b end to end 14.4 → about
  13.3 s) and the A14 5G about 15.5 s (36.0 → about 33.5 s), if their passes over the leaf windows scale as x86's.
  The serial witness (55 ms on x86) weighs more on a phone's slower core.
- **8 GB phones** (3.7 GB available): full memory (4.5 GB) does not fit; `--memory medium` (3.15 GB) is the fastest
  mode that does, 10% under low memory on x86 (0.870 against 0.967 s), and `--memory auto` picks it there.
- **12 GB phones** (the S25, 6.7 GB available): full memory, −1.7%.
- **Fewer claims** (§2) would be worth −31% on every phone: about −0.6 s on the S25, −1.9 s on the A56, −2.2 s on the
  S21, −2.5 s on the iPhone 13.

## 6. What is left

- **leanVM's guest** (§2.2): 6.5% fewer `MUL` rows an opening is the largest end-to-end lever left for six claims
  (−31% of the aggregation, −0.27 s x86, about −2 s on an A56), and leanVM's to make.
- The guest's compilation (the aggregation's setup, 1.27 s on x86) and π2's per-circuit setup (1.25 s) are per
  process: a phone app that proves once pays both; a compiled guest could ship with the app.
- The low-memory mode's three remaining passes over the leaves (40 + 31 + 40 + 71 ms on x86): one more pass saved
  needs half the leaf level kept (0.66 GB, §3) or round 1's message as a polynomial in round 0's challenge (five
  times its work).
