<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# The recursion's prover on AVX2, and its memory (night run `rprov`, 2026-12-19)

The benchmark: `crates/leanvm/rec/tests/pipeline.rs` (trace of 128 signatures → π1-rec4 and its three openings → π2's
witness, proof and four openings; `bench.sh`'s second benchmark). Every change below is a prover change: **the proofs
are the same byte for byte** (the pipeline's pinned prints `6d1721f5 / dd9036d2 / d243bd3e / 9f8beb1a`, π1's stream
the committed `keccak128_rec4.txt`), so calldata, claims and gas are untouched. No format changed.

## 1. Results

h2 (Intel Core Ultra 7 265, Arrow Lake, AVX2 + GFNI + 256-bit VPCLMULQDQ, no AVX-512), 8 P-cores (`taskset -c 0-7`,
`LEANVM_NUM_THREADS=8`), `RUSTFLAGS=-C target-cpu=native`, under `flock /root/night-bench.lock`; each figure a run of
three warm passes (median), runs interleaved with the base (`night-opt`, `4689893f`):

| | base | `b0d28f44` |
|---|---:|---:|
| **total a proof** (3 interleaved runs) | 4.975 / 5.013 / 4.983 s | **4.795 / 4.767 / 4.799 s** (−0.20 s, −4%) |
| π1-rec4, trace to its stream | 2.04 s | 1.73 s |
| π1-rec4's openings | 0.41 s | 0.41 s |
| π2's proof | 1.39 s | 1.40 s |
| π2's openings | 1.13 s | 1.22 s |
| **peak RSS** | **15.8 GB** | **10.8–13.3 GB** (the warm passes; bimodal, §3.2) |
| live peak (bytes allocated, the counting allocator) | 11.6 GB | 9.5 GB |

The AVX2 baseline had not been measured before: **4.98 s and 15.8 GB** (h3, AVX-512: 2.29 s). With round 1 on AVX2
(§2.5, `677f353c`): round 1 a further −0.04 s; one run of three warm passes 4.74 / 4.85 s (π1 1.71 s), warm peak RSS
10.8 GB, against the base's 4.98 s and 15.8 GB in the run before it.

### 1.1 AVX-512 (h3)

The AVX2 changes are behind `cfg(not(avx512…))`; the memory changes (§2.1, §2.4) apply to every target and cost
AVX-512 what they cost AVX2. h3 (AMD EPYC 9355P), `taskset -c 0-7`, its lock, binaries built on h5 with the Zen 5
flags of `AGENTS.md`, 3 interleaved runs of 3 warm passes:

| | base | `b0d28f44` |
|---|---:|---:|
| total a proof | 2.290 / 2.297 / 2.301 s | 2.380 / 2.387 / 2.390 s (+0.09 s, +3.9%) |
| π1 / its openings / π2 / its openings | 0.854 / 0.189 / 0.714 / 0.536 | 0.869 / 0.192 / 0.732 / 0.589 |
| peak RSS | 15.8 GB | 10.2–10.8 GB (the warm passes) |

The +0.09 s are the codewords encoded again in π2's openings (§2.1: +0.055 s) and π2's proof (+0.02 s). On AVX2 the
Flock changes more than pay for them; on AVX-512 they are the price of −5 GB.

## 2. What changed (commits)

### 2.1 `3c1586f0`: the memory profile, `retain:false`, fewer kept codewords

- **The profile** (`tests/memprof/mod.rs`): the pipeline's allocator counts live bytes and their peak per phase, and
  prints the resident set at each phase; `PIPELINE_MEMPROF=1` lists the allocations of at least 32 MiB live at each
  phase's peak with their backtraces (build with `CARGO_PROFILE_RELEASE_DEBUG=line-tables-only`). §3 has what it found.
- **jemalloc's `retain:false`** (read last, through jemalloc 5.3's weak `malloc_conf_2_conf_harder`, so leanVM's
  `allocator` is untouched): 15.8 → 13.0 GB at the same time. A proposal for leanVM's `allocator` (`MALLOC_CONF`).
- **π2's setup and `W` commitments keep their trees alone** (their codewords, 0.54 and 0.27 GB, are encoded again
  for the openings' queried rows: +25 and +16 ms on AVX2), and **π2's `Q` openings keep their level-1 codewords below
  1 GiB as a lone opening does** (`LEAN_LIGERO_BYTES_IN_TURN` removed: 1.6 GB a level-1 codeword, +55 ms for the two).
  Together +0.1 s (2%) for about −2.4 GB live at π2's openings.

### 2.2 `dc5f6b92`: Flock's zerocheck on AVX2, two switches

Flock's zerocheck took 0.91 s on AVX2 against 0.28 s on AVX-512 (3.3×; everything else is about 2×): its kernels are
AVX-512 + GFNI + VBMI, and AVX2 fell back to scalar code.

- **Level 0 at a skip of 3** takes `bit_round_pair_bytes_scaled` (the Mac's: the quads' two lowest eq coordinates in
  four product tables) rather than the scalar table-and-multiply path: 0.31 → 0.21 s.
- **`mul_quad`, `mul_quad_unreduced`** take `primitives`' `mul4` / `mul_unreduced4` on AVX2 with VPCLMULQDQ (two
  products a `vpclmulqdq`) rather than four scalar products: the passes at levels 2 and 4, 0.27 → 0.22 s.

### 2.3 `177554b9`: Flock's bit folds on AVX2 + GFNI

`BitFold::fold_block` on rows of 16 to 128 bytes: 64 rows transposed to byte columns in registers
(`primitives::bits::transpose_bytes16x16_per_lane256`, two rows a register), then `primitives::bit_fold::BitFold::
fold_columns` (GFNI on 256-bit registers: one affine a column and output byte) rather than one table lookup of an
`F192` a byte. The storing pass at level 6: **0.174 → 0.041 s**; level 4: 0.076 → 0.055 s; Flock's zerocheck and
lincheck 0.80 → 0.65 s. Tested by `fold_block_matches_lookup` (rows of 8 to 128 bytes, full and short blocks).

### 2.4 `b0d28f44`: `Q`'s zero slots' pages returned, one arena, the warm passes' RSS

- `pcs_claim::zero_words`: zero by `MADV_DONTNEED` on whole pages (they read as zeros and are resident only once
  written). π2's `Q` stack zeroes its four zero slots so (`G` after `H = x h`, and `S`): 0.5 GB less resident at
  `2^24` positions; its commitment and openings skip those lanes as before (`zero_lanes` reads them as the zero page).
- jemalloc `narenas:1`: π2 runs on its own thread; one arena lets its buffers reuse π1's.
- The pipeline prints the warm passes' resident peak apart: after the first pass and its checks (π2's circuit compiled
  again, outside the timing), jemalloc purged and `VmHWM` reset (`/proc/self/clear_refs`).

### 2.5 Round 1 of Flock's zerocheck on AVX2 + GFNI

`round1_bytes` without AVX-512 (`round1_rows`): the AB rows by the products' tables and the C rows by an 8×8 bit
transpose, as `round1_table`, then the 16 medium positions of a lane as a 16-byte row and 64 rows one `BitFold` (the
column fold of §2.3), weighted four products at a time (`mul_unreduced4`), as the AVX-512 kernel: round 1 0.130 →
0.091 s on h2. Tested against `round1_generic` (`skip::tests::round1_bytes_is_generic`, on AVX2 and AVX-512 builds).

## 3. Where the memory is

### 3.1 Live bytes at each phase's peak (base, `PIPELINE_MEMPROF`, h5)

| phase peak | live | what holds it (≥ 32 MiB) |
|---|---:|---|
| per-circuit setup, kept | 2.0 GB | π2's setup codeword 0.54, `σ`, `κ` on `D` 0.27 + 0.27, setup words 0.27, `σ` on `V` 0.13, π1's `F` codeword and tree 0.17, the witness plan and circuit |
| π2's `Q` stack kept between proofs (`Setup::spare`) | 2.1 GB | live through π1 too |
| π1-rec4 to its stream | 9.7 GB (5.6 its own) | Flock's witness `z, a, b` 3 × 0.54 + its lincheck stripe 0.54, `C1`'s codeword 1.24 and stack 0.62, `C2`'s codeword 0.54–0.69, trees 0.34, the zerocheck's stored tables 3 × 0.2 |
| π2's proof | 8.8 GB | `Q`'s codeword 3.2, its stack 2.1, its tree 0.67 |
| **π2's openings** | **11.6 GB** | `Q`'s codeword 3.2 and stack 2.1, the level-1 codewords 1.6 + 0.8 (in turn), trees 0.67 + 0.34 + 0.17 |

After §2: π1's phase 9.2 GB live (the spare included), π2's openings 9.5 GB. The resident set was 4 GB above the
live peak at the base: jemalloc keeping freed extents it could not reuse (π2 on its own thread, another arena; retained
virtual memory), and π2 writing `Q`'s 0.5 GB of zero slots.

### 3.2 The resident set is bimodal

The same binary gives a warm peak of about 10.8–11.3 GB or about 13.2 GB from run to run (the whole run's, first pass
included, 10.2 GB): whether jemalloc serves the next proof's 2 GB buffers from the extents the last one freed, or maps
new ones. `dirty_decay_ms:2000` makes it 8.8 GB at +0.45 s (the pages faulted again); a purge after each proof would do
the same.

### 3.3 What did not pay (measured on h2)

| knob | memory | time |
|---|---|---|
| `Q`'s codeword not kept (its rows encoded again, replica by replica, for each of its two openings) | −1.9 GB RSS | +0.30 s |
| π1's `C1` codeword not kept (`Config::low_memory`) | −1.2 GB at π1's peak, not at the run's (π2's) | +0.04 s |
| no spare `Q` stack between proofs | −2.1 GB live during π1 only | +0.16 s (2 GB faulted again a proof) |
| `dirty_decay_ms:0` / `2000` | 11.2 / 8.8 GB | +0.77 / +0.45 s |
| `oversize_threshold:0`; `lg_extent_max_active_fit:2`; `narenas:2` | 19.5; 17.1; 13.2 GB | the same |

## 4. Where the time is (AVX2)

`perf` of the base pipeline on h2 (whole run): **Keccak-f (SHAKE256-320 leaves and nodes) 28.6%**, the `whir` NTT's
radix-8 layers 9.6%, the quotient crate's transforms 10.8%, Flock 13–20% (now about 7%), π2's numerators on the coset
3.1%. AVX2 against AVX-512 per phase: the transforms and commitments about 2.0–2.2×, π2's numerators 1.2×, Flock's
zerocheck 3.3× (now 2.3×).

## 5. What next

Memory (the goal is ≤ 4 GiB; the run's peak is π2's openings, then π1's phase):

1. **Open `Q` from its codeword, not its stack** (−2.1 GB at π2's openings, the spare gone too). The openings read the
   stack only for the lane rounds (each lane's inner product with the claim's `eq` on positions, the out-of-domain one
   known from the commitment) and the collapse `Σ_b c_b lane_b`, then for the level-0 rows (kept). Replica 0 of the
   codeword is a fixed invertible transform `N` of each lane, so `⟨lane_b, e⟩ = ⟨replica0_b, N^{-T} e⟩` (one transposed
   transform of `e`, `2^22` `F192`, a claim) and the collapse is `N^{-1}(Σ_b c_b replica0_b)` (one inverse transform of
   `2^22` `F192`). `P(t)` needs `P`'s slot (128 MB) kept. Prover-only, the same proofs; estimate +0.05 s on AVX2.
2. Then π1's `C1` codeword not kept (−1.2 GB, +0.04 s) and no spare (§3.3).
3. **π2's slots reordered so that the four zero slots come last** (a π2 format change: the verifier reads `Q`'s slots by
   their bits): `Q`'s stack is then 12 slots, 1.5 GB, whose commitment is that of its leading lanes. Left to `rgas`,
   which changes π2.
4. `σ`, `κ` on `D` (0.54 GB, kept for the prover's life) made again each proof: +0.07 s on AVX2. Flock's `a = Az`,
   `b = Bz` (1.1 GB in π1) recomputed in its bit passes rather than stored: a Flock change.

Time on AVX2:

1. **Keccak-f, 28.6% of AVX2's time**: leanVM's `keccak256` runs four states a YMM register, spilling (16 registers;
   400 moves to 970 ALU operations in the hot loop). Interleaving one or two scalar states (Lion Cove's integer ports
   are idle meanwhile; `rorx`, `andn`) is the one idea left that could move it by 1.3× or more: a leanVM change.
2. Flock: round 1's rows are transposed byte by byte (`round1_rows`; 0.09 s against AVX-512's 0.03 s); the level-2
   pass (4-byte rows, 0.15 s); level 0 (0.21 s) by an AVX2 port of `bytes_lanes` (gathers and `vpclmulqdq` on YMM)
   against the scaled tables.
3. π2's openings (1.2 s): its level-1 commitments (0.22 + 0.11 + … s an opening) are mostly hashing.

