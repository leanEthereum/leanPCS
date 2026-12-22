<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# The recursion prover's memory toward 4 GiB resident (night run `rmem2`, 2026-12-19)

The benchmark: `crates/leanvm/rec/tests/pipeline.rs` in its default low-memory mode (π1-rec4 and its three
openings, π2v7 on D8t and its openings). Every change here is a prover change: **the proofs are the same byte for
byte** (the pipeline's pins `6d1721f5 / dd9036d2 / 681a57d7 / 412c8976`, π1's stream the committed
`keccak128_rec4.txt`, checked after each change), so calldata, claims, gas and every soundness argument are
untouched; no Lean change is needed.

Base: `night-opt` `d2dad542` (Intel Core Ultra 7 265, AVX2: about 4.1 s; live peak 5.0 GB at π2's openings, resident 1–2 GB above it).
Goal: resident peak ≤ 4 GiB (4.29 GB) at ≤ +5% AVX2 time.

**Status (2026-12-21).** A record. The trimmed trees (§1.1) and the `PIPELINE_TRIM` / `PIPELINE_LIGERO_MB` knobs were
`crates/whir`'s, removed the same night (`nowhir.md`: `lean_pcs_prover` decides what it keeps); the arena (§1.4)
became `crates/prover_alloc` (`mmem2.md`). The sub-cosets and π1's `C2` without its codeword stay. Today's pipeline:
3.98 GB max RSS on the Core Ultra (`nowhir.md`). π2's tables in files for 4 GB phones: `mem2a.md`.

**Result** (Core Ultra, AVX2, 8 P-cores, the pipeline's default low-memory mode): on π2v7 6.0–6.8 → **4.20–4.23 GB** resident
for +2.2% time (§2.3); on π2v8 (`night-opt` since `rgas2`) 6.2–6.6 → **4.09–4.11 GB (3.81 GiB)** for +1.5% (4.00 →
4.06 s, §2.4); 3.97 GB with the stripe made late (+2.4%). The live peak 5.0 → 3.6 GB. The proofs unchanged.

## 1. What changed

### 1.1 Trimmed Merkle trees (`44f060e9`)

`whir::merkle::set_trim_levels(k)` (process-wide, default 0): the trees built `without_leaves` (every `pcs_claim`
commitment: π1's `C1`, `C2`, `F`, π2's `W`, setup, `Q`) and the openings' deeper (Ligero) trees, of at least `2^14`
leaves, store their levels `k ..` alone (`Nodes` with an offset layout; each absorbed block's leaf digests and levels
below `k` are climbed in scratch, level `k` written into the tree). A tree's levels below `k` are `1 - 2^-k` of its
memory: `Q`'s tree (`2^23` leaves) 671 MB allocated / 335 MB resident → 42 MB at `k = 4`; a level-1 tree 335 → 21 MB.

The openings make what is not stored: for each queried position, every leaf of its aligned block of `2^k` leaves
(`transcript::LowNodes::leaves_of`), its row encoded again with the queried rows (`l0_images`, `LigeroWitness::rows`:
a block of 16 consecutive rows lies in one tile of the two-sweep encode, so the re-encode does the same work; with a
kept codeword it is a copy), hashed, and climbed to level `k` (`LowNodes::new`); `ps.open`'s node lookup reads levels
below `k` from those, the rest from the stored tree (`transcript::tree_nodes`, which reads the trimming off the
tree's length). The roots and the openings' bytes are the same: test `merkle::tests::
a_trimmed_tree_is_the_tree_from_its_stored_levels` (k = 1, 3, 4, 6; stored levels and climbed nodes against the
whole tree), and the pipeline's pins. `pcs_claim::release_leaves` leaves a trimmed tree alone.

Fixed after the final review (`fixes3`): an absorbed block of fewer than `2^k` rows (the per-replica
`encode_interleaved_ext` of `ligero_commit_ext_within`, with `PIPELINE_LIGERO_MB=128`; a two-sweep tile below `2^k`
rows at `k = 8`) panicked. Such a block's root now waits in scratch (allocated by the first small block: one digest a
block) until the last block below its level-`k` node climbs them into it; the same roots. Tested by
`pcs_claim`'s `tests/trimmed_trees.rs` (k = 1, 4, 8, the deeper codewords kept or encoded again) and the unit test
above at blocks of 1, 2 and 4 leaves. The sub-cosets' knob `RMEM2_SUBCOSETS`  is now the constant `SUBCOSETS`
(2) in `pi2::prover`, and `RPROV_Q_PARTS` the constant `QUOTIENT_PARTS` (2): library code reads no environment.

The pipeline sets `k = 4` in low-memory mode (`PIPELINE_TRIM`).

### 1.2 π1's `C2` codeword not kept (`44f060e9`)

`Config::low_memory` now also commits `C2` without its codeword (`rtime.md` §4 had it ready): π1's openings −0.69 GB
live for about +25 ms on AVX2. And the pipeline frees π2's witness after its proof in the warm passes (it was kept for
the first pass's check alone): −134 MB at π2's openings.

### 1.3 π2's quotient on sub-cosets (`db38a061`)

`quotient_on_extension` in `Memory::Low` evaluates each coset of `V_m` (of `N = 2^24` points) as two sub-cosets of
`V_{m-1}` (`RMEM2_SUBCOSETS`, default 2): the six columns' values (`w`, `h`'s three limbs, `σ + κ`, `κ`) on one
sub-coset at a time, by `on_coset_prefix_cols` with `e = m - 1` (it folds the `N` coefficients to `N/2` first), the
previous sub-coset's buffers freed before. A row's cells (`i ^ c`, `c < 2^r`) stay inside a sub-coset; the indices
into the buffers are masked by `N/2 - 1`; `Z_V`'s value is the coset's. −0.40 GB at π2's proof.

### 1.4 The big-buffer arena (`db38a061`, `PIPELINE_ARENA=<MiB>`, off by default)

The pipeline's allocator (`tests/memprof`) can serve allocations of at least `PIPELINE_ARENA` MiB from one reserved
range: first fit from the lowest address, 4 KiB granules with a cache-line offset in the first page (as jemalloc's
`cache_oblivious`; huge-page granules without it were measurably slower: buffers in step sharing cache sets), freed
ranges coalesced and **kept with their pages** (no fault on reuse), `PIPELINE_PURGE` returning the free ones after
each proof. `PIPELINE_SMAPS` prints the mappings holding the resident set; each pass's memory lines print the arena's
handed-out bytes and written extent.

## 2. Results

### 2.1 Live peaks by phase (AMD EPYC 9575F, AVX2 build, a warm pass)

| phase | base | trees trimmed, `C2` not kept, witness freed | + sub-cosets |
|---|---:|---:|---:|
| π1's proof to its stream | 4.19 GB | 3.72 | 3.72 |
| π2's witness replayed | 3.38 | 2.07 | 2.07 |
| π1's openings | 4.90 | 3.35 | 3.35 |
| π2's proof | 4.22 | 4.03 | **3.63** |
| π2's openings | 5.07 | 3.82 | 3.82 |
| **the run's live peak** | **5.07** | 4.03 | **3.82** |
| + π2's openings' codewords ≥ 512 MiB encoded again (default) | | | π2's openings 3.22: **3.72** (π1's proof) |

### 2.2 Resident peak (warm passes, `VmHWM`), EPYC 9575F

| allocator | resident | note |
|---|---:|---|
| jemalloc (`retain:false,narenas:1`), base | 6.0–6.2 GB | live 5.07 |
| jemalloc, this branch | 5.25–6.2 GB (bimodal) | live 3.82 |
| arena ≥ 32 MiB | 5.26 GB | 1 GB more in jemalloc's mid-sized extents |
| **arena ≥ 2 MiB** | **4.62–4.64 GB** | arena written extent 4.40 GB, the rest 0.2 GB |
| arena ≥ 2 MiB + purge after each proof | 4.32 GB | the pages faulted again each proof |
| **arena ≥ 2 MiB, π2's level-1 codeword encoded again (the default)** | **4.19 GB** | arena extent 3.95 GB, live 3.72 |
| arena ≥ 2 MiB, best fit | 4.65–4.92 GB | worse than first fit |
| arena ≥ 2 MiB, two arenas split at 100 / 600 MiB | 4.93 / 6.16 GB | worse: each arena fragments on its own |

### 2.3 Core Ultra (AVX2, 8 P-cores, `taskset -c 0-7`, `LEANVM_NUM_THREADS=8`)

Binaries built with `-C target-cpu=x86-64-v3 -C target-feature=+pclmulqdq,+vpclmulqdq,+gfni,+aes`; each line a
run of three warm passes (median), runs interleaved; one outlier run (6.28 s, another benchmark on the host) dropped.
"Resident" is the warm passes' `VmHWM`.

| | time a proof (runs) | resident peak | live peak (by phase: π1, π2's witness, π1's openings, π2's proof, π2's openings) |
|---|---:|---:|---|
| base (`night-opt` `d2dad542`) | 4.071 / 4.062 / 4.030 / 4.127 / 4.113 s | 5.98–6.78 GB | 4.14 / 3.43 / 4.84 / 4.17 / **5.02** |
| **this branch (`e009e064`, the default)** | **4.150 / 4.201 / 4.202 / 4.200 / 4.201 s** | **4.20–4.23 GB (3.93 GiB)** | **3.72** / 2.07 / 3.35 / 3.63 / 3.22 |
| … with `RMEM2_SUBCOSETS=1` | 4.086 / 4.190 / 4.154 | 4.51–4.54 GB | π2's proof 4.03 |
| … with `PIPELINE_TRIM=0` | 4.213 / 4.200 / 4.207 | 4.57–4.74 GB | 4.14 / … / 4.15 / 4.10 / 4.30 |
| arena, no level-1 re-encode (`t7`, `PIPELINE_LIGERO_MB=1024`) | 4.152 / 4.157 | 4.67–4.68 GB | π2's openings 3.82 |
| … and a purge after each proof | 4.170 / 4.264 | 4.34–4.35 GB | |
| arena, every opening's codewords ≥ 512 MiB encoded again | 4.133 / 4.232 | 3.90–3.94 GB | π1's openings 2.73 |
| jemalloc, trees trimmed + sub-cosets + `C2` (`t7`) | 4.193 / 4.110 | 5.35–5.37 GB | |

So: **resident 6.0–6.8 → 4.2 GB (≤ 4 GiB) for +0.09 s (+2.2%)** on AVX2. Per knob, on the Core Ultra: the trimmed trees cost
nothing (π2's proof is even 20 ms faster: less to write); the sub-cosets +0.06 s on π2's proof (the fold to `N/2`
before each sub-coset's transform), for −0.3 GB resident; π1's `C2` +0.03 s on π1's openings; π2's level-1 codeword
encoded again about +0.01 s; the arena about even with jemalloc.

### 2.4 On π2v8 (`rgas2`: the setup `σ` alone, no `κ`; merged as `b77de6ca`)

The same changes on π2v8 (pins `6d1721f5 / dd9036d2 / aa63bde2 / 62302112`, checked), the Core Ultra as in §2.3, three
interleaved runs:

| | time a proof | resident peak | live peak by phase (π1, π2's witness, π1's openings, π2's proof, π2's openings) |
|---|---:|---:|---|
| π2v8 base (`rgas2` `af4cbb3a`) | 3.992 / 4.011 / 3.956 s; idle: 3.969 / 4.001 / 4.006 s | 6.24–6.63 GB | 3.96 / 3.15 / 4.66 / 3.92 / **4.84** |
| **this branch on π2v8 (the default)** | 4.086 / 4.110 / 4.094 s; idle: **4.061 / 4.008 / 4.092 s** (median +0.06 s, +1.5%) | **4.09–4.11 GB (3.81 GiB)** | **3.58** / 2.03 / 3.21 / 3.29 / 3.08 |
| … with `PIPELINE_LATE_STRIPE` | idle: 4.096 / 4.099 / 4.105 s (+2.4%) | 3.97 GB | 3.05 / 2.03 / 3.21 / **3.29** / 3.08 |

### 2.5 Flock's lincheck stripe made late (`5b3259bd`, `PIPELINE_LATE_STRIPE`)

`Trace::keccak_flock_with(false)` builds Flock's witness `z` alone (`flock::keccak::generate_witness_z`); π1's prover
already makes the stripe from `z` after the zerocheck when it is absent (`prover::flock`), so `z`'s 0.54 GB stripe and
the zerocheck's tables are never held at once: π1's proof 3.58 → 3.05 GB live, the run's peak then π2's proof (3.29
GB); resident 4.09 → 3.97 GB on the Core Ultra for +0.03 s. Off by default (the gain is small against the time).

## 3. What did not pay, and why

- **Splitting the arena by size** (the few largest buffers apart from the mid-sized ones): each part fragments on its
  own, and their extents add: worse in both splits tried.
- **Best fit**: a larger extent than first fit from the lowest address (4.67 vs 4.40 GB).
- **Huge-page granules** (2 MiB-aligned ranges): every big buffer aligned alike, the transforms reading six columns
  in step at the same offsets share cache sets; with a cache-line offset in 2 MiB granules the power-of-two buffers
  each take one more huge page (extent 4.59 GB). 4 KiB granules with the offset keep the extent at 4.40 GB.

## 4. Where the remaining gap is

At the warm peak with the arena: the arena's written extent 4.40 GB against the live peak 3.82 GB (about 0.3 GB of
the live bytes are jemalloc's small allocations): first-fit fragmentation of about 0.6 GB, from π2's thread
allocating its witness while π1's openings hold their buffers (π2's witness then sits between freed ranges when `Q`'s
1.48 GB stack is placed). What would close it:

- **Place by lifetime**: π2's witness and the per-proof long-lived buffers (`Q`'s stack) from the arena's top, the
  transient ones from the bottom (a hint the prover gives, or a second arena that grows downward).
- **`Q`'s stack (1.48 GB) at π2's openings**: the level-1 message and codeword (0.8 + 0.4 GB) are live with it;
  `PIPELINE_LIGERO_MB=512` re-encodes the level-1 codeword (−0.4 GB live there, an estimated +0.05 s).
- **The per-circuit state** (0.9 GB live: the setup's words 0.27, `σ` on `V` 0.13, the adapted circuit 0.2, the
  witness plan, π1's `F`): compact forms (the circuit as its compiled rows only) would take 0.2–0.3 GB.
- **π1's proof** (3.72 GB): Flock's witness `z` and its lincheck stripe (0.54 GB each) and `C1`'s stack (0.62 GB).
