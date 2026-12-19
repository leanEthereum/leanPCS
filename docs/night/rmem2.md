<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# The recursion prover's memory toward 4 GiB resident (night run `rmem2`, 2026-12-19)

The benchmark: `crates/leanvm/rec/tests/pipeline.rs` in its default low-memory mode (π1-rec4 and its three
openings, π2v7 on D8t and its openings). Every change here is a prover change: **the proofs are the same byte for
byte** (the pipeline's pins `6d1721f5 / dd9036d2 / 681a57d7 / 412c8976`, π1's stream the committed
`keccak128_rec4.txt`, checked on h5 after each change), so calldata, claims, gas and every soundness argument are
untouched; no Lean change is needed.

Base: `night-opt` `d2dad542` (h2, AVX2: about 4.1 s; live peak 5.0 GB at π2's openings, resident 1–2 GB above it).
Goal: resident peak ≤ 4 GiB (4.29 GB) at ≤ +5% AVX2 time.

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

### 2.1 Live peaks by phase (h5, AVX2 build, a warm pass)

| phase | base | trees trimmed, `C2` not kept, witness freed | + sub-cosets |
|---|---:|---:|---:|
| π1's proof to its stream | 4.19 GB | 3.72 | 3.72 |
| π2's witness replayed | 3.38 | 2.07 | 2.07 |
| π1's openings | 4.90 | 3.35 | 3.35 |
| π2's proof | 4.22 | 4.03 | **3.63** |
| π2's openings | 5.07 | 3.82 | 3.82 |
| **the run's live peak** | **5.07** | 4.03 | **3.82** |

### 2.2 Resident peak (warm passes, `VmHWM`), h5

| allocator | resident | note |
|---|---:|---|
| jemalloc (`retain:false,narenas:1`), base | 6.0–6.2 GB | live 5.07 |
| jemalloc, this branch | 5.25–6.2 GB (bimodal) | live 3.82 |
| arena ≥ 32 MiB | 5.26 GB | 1 GB more in jemalloc's mid-sized extents |
| **arena ≥ 2 MiB** | **4.62–4.64 GB** | arena written extent 4.40 GB, the rest 0.2 GB |
| arena ≥ 2 MiB + purge after each proof | 4.32 GB | the pages faulted again each proof |
| arena ≥ 2 MiB, best fit | 4.65–4.92 GB | worse than first fit |
| arena ≥ 2 MiB, two arenas split at 100 / 600 MiB | 4.93 / 6.16 GB | worse: each arena fragments on its own |

### 2.3 h2 (AVX2, 8 P-cores; timing)

See §2.4 (filled from the last A/B run).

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
