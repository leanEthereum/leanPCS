<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# The provers' speed

Both provers of the EIP draft's benchmarks: the membership proof (`crates/membership/quotient`) and the recursion's
pipeline (`crates/leanvm/rec/tests/pipeline.rs`: leanVM's trace of 128 signatures → π1-rec4 and its three openings →
π2 and its four openings). Every change below is a prover change: the proofs are the same byte for byte, so the
calldata, the claims and the gas are untouched. Both provers open with leanPCS since 2026-12-18; the optimisations
below were made and measured on the previous PCS (claim version 1) and carried over. Since 2026-12-19 every
commitment and opening is leanVM's `lean_pcs_prover`'s and this repository's WHIR prover (`crates/whir`) is removed
([`MINIMAL.md`](MINIMAL.md) §0): what is said below of `whir` is history. The current figures:
[`../AGENTS.md`](../AGENTS.md), "Numbers". Superseded figures (64 threads, the M4 Max, earlier protocols, the
previous PCS) are in [`HISTORY.md`](HISTORY.md), "Provers".

## How it is measured

`bench.sh` reproduces both benchmarks. On h3 (AMD EPYC 9355P, Zen 5, AVX-512; cores 0-7 are two of its eight CCDs),
with `RUSTFLAGS` as [`AGENTS.md`](../AGENTS.md), "Build and test", gives them for Zen 5:

```sh
LEANVM_NUM_THREADS=8 BENCH_PIN="taskset -c 0-7" REPEAT=5 sh bench.sh
```

It builds first (unpinned), then runs the two provers `REPEAT` times interleaved (membership, leanVM, membership, …)
and reports their medians: the membership figure is `cargo bench -p quotient --bench membership`'s prover total (one
cold proof a run), the leanVM figure the pipeline's total (`PIPELINE_REPEAT=5`, each run itself the median of five
warm passes). Then the gas: the membership contract's `gas_report` and π2's `real_end_to_end`. It ends with the EIP
draft's table: the prover column is the median plus 0.1 s a PCS claim (1.08 + 3 · 0.1 = 1.4 s; 2.41 + 7 · 0.1 =
3.1 s), the PIOP column `max(standard, floor)` of the PIOP's frame alone (21,661 and 43,809 gas).

The proofs are pinned: the membership bench prints a proof digest (and `v5z::tests::proofs_are_pinned` pins a
toy circuit's), and the pipeline asserts the Keccak-256 fingerprints of π1's stream and openings and π2's stream and
openings (`REFERENCE_PRINTS`). A prover change must leave them as they are.

## Per phase

On leanPCS, 8 threads (`taskset -c 0-7`) of h4 (the same CPU as h3), 2026-12-18: each prover's median of five runs
interleaved with the previous PCS's prover (`2bec254f`, in parentheses), not with each other
([`membership/V5Z160.md`](membership/V5Z160.md) §6, [`leanvm/rec/LEANPCS.md`](leanvm/rec/LEANPCS.md) §0; the
leanVM phases from one run):

| | time | peak memory |
|---|---:|---:|
| membership: reduction (witness, `W`, the quotient, `T`) | 0.58 s (0.56) | |
| membership: three openings | 0.49 s (0.42) | |
| **membership: prover total** | **1.08 s** (0.995) | 4.34 GiB (3.98) |
| leanVM: π1-rec4, trace to its stream | 0.90 s (0.885) | |
| leanVM: π1-rec4's three openings (π2's witness replayed meanwhile, about 0.01 s) | 0.20 s (0.183) | |
| leanVM: π2's proof | 0.76 s (0.784) | |
| leanVM: π2's four openings | 0.55 s (0.521) | |
| **leanVM: total a proof** | **2.41 s** (2.38) | 15.8 GB (15.3) |

From `perf` at 8 threads (the previous PCS, 2026-11-11): membership, Keccak-f (the Merkle leaves and nodes) 28%, the WHIR encodes' radix-8 layers
(`run_layers`) 20% and their sweeps 7%, the kernel clearing fresh pages 6%, the quotient's block-wise pass 5%,
`memmove` 4.5%, the quotient crate's transforms 6%; leanVM, Keccak-f 22%, `run_layers` 15%, π2's numerators on the
extension coset 8%, Flock's zerocheck 9%, the quotient crate's transforms 9%, `memmove` 3.5%. All eight cores are busy
throughout but at a phase's start: the time is work, not waiting.

## Optimisations

Each in the file its header names; every one keeps the proofs.

- **Out-of-domain answers in one pass** over every lane, unreduced `dot_base` products (`whir::whir::dense_lane_inner_products`;
  `pcs_claim::evaluate_lanes`), and the lane products kept for the openings' first lane round
  (`pcs_claim::Commitment::ood_lanes`, `recursive_prover_with_lane_tensors_batch`'s `known`).
- **Several openings on one commitment at once** (π2's `Q`: `pcs_claim::lean_pcs::open_batch`,
  `recursive_prover_with_lane_tensors_batch`): their lane rounds read the stack twice in all, not twice each.
- **`eq` low weights never written out** (`whir::whir::Low::Eq`): the product of two tables of `2^11`, exact.
- **Tables committed up to their last nonzero lane** (`pcs_claim::lean_pcs::commit`, `opening::commit`): the
  commitment and openings of the leading lanes are those of the whole stack.
- **All-zero lanes skipped** in commitments, openings' re-encodes and lane rounds (`whir::whir::commit_tree_skipping_in`,
  `encoded_rows_skipping`, `lane_inner_products`, `collapse_lanes`,
  `dense_lane_inner_products_skipping`), and left out of kept codewords (`commit_skipping`, `KeptCodeword`,
  `AdditiveNttF64::encode_two_sweep_blocks_into`): π2's `Q` keeps 3 rather than 4 GiB.
- **The encode in two block-wise sweeps** from the message as it lies (`AdditiveNttF64::encode_two_sweep_with`,
  `encode_two_sweep_blocks_with`), into the kept codeword in place.
- **A batch's openings made in turn keep their level-1 codewords up to 2 GiB** (`LEAN_LIGERO_BYTES_IN_TURN`; a lone
  opening 1 GiB, `LEAN_LIGERO_BYTES`): their queried rows are read, not encoded again.
- **Memory mapped by the workers** (`pcs_claim::mapped_words`): each worker first-touches its own pages; the
  commitments run largest first so that each freed buffer serves the next.
- **The membership prover in 4 GiB** (11 GiB on 2026-12-17, the time no worse: 1.06 → 0.99 s on 8 threads of h4;
  on AVX2, h2, 2.46 → 2.43 s on 8 P-cores, 4.21 → 4.30 s on 4): no codeword kept (`V5Z_KEEP_CODEWORDS=1` keeps
  them), the openings' rows encoded again; `T`'s 36 partner lanes kept compact between its encode's sweeps
  (`AdditiveNttF64::compact_lanes`) and their mask runs on small pages; one working allocation for `W`'s encoding,
  the quotient's buffers and `T`'s encoding (`pcs_claim::lean_pcs::commit_in`), so that freed memory is reused rather than
  fragmented; `W`'s words made again for its opening; each table freed by its opening once its level-0 queries are
  answered (`pcs_claim::lean_pcs::open_owned`); the index without a codeword, `σ`'s values or `E_3`.
- **The cells' digest by the batched Keccak-256** (`v5z::prover::cells_digest`, `hash_many`): the same digest.
- **The quotient crate's transforms** (`quotient::ntt`, shared by the membership prover, π1 and π2): a row's own three
  layers eight rows at a time, transposed (`own_transposed`, `group_steps`); the row layers two at a time (`quads`,
  `tile_layers`): forward 7.66 → 6.34, inverse 10.3 → 5.9 cycles a vector of butterflies.
- **The batched SHAKE256-320** with its transposes in registers, continued from a zero prefix's state
  (`whir/src/sponge.rs`, from `c445e3d5`'s `primitives/src/hash.rs`): leanVM's `keccak256` starts its batched SHAKE256
  from the zero state only and is 5 to 7% slower on inputs of more than a block; the affine dispatch of the transforms,
  each worker the same contiguous range every call (`quotient::ntt`'s `affine`, on leanVM's pool).
- **leanVM's base crates** (2026-12-18): `c445e3d5`'s `primitives`, `parallel` and `allocator`, vendored with this
  repository's speedups, are replaced by leanVM `7ded2a60`'s optimized `primitives` and `parallel`, `keccak256` and
  `allocator` (jemalloc's extents and, there, its metadata on huge pages). The affine dispatches of the WHIR and π1
  folds go with the vendored pool (their phases unchanged: π1's batching sumcheck 0.103 s, its openings 0.185 s). The
  same proofs; on h3 (8 threads, medians of five interleaved `bench.sh` runs) the membership prover 1.035 → 1.030 s,
  the pipeline 2.293 → 2.277 s, the peak memory unchanged (4.34 GiB, 15.77 → 15.78 GB); on h2 (AVX2, 8 P-cores) the
  membership prover 2.576 → 2.297 s.

## Rejected

Measured, no gain or a loss:

- Keccak-f's round schedule: unrolled by two or 24, parities recomputed, two or four groups interleaved, states in L1.
- The `whir` NTT's deepest layers block by block in L1: faster on 8-lane tiles, slower on 64-lane ones.
- Other two-sweep tiles (`TWO_SWEEP_TILE_WORDS` `2^16`, `2^18`), first-sweep groups, gathered rows; the quotient
  crate's wide passes of 8 to 12 layers; its row layers two rows a step.
- Keeping every table's codeword, or `H`'s for its two openings (membership, `f96a7938`): up to +5 GiB of peak for
  ±20 ms.
- The openings concurrently on OS threads sharing the pool: slower, +1.5 to 2.7 GiB.
- A batch's level-0 rows encoded once for all its openings, or `LEAN_BATCH` 16: holds every opening's level-1
  commitment at once (+1.5 GiB).
- π1's openings overlapping π2's proof (a `PIPELINE_OVERLAP` knob, since removed): the machine is saturated; no gain,
  +0.4 GB.
- Reusing `Q`'s codeword buffer between proofs, caching π1's setup commitment `F`: each well under 1%.
- Shrinking the commitments' encoding buffer to the encoded lanes: the openings then map fresh memory.

## What bounds it

About 40% of both provers is two kernels near their bounds, their counts fixed by the PCS (the Merkle leaves and
nodes, the codewords' sizes; measured on version 1; leanPCS's openings take 1.29 times the queried rows and add the
fold grinds, [`leanvm/rec/LEANPCS.md`](leanvm/rec/LEANPCS.md) §4):

- **Keccak-f[1600], eight states a ZMM** (`primitives::hash`; SHAKE256-320 shares its rate): 100 cycles a permutation on one core (42-45 M/s).
  A round is 95 vector ALU operations; at the measured issue rates 26 cycles a round is the bound, against 33. The
  rest is θ's barrier and spills (25 lanes, 5 parities, 5 θ effects in 32 registers).
- **The additive NTT's butterfly** (`whir`, `quotient`): `vpclmulqdq` issues once every two cycles on Zen 5 at any
  width, so eight butterflies cost at least 4 cycles; the radix-8 sweep takes 4.8 in L1, 5.3-7 from L2.

The rest, each a few percent: π2's numerators on the extension coset (about 150 products a point, within 3x of
`vpclmulqdq`'s bound), Flock's bit rounds, the commitments' memory sweeps (about 150 GB/s on two CCDs), the cold
membership proof's first touches of its 4.3 GiB. Not tried: the clmul-free half of a butterfly layer on GFNI (about
1.4x at best on the butterflies); Merkle leaves hashed from compact rows; one fused kernel interleaving a tile's
hashing with the next tile's layers.

## Tests

- Differential tests of every low-memory and fast path against the dense prover: `pcs_claim`'s options on
  `lean_pcs_prover` (the lanes' shapes, the codeword kept or not, a commitment in parts, words apart) against its
  dense commitment and opening, byte for byte (`pcs_claim::lean_pcs::tests`, `tests/lean_pcs_reference.rs`,
  `tests/review_deployed_layouts.rs`); the membership proof's pinned digest and the pipeline's pinned prints. (Until
  2026-12-19 also `crates/whir`'s own differential tests, removed with it.)
- Miri (before 2026-12-19, `-p whir` removed since): `cargo +nightly miri test --target x86_64-unknown-linux-gnu -p whir --lib miri_` and `-p quotient --lib
  miri_` (`MIRIFLAGS=-Zmiri-ignore-leaks`) ran `miri_batched_openings`, `miri_compact_codeword`,
  `miri_fused_layers_are_the_domains` and `whir`'s earlier `miri_` tests clean on the vendored `primitives`, whose
  `stream` fell back to ordinary copies under Miri. leanVM's `primitives` (a git dependency since 2026-12-18) has no
  such fallback: its `Stream` runs inline assembly, on which Miri aborts, so these runs need leanVM's `stream.rs` to
  gain a `cfg(not(miri))` fallback (a leanVM change, not made). The in-place NTT encodes are free of the aliasing bug
  Miri flags in leanVM's (`additive_ntt_f64.rs`).
- The workspace's tests also run with `CARGO_PROFILE_RELEASE_DEBUG_ASSERTIONS=true
  CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=true`.
