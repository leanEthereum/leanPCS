<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# The provers' speed

Both provers of the EIP draft's benchmarks: the membership proof (`crates/membership/quotient`) and the recursion's
pipeline (`crates/leanvm/rec/tests/pipeline.rs`: leanVM's trace of 128 signatures → π1-rec4 and its three openings →
π2 and its three openings). Every change below is a prover change: the proofs are the same byte for byte, so the
calldata, the claims and the gas are untouched. Every commitment and opening is leanVM's `lean_pcs_prover`'s since
2026-12-19 (night `nowhir`, [`night/nowhir.md`](night/nowhir.md)); this repository's WHIR prover `crates/whir` is
removed, so what is said below of it is history. The current figures: [`../AGENTS.md`](../AGENTS.md), "Numbers";
superseded ones (64 threads, the M4 Max, earlier protocols, the previous PCS): [`HISTORY.md`](HISTORY.md), "Provers".

## How it is measured

`bench.sh` reproduces both benchmarks. On an AMD EPYC 9355P (Zen 5, AVX-512; cores 0-7 are two of its eight CCDs; the
EPYC below),
with `RUSTFLAGS` as [`AGENTS.md`](../AGENTS.md), "Build and test", gives them for Zen 5:

```sh
LEANVM_NUM_THREADS=8 BENCH_PIN="taskset -c 0-7" REPEAT=5 sh bench.sh
```

It builds first (unpinned), then runs the two provers `REPEAT` times interleaved (membership, leanVM, membership, …)
and reports their medians: the membership figure is `cargo bench -p quotient --bench membership`'s prover total (one
cold proof a run, the index excluded), the leanVM figure the pipeline's total (`PIPELINE_REPEAT=5`, each run itself
the median of five warm passes). Then the gas: the membership contract's `gas_report` and π2's `real_end_to_end`. It
ends with the EIP draft's table, whose prover column is the median plus 0.1 s a PCS claim (on the EPYC: 1.085 + 3 · 0.1
=
1.4 s; 2.007 + 6 · 0.1 = 2.6 s).

The proofs are pinned: the membership bench prints a proof digest (and `v5z::tests::proofs_are_pinned` pins a
toy circuit's), and the pipeline asserts the Keccak-256 fingerprints of π1's stream and openings and π2's stream and
openings (`REFERENCE_PRINTS`). A prover change must leave them as they are.

## Per phase

8 threads (`taskset -c 0-7`), 2026-12-19, every opening by `lean_pcs_prover`: medians of 5 runs interleaved with
`crates/whir`'s prover ([`night/nowhir.md`](night/nowhir.md)); memory as max RSS. The pipeline in its low-memory
default (`PIPELINE_FAST=1`: 3.438 s on an Intel Core Ultra 7 265, 1.790 s on the EPYC, about 10 GB).

| | Core Ultra 7 265 (AVX2) | EPYC 9355P (AVX-512) |
|---|---:|---:|
| membership: reduction (witness, `W`, the quotient, `T`) | 1.242 s | 0.628 s |
| membership: three openings | 0.889 s | 0.445 s |
| **membership: prover total** | **2.148 s** | **1.085 s** |
| membership: peak memory | 2.42 GiB | 2.43 GiB |
| leanVM: π1-rec4, trace to its stream | 1.325 s | 0.735 s |
| leanVM: π1-rec4's three openings | 0.496 s | 0.246 s |
| leanVM: π2's proof | 1.367 s | 0.656 s |
| leanVM: π2's openings | 0.724 s | 0.366 s |
| **leanVM: total a proof** (π2's witness replay overlaps π1's openings) | **3.915 s** | **2.007 s** |
| leanVM: max RSS | 3.98 GB | 3.97 GB |

leanPCS's own WHIR shape (2026-12-20, `crates/upstream/README.md`) postdates these rows: on an AMD EPYC 9575F it took
the membership
prover from 1.068 to 0.936 s (openings 0.437 to 0.304 s), the same proofs and peak.

From `perf` at 8 threads (the previous PCS, 2026-11-11): membership, Keccak-f (the Merkle leaves and nodes) 28%, the WHIR encodes' radix-8 layers
(`run_layers`) 20% and their sweeps 7%, the kernel clearing fresh pages 6%, the quotient's block-wise pass 5%,
`memmove` 4.5%, the quotient crate's transforms 6%; leanVM, Keccak-f 22%, `run_layers` 15%, π2's numerators on the
extension coset 8%, Flock's zerocheck 9%, the quotient crate's transforms 9%, `memmove` 3.5%. All eight cores are busy
throughout but at a phase's start: the time is work, not waiting.

## Optimisations

Each in the file its header names; every one keeps the proofs.

**In this repository's provers** (current):

- **Memory mapped by the workers** (`pcs_claim::mapped_words`): each worker first-touches its own pages; the
  commitments run largest first so that each freed buffer serves the next.
- **The membership prover's memory** (11 GiB on 2026-12-17, 2.42 GiB now): no codeword kept (`V5Z_KEEP_CODEWORDS=1`
  keeps them), the openings' rows encoded again; `W`'s words made again for its opening (`lean_pcs::open_parts`); each
  table freed by its opening; `T`'s freed memory returned before `W`'s words are made again
  (`prover_alloc::release`); the index without a codeword, `σ`'s values or `E_3` ([`night/mprov.md`](night/mprov.md),
  [`night/mmem2.md`](night/mmem2.md), [`night/mtsplit.md`](night/mtsplit.md) §4).
- **The recursion's low-memory mode** (`Memory::Low`, the default: `Q` committed in parts, its codeword not kept, the
  big-buffer arena of `crates/prover_alloc`; [`night/rprov.md`](night/rprov.md), [`night/rmem2.md`](night/rmem2.md))
  and AVX2 + GFNI kernels for Flock and π2's arithmetic ([`night/rtime.md`](night/rtime.md)).
- **The cells' digest by the batched Keccak-256** (`v5z::prover::cells_digest`, `hash_many`): the same digest.
- **The quotient crate's transforms** (`quotient::ntt`, shared by the membership prover, π1 and π2): a row's own three
  layers eight rows at a time, transposed (`own_transposed`, `group_steps`); the row layers two at a time
  (`tile_layers`): forward 7.66 → 6.34, inverse 10.3 → 5.9 cycles a vector of butterflies.

**In `crates/whir`** (removed 2026-12-19; history): out-of-domain answers in one pass over every lane, several
openings on one commitment at once, `eq` low weights never written out, tables committed up to their last nonzero lane,
all-zero lanes skipped and short lanes kept compact, the encode in two block-wise sweeps from the message, level-1
codewords kept up to a bound, and a batched SHAKE256-320 continued from a zero prefix's state. leanVM's
`lean_pcs_prover` now does the equivalent (leanVM's L1 to L5 and L13 to L18, [`MINIMAL.md`](MINIMAL.md) §0) but for
compact run-shaped lanes (L19, about 0.07 s of the membership's AVX2 time). leanVM's base crates replaced the vendored
`c445e3d5` ones on 2026-12-18 (Core Ultra: membership 2.576 → 2.297 s).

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
nodes, the codewords' sizes; measured on version 1, whose queried rows leanPCS's openings take 1.29 times and add
fold grinds, [`leanvm/rec/LEANPCS.md`](leanvm/rec/LEANPCS.md) §4):

- **Keccak-f[1600], eight states a ZMM** (`primitives::hash`; SHAKE256-320 shares its rate): 100 cycles a permutation on one core (42-45 M/s).
  A round is 95 vector ALU operations; at the measured issue rates 26 cycles a round is the bound, against 33. The
  rest is θ's barrier and spills (25 lanes, 5 parities, 5 θ effects in 32 registers).
- **The additive NTT's butterfly** (leanVM's `pcs`, `quotient`): `vpclmulqdq` issues once every two cycles on Zen 5 at any
  width, so eight butterflies cost at least 4 cycles; the radix-8 sweep takes 4.8 in L1, 5.3-7 from L2.

The rest, each a few percent: π2's numerators on the extension coset (about 150 products a point, within 3x of
`vpclmulqdq`'s bound), Flock's bit rounds, the commitments' memory sweeps (about 150 GB/s on two CCDs), the cold
membership proof's first touches of its memory. Not tried: the clmul-free half of a butterfly layer on GFNI (about
1.4x at best on the butterflies); Merkle leaves hashed from compact rows; one fused kernel interleaving a tile's
hashing with the next tile's layers.

## Tests

- Differential tests of every low-memory and fast path against the dense prover: `pcs_claim`'s options on
  `lean_pcs_prover` (the lanes' shapes, the codeword kept or not, a commitment in parts, words apart) against its
  dense commitment and opening, byte for byte (`pcs_claim::lean_pcs::tests`, `tests/lean_pcs_reference.rs`,
  `tests/review_deployed_layouts.rs`); the membership proof's pinned digest and the pipeline's pinned prints.
- Miri ran clean on `quotient`'s `miri_` tests (`cargo +nightly miri test --target x86_64-unknown-linux-gnu -p
  quotient --lib miri_`, `MIRIFLAGS=-Zmiri-ignore-leaks`) while `primitives` was vendored with a copy fallback under
  Miri; leanVM's `primitives` (in `crates/upstream` since 2026-12-20) streams by inline assembly, on which Miri aborts,
  so these runs need a `cfg(not(miri))` fallback in its `stream.rs` (not made).
- The workspace's tests also run with `CARGO_PROFILE_RELEASE_DEBUG_ASSERTIONS=true
  CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=true`.
