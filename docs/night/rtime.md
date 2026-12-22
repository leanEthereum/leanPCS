<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# The recursion pipeline's time on 8 cores of AVX2 (night run `rtime`, 2026-12-19)

The benchmark: `crates/leanvm/rec/tests/pipeline.rs` (a 128-signature trace → π1-rec4 and its three openings → π2's
witness, proof and four openings), in its default low-memory mode. The area: π1-rec4's prover (Flock, the heap and
quotients, its commitments), π2's PIOP arithmetic (not its memory: `rprov.md` covers `Q`'s commitment and openings and
the pipeline's memory modes). Every change here is a prover change: **the proofs are the same byte for byte** (the
pipeline's pinned prints, π1's stream the committed `keccak128_rec4.txt`), so calldata, claims, gas and every soundness argument are untouched; nothing needs a Lean
change.

Base: `night-rprov` (`35b227cc`), then `night-opt` (`a25124a2`: D8t, π2v7) merged in (`b0ca4268`, then `50a85036` for its `55eea311`); the final
figures are against `night-opt`, whose pins the merged branch keeps (pipeline `6d1721f5 / dd9036d2 / 681a57d7 /
412c8976`). Hosts: an Intel Core Ultra 7 265 (Arrow Lake, AVX2 + GFNI + 256-bit VPCLMULQDQ,
8 P-cores `taskset -c 0-7`, `LEANVM_NUM_THREADS=8`), binaries built with
`-C target-cpu=x86-64-v3 -C target-feature=+pclmulqdq,+vpclmulqdq,+gfni,+aes`; and an AMD EPYC 9355P (AVX-512,
`taskset -c 0-7`), built with `AGENTS.md`'s AVX-512 flags.

**Status (2026-12-21).** A record; its kernels are kept. Since then π2v8 dropped `κ` (§3.3's `σ + κ` column is `σ`'s
alone, `rgas2.md` §7) and `crates/whir` was removed (`nowhir.md`): today's pipeline is 3.915 s on the Core Ultra (`AGENTS.md`).

## 1. Results

The merged branch (`night-opt` `a25124a2` + this run) against `night-opt`, three interleaved runs of three warm passes
each (medians of the passes; the runs' totals listed):

| | `night-opt` | this branch | |
|---|---:|---:|---:|
| **AVX2 (8 P-cores): total a proof** | 4.292 / 4.299 / 4.302 s | **4.133 / 4.140 / 4.131 s** | **−0.166 s (−3.9%)** |
| AVX2: π1-rec4 to its stream | 1.687 / 1.689 / 1.697 | 1.509 / 1.517 / 1.512 | −0.177 s (−10.5%) |
| AVX2: π1's openings, π2's proof, π2's openings | 0.450, 1.384, 0.765 | 0.458, 1.379, 0.768 | about even |
| AVX-512 (`taskset -c 0-7`): total | 2.153 / 2.155 / 2.162 s | 2.154 / 2.146 / 2.143 s | −0.006 s (even) |
| AVX-512: π1 / its openings / π2's proof / its openings | 0.873 / 0.219 / 0.687 / 0.374 | 0.876 / 0.224 / 0.661 / 0.374 | |
| **live peak at π1's proof** (the counting allocator, Core Ultra, pass 0) | **5.27 GB** | **4.11 GB** | **−1.16 GB** |
| live peak of the run | 5.27 GB (π1's proof) | 5.00 GB (π2's openings) | −0.27 GB |

The live peaks of the merged branch's phases (Core Ultra, pass 0): π1's proof 4.11 GB, π2's witness 3.40, π1's openings 4.82,
π2's proof 4.15, π2's openings 5.00 GB: π1's phase is no longer the run's peak. (The resident set stays 1–2 GB above
the live bytes and varies from run to run with jemalloc, as `rprov.md` §3.2 has it.)

Per change, on the Core Ultra (AVX2), each measured interleaved against the commit before it (π1's phases from `PIPELINE_NOTES`,
π2's from `PI2_PROFILE`); its totals drift by ±0.05–0.1 s between sessions, the phases much less:

| commit | change | Core Ultra (AVX2) | EPYC (AVX-512) |
|---|---|---|---|
| `f173f3b3` | Flock's `A z`, `B z` made from `z` in each pass's tasks, not stored | π1 about −10 ms (the witness writes 1.07 GB less; the passes about even); **−1.07 GB** at π1's peak | Flock +13 ms (the derivation, where bandwidth is no limit) |
| `f173f3b3` | round 1 on AVX2 + GFNI (`avx2_rows`) | round 1 0.093 → 0.048 s | — (AVX-512 kernel unchanged) |
| `1325b3b9` | level 0 on AVX2 + GFNI (`bytes_gfni_avx2`) | level-0 pass 0.211 → 0.166 s | — |
| `0eb18b51` | π1's `F` committed once per circuit; π2's `σ + κ` added in the numerators' loop | π1's commits 0.299 → 0.285 s; σ, κ 0.071 → 0.065 s | π2's proof about −10 ms |
| `a40d5d34` | π2's numerators' batched inversion in four interleaved chains | numerators 0.205 → 0.197 s | (in π2's −26 ms) |
| `a4a02b5c` | the quotient crate's 8 × 8 transpose in AVX2 registers | π1's quotients −6 ms, C2 −5 ms; total about −0.04 s | — |
| `064cf00e` | `gf2_linear`'s maps on AVX2 + GFNI | batching sumcheck 0.211 → 0.159 s | — |

Flock on the Core Ultra went from 0.586 s to about 0.49 s (round 1 0.048, level 0 0.166, level 2 0.13, level 4 0.055, storing
0.04, table rounds 0.023, lincheck 0.04).

## 2. Where the time was (Core Ultra against EPYC, the base)

π1-rec4's phases (`PIPELINE_NOTES=1` prints them now) and π2's (`PI2_PROFILE=1`), medians of a run of three warm
passes:

| phase | Core Ultra (AVX2) | EPYC (AVX-512) | ratio |
|---|---:|---:|---:|
| π1: C1 and setup, WHIR commits | 0.313 | 0.135 | 2.3 |
| π1: Flock (zerocheck, lincheck) | 0.586 | 0.316 | 1.9 |
| — round 1 | 0.092 | 0.036 | 2.6 |
| — bit pass at level 0 | 0.206 | 0.103 | 2.0 |
| — bit pass at level 2 | 0.124 | 0.078 | 1.6 |
| — bit pass at level 4, storing pass at level 6, table rounds | 0.054, 0.041, 0.026 | 0.033, 0.039, 0.013 | |
| π1: quotients (tree, tables' leaves and `Q_W`'s parts, the rest) | 0.050, 0.242, 0.030 | 0.027, 0.117, 0.015 | 2.1 |
| π1: C2 commit | 0.136 | 0.063 | 2.2 |
| π1: batching sumcheck | 0.215 | 0.101 | 2.1 |
| π1: openings (three) | 0.448 | 0.215 | 2.1 |
| π2: W (transform, commit) | 0.095 | 0.033 | 2.9 |
| π2: h, P on `V_m`, their coefficients | 0.144 | 0.068 | 2.1 |
| π2: σ, κ coefficients from the setup's words (Low) | 0.071 | 0.013 | 5.5 |
| π2: w, h, P (σ, κ) on D | 0.225 | 0.085 | 2.6 |
| π2: the numerators over `Z_V` | 0.200 | 0.195 | 1.0 |
| π2: q's and q_P's coefficients | 0.125 | 0.044 | 2.8 |
| π2: Q, table and commit (`rprov`'s) | 0.80 | 0.39 | 2.1 |
| π2: openings (W, setup, Q twice) | 0.06 + 0.10 + 1.24 | 0.03 + 0.05 + 0.63 | 2.0 |

`perf` (whole run, Core Ultra): Keccak-f (the trees' SHAKE256-320) 28.5%, `whir`'s NTT layers 12.5%, the quotient crate's
transforms (`wide`, `leaves`, the subset sums) 13%, Flock 7%, π2's numerators 3%. The AVX2 gaps above 2×: Flock's
round 1 (table lookups where AVX-512 has GFNI), and the transforms on `2^24`–`2^25` words, which on the Core Ultra (two DDR5
channels) are bound by memory (σ, κ's subset sums 5.5×, the coset transforms 2.6–2.9×).

## 3. What changed (commits)

### 3.1 `f173f3b3`: `A z`, `B z` made from `z` where the zerocheck reads them; round 1 on AVX2 + GFNI

- **The witness without `a`, `b`.** Keccak-f's block R1CS has `C = I` and `A`, `B` of a simple form
  (`flock::keccak`'s layout): a word's `(a, b)` is `(z, z)` on the constant rows, `(z, !0)` on the lin-id rows (inputs,
  states, outputs, copies), `(!b[x+1, y], b[x+2, y])` on round `j`'s product rows with `b = π ρ θ (A_{j-1})`, and
  `(0, 0)` on the empty rows. `keccak::derive_ab` computes them from `z` for any word range (a round's run made whole,
  its part copied: about one operation a word, θ once a round). `PackedWitness::derived(c, derive)` carries `z` alone;
  each pass's task calls `PackedWitness::range` on its own byte range, which makes `a`, `b` into the worker's
  thread-local scratch (round 1, whose tasks are 4 MiB, in 16 KiB pieces, `pieces`), the kernels indexing the task's
  local slices. The fused kernels: round 1 (`round1_rows` AVX2, `round1_bytes` AVX-512), level 0 (`bytes_gfni_avx2`,
  `bytes_gfni`, the scaled tables), the pair passes (`bit_round_pair_kernel`, `pair_lanes`), the storing pass. Every
  other kernel (other skips, other targets' fallbacks) materializes `a`, `b` whole first (`materialize`, `whole`): the
  same sums. The witness generator writes `z` and the stripe alone (`generate_witness_z_and_lincheck`); π1's
  `Trace::keccak_flock` uses it; a `FlockWitness` with `a`, `b` given still works (both paths tested).
- **Round 1 on AVX2 + GFNI** (`skip::avx2_rows`): the AVX-512 kernel's AB rows (each group's extension to `Λ` by one
  `gf2p8affine` of the word broadcast, the products and powers by `gf2p8mulb`, the byte sums by shifts) on two 256-bit
  registers, the C rows' 8 × 8 bit transposes by `gf2p8affine` against the byte-reversed words, the 16 × 8 byte
  transposes by SSE unpacks, instead of 8 lookups of 4 MB of products' tables a medium position.
- Tests: `flock`'s `a_and_b_derived_from_z` (every range of 1, 3 and 8 blocks, against the generator),
  `flock_keccak`'s stream with `a`, `b` derived equal to the stream with them given (skips 3 and 6, both eq points),
  `round1_bytes_is_generic` (AVX2 and AVX-512 builds), the pipeline's pins.

### 3.2 `1325b3b9`: level 0 on AVX2 + GFNI

`bit_round_pair_bytes`' AVX-512 kernel `bytes_gfni` computes `M_k[s, t] = Σ_quad eq(quad) x_s y_t` as GF(2) matrix
products (eight quads' bits a byte, 24 affines against the eq values' bit matrices) and contracts with `w_s w_t`.
`bytes_gfni_avx2` does it on 256-bit registers: the 64 pairs of a slot in two registers (`x_s` spread by `pshufb`,
`y_t` broadcast), six of the 24 output bytes of both at a time (12 accumulators of 16 registers), the 64 sums weighed
four products at a time (`mul_unreduced4`). It replaces the eq-scaled products' tables (6 MB, L2 misses) on AVX2 +
GFNI; aarch64 keeps them. Tested by `flock_skip`'s byte-pass tests and the pipeline's pins.

### 3.3 `0eb18b51`: π1's `F` once per circuit; π2's `σ + κ`

- `prover::setup::SetupCommitment` (F's stack and its commitment, the tree without the codeword) and
  `prove::prove_streaming_with(.., Some(&f), ..)`: the setup commitment is fixed by the program and shape (its root is
  the contract's constant), so a prover makes it once, as π2's setup; each proof opens it keeping it
  (`opening::open_keeping`). The pipeline does so. Costs about 85 MB kept (the stack and tree).
- π2 (`Memory::Low`): the coefficients' second column is `σ + κ`'s (the words' second half's subset sums), whose values
  plus `κ`'s are `σ`'s, added where the numerators load them, rather than a pass over `2^24` coefficients.

### 3.4 `a40d5d34`: the numerators' batched inversion, four chains

A chunk's indicator denominators (about 5,000 vectors of eight) were inverted by one chain of products, each waiting
for the last; four interleaved chains (vector `i` in chain `i mod 4`), one inversion of their product and each chain's
inverse from it, let the products' latencies overlap. (The same in `h_on_v`'s `Ex8` inversion gained nothing and was
not kept.) Re-applied on π2v7's numerators after the merge.

### 3.5 `a4a02b5c`: the 8 × 8 word transpose on AVX2

`quotient::ntt::lanes::transpose` (AVX2) went through memory word by word; now four 4 × 4 transposes by unpacks and
128-bit permutes (π1's batches' runs).

### 3.6 `064cf00e`: `gf2_linear` on AVX2 + GFNI

The batching sumcheck's twisted (ring-switch) weights are `Σ_k c_k eq^(2^k)`, a GF(2)-linear map of `E` evaluated
eight elements at a time (`Linear::at8`). AVX-512 had a `vgf2p8affineqb` kernel; AVX2 fell back to 24 byte-table
lookups an element. `at8_limbs_avx2`: the same blocks on 256-bit registers, the limbs byte-transposed by SSE unpacks.

## 4. What did not pay (measured)

| idea | result |
|---|---|
| π2's interleaved inversion in `h_on_v` (`Ex8` chains) | no change (0.146 s either way): not kept |
| The quotient crate's transforms in fewer passes over memory: `GROUP` (layers a wide pass takes) 10, tiles of `2^12`–`2^14` rows | π2's coset transforms 2× slower (0.225 → 0.45 s): 512–1024 lines a tile, `2^a`-row strides, conflict misses |
| `GROUP` 4 | slower (0.258 s) |
| `GROUP` 5 on AVX2 | coset transforms −11 ms, but `Q`'s table +10 ms: about even, not kept |
| C2's codeword not kept with `low_memory` | π1's openings' live peak 4.82 → 4.13 GB, but +25 ms, and π1's phase is no longer the run's peak (π2's openings, 5.0 GB, are): not kept; ready when π2's openings fall below 4.2 GB (one `if` in `prove.rs`) |
| a/b derived per task without pieces in round 1 (tasks of 4 MiB) | round 1 +20 ms (the scratch beyond L2): pieces of 16 KiB fixed it |

Not tried, estimated: Flock's level-2 pass with AVX-512's lane-wise products on four lanes (`pair_lanes`, 0.13 s
against 0.078; the products are the same count as `mul_quad`'s, so at most about −20 ms); the 4-byte rows' fold by
GFNI columns (`primitives::bit_fold` takes rows of 8 bytes or more).

## 5. What next

- **Keccak-f is 28.5% of the Core Ultra's time** and fixed by leanPCS's format (rows of 512 bytes, 4 permutations a leaf) and by
  leanVM's `keccak256` (`mprov.md`: at the vector ALUs' issue rate). The trees are the floor of the commitments.
- **Memory bandwidth on the Core Ultra**: the quotient crate's transforms on `2^24`–`2^25` words run 2.6–2.9× the EPYC's; fewer passes
  over memory need a different tile shape (not wider groups: §4). π2's numerators (0.15 s on both hosts) are compute
  bound and equal on AVX2 and AVX-512.
- **Memory**: π1's phases are now at most 4.82 GB live (its openings; 4.13 with C2's codeword dropped, +25 ms), below
  π2's openings (5.0 GB, `rprov.md`). Flock's stripe (0.54 GB) could be made from `z` in the lincheck's own pass
  (`rprov`'s late stripe, +0.09 s on AVX2 before; with `a`, `b` gone the stripe is now Flock's largest buffer after
  `z`).
- Candidates for leanVM upstream: `derive_ab` and the derived `PackedWitness` belong with Flock's Keccak block;
  `gf2_linear`'s and Flock's AVX2 + GFNI kernels with their AVX-512 ones.
