<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# The Rust as small as possible: an audit and a plan

A proposal, not a change: no code was touched. It classifies every crate and every module of about 200 lines or more
of `crates/` at `e0524670` (branch `zk-with-basic-WHIR`) as importable from leanVM, importable after a change to
leanVM, or ours, and gives the order of work that keeps the proof bytes, the gas and the speed at every step.

**Marks.** *[measured]*: shown by a build, a test or a timing on h4. *[read]*: read in the code, both sides where two
are compared. *[inferred]*: reasoned, not checked. Line counts are whole lines of `.rs` files (code, comments, tests).

## 0. Done (2026-12-18 and 19)

- **`lean_pcs_prover` for every commitment and opening, `crates/whir` removed** (2026-12-19, night `nowhir`, the
  user's decision: about 5% on AVX2's membership is acceptable for one WHIR prover): the port below
  (`lean-pcs-prover-port2`) and the prepared deletion (`lvmsync2-nowhir`) re-applied on the main line
  (`zk-with-basic-WHIR` `7fe83b94`: v5d, π2v10) at leanVM `10a632c8`. The same proofs (every pin, re-taken from
  `7fe83b94` where the main line had left them stale). `crates/**/*.rs` net −10,944 lines. Interleaved against
  `7fe83b94`, 5 runs, medians ([`night/nowhir.md`](night/nowhir.md)):

  | | h2 AVX2: `crates/whir` → `lean_pcs_prover` | h3 AVX-512 |
  |---|---|---|
  | membership prover | 2.078 → 2.148 s (+3.4%) | 1.073 → 1.085 s (+1.1%) |
  | membership peak | 2.39 → 2.42 GiB | 2.38 → 2.43 GiB |
  | pipeline, low memory (default) | 3.888 → 3.915 s (+0.7%) | 2.037 → 2.007 s (−1.5%) |
  | its max RSS | 4.10 → 3.98 GB | 4.10 → 3.97 GB |
  | pipeline, fast | 3.423 → 3.438 s (+0.4%) | 1.815 → 1.790 s (−1.4%) |
  | its max RSS | 11.07 → 9.76 GB | 11.46 → 10.57 GB |

  What would win the membership's AVX2 time back: L19 below (run-shaped lanes encoded compactly in leanVM).
- **leanVM at `10a632c8`** (2026-12-19, night `nowhir`; `lean-pcs-zk-for-free` with `233d9d4b` a row-major encode
  that keeps only its message holds at most four cosets (L18 below) and `10a632c8` the split reads its rows by blocks,
  long runs staying in the dense encode): every leanVM dependency bumped from `5544ac75`, no API change we meet. The
  same proofs (every pin).
- **leanVM at `5544ac75`** (2026-12-19, night `lvmsync2`; `lean-pcs-zk-for-free` with L13 to L17 below: `9e2be183`
  the out-of-domain answer from the lane projection (L17), `08d4b3d8` a commitment's words apart from its prover's
  state (L16), `ce905ee3` sparse lanes as runs of rows in each period (L15), `fce9ee83` deeper levels keep no codeword
  past a bound (L13), `5544ac75` a commitment without a kept codeword encodes each coset in parts (L14)): every leanVM
  dependency bumped from `10e6fd15`, no API change we meet. The same proofs (every pin).
- **leanVM at `10e6fd15`** (2026-12-19, night `lvmsync`; `lean-pcs-zk-for-free` with lane shapes, commit options,
  `Committed::words`, `open_claim` and shared openings): every leanVM dependency bumped from `5b22238c`; the one API
  change we meet is `ProverState::grind`, now `Result` (a nonce below `GRIND_TRIES = 2^25`), unwrapped in
  `whir::transcript` (our windows are at most 17 bits). The same proofs (every pin).
- **`lean_pcs_prover` at `10e6fd15` for every commitment and opening, measured again** (2026-12-19, night `lvmsync`;
  the port is the local branch `lvmsync-port`, commit `ba1a0263`, on top of the bump): `pcs_claim` commits by
  `commit_leading_with` (zero lanes told as `LaneShape::Zero`, `keep_codeword` as before), opens by `open_claim`
  (borrowed: the index, π1's `F`, π2's setup and fast-mode `Q`, whose words go back to the spare by `into_words`)
  or `open` of an owned commitment (`W`, `T`, π1's `C1` and `C2`, π2's `W` and low-memory `Q`); the commitment holds
  the words (π1's stacks read theirs from it). Every pin passes (h4: `proofs_are_pinned`, the real `2^22`
  `completeness_on_membership`, the bench's digest `f3b7ec87…`, `pi2_real`, the pipeline's four prints in both
  modes). **As fast or faster, but heavier: `crates/whir` stays.** Interleaved runs, base `rec-opt` (`3ada4189`)
  against the port, medians (3 runs; h3's pipeline in the port's default mode 2, a duplicate run cut short):

  | | h2 AVX2: base → port | h3 AVX-512: base → port |
  |---|---|---|
  | membership prover | 2.080 → 2.068 s (reduction 1.199 → 1.199, openings 0.864 → 0.854) | 1.074 → 1.030 s (0.600 → 0.601, 0.463 → 0.419) |
  | membership peak | **2.39 → 4.42 GiB** | **2.38 → 4.41 GiB** |
  | pipeline, low memory (default) | 4.060 → 3.955 s (π2 1.336 → 1.273, its openings 0.741 → 0.694) | 2.172 → 2.056 s |
  | its max RSS | **4.01 → 4.76 GB** | **4.00 → 4.76 GB** |
  | pipeline, fast | 3.681 → 3.601 s | 1.956 → 1.880 s |
  | its max RSS | 11.0 → 10.3 GB | 10.8 → 10.1 GB |

  Where the memory goes (h4, `examples/v5z_memory`, resident set): `T`'s opening commits its level-1 codeword whole
  (2.25 → 3.75 GiB at that `Commit`; ours encodes its opened rows again above a size, `set_lean_ligero_bytes`), `T`'s
  commitment encodes half its cosets at once with its 7 short-masked partner lanes dense (2.11 → 3.42 GiB; ours: a
  part of a replica, the short lanes compact, 2.27), and `W`'s words (0.5 GiB) stay in its commitment through the
  reduction (ours makes them again for the opening). In the pipeline, π2's `Q`: its level-1 codeword kept at its
  opening (ours: not above 512 MiB, −0.6 GB) and its commitment not in parts (ours: 2 parts). The leanVM changes that
  would close these gaps, each small:
  - **L13, deeper codewords not kept above a size**: `ligero_commit_ext` with `Keep::Nothing` when the codeword
    exceeds a bound (a `set_low_memory`-like switch or an option of the opening), `LigeroWitness` keeping its message
    `poly` (`2^mu` elements, 96 MiB for `T`) and its `open` rebuilding the queried rows from it, as L0's `rows` does.
  - **L14, the commitment's encode in parts**: `CommitOptions { parts }`, without a kept codeword each coset's first
    sweep run `parts` times over a `1/parts` buffer (ours: `encode_two_sweep_compact_in_parts`).
  - **L15, run-shaped sparse lanes**: `LaneShape::Sparse` with a run, zero but at rows `r` with
    `r mod 2^log_period < len` (`T`'s short-masked lanes: a run of `mask_run` words at each quarter's start), split off
    as the one-word shapes are (ours: `AdditiveNttF64::compact_lanes`).
  - **L16, words apart from the oracle**: `Committed::into_parts() -> (oracle, Vec<F64>)` and an opening of the oracle
    with the words given again (owned or borrowed), so that `W`'s words leave memory through the reduction, and a
    caller that keeps its words (π2's setup, π1's stacks) need not move them in.
  - **L17 (time)**: the commitment's out-of-domain answer from the lanes' projection on its point (one pass), kept in
    `ood_projection`, instead of `mle_eval_par` at the commitment and the projection again at the first opening.
- **leanVM at `5b22238c`** (2026-12-19; `lean-pcs-zk-for-free` with `main`'s one prover tree, L1 to L5 and
  `open_many`): `primitives`, `parallel`, `fiat_shamir_prover` from `crates/prover/*`, no Cargo renames; `whir`'s
  local SHAKE256-320 sponge (`src/sponge.rs`, about 680 lines) replaced by `keccak256`'s batched SHAKE256 from a state
  (L2), the `F192` and `verifier::E` conversions and `lean_pcs_verifier`'s elements' bytes used (L4); `Chunks` (L3)
  has no local copy to replace. The same proofs; h3, medians of five interleaved runs: membership 1.033 → 1.038 s,
  pipeline 2.280 → 2.289 s, the same peaks (4.34 GiB, 15.8 GB). `LEANVM_NUM_THREADS` is read by
  `pcs_claim::threads_from_env` (leanVM's pool sizes itself from the allowed cores).
- **`lean_pcs_prover` for every commitment and opening, measured** (2026-12-19, commit "pcs_claim on
  lean_pcs_prover"): the same proofs (every pin), but slower and heavier, so `crates/whir` stays. h3 (8 cores of an
  EPYC 9355P), medians of five interleaved runs, ours → `lean_pcs_prover`:

  | | ours (`crates/whir`) | `lean_pcs_prover` | with its global low-memory switch and `Q` moved in |
  |---|---:|---:|---:|
  | membership | 1.042 s (reduction 0.554, openings 0.475), 4.34 GiB | 1.131 s (0.733, 0.387), 10.01 GiB | 1.140 s, 7.23 GiB |
  | pipeline | 2.291 s (π2 0.714 + openings 0.534), 15.79 GB | 2.485 s (0.844 + 0.581), 20.04 GB | 2.452 s, 18.02 GB |
  | membership on h2 (AVX2) | 2.272 s, 4.34 GiB | 2.098 s, 10.02 GiB | 2.175 s, 7.24 GiB |

  The gaps: `T`'s commitment +0.15 s, its 36 sparse partner lanes encoded densely (the same without a kept codeword:
  L8); `W`'s and `T`'s codewords kept (1 and 4 GiB) where ours keeps none, which the openings repay (−0.09 s) but the
  memory does not, and `W`'s words held through the proof (0.5 GiB) where ours makes them again; π2's `Q` copied for
  the prover's reads after its commitment (2.1 GB, no `Committed::words`), its four zero slots encoded, its two
  openings two passes. With L8, a per-commitment choice of the kept codeword and `Committed::words`, the import
  would be measured again.

- **Pins** (§10, step 0): the real `2^22` membership proof and its index commitment
  (`v5z::tests::completeness_on_membership`, ignored), π2's proof, contract bytecode and gas at 128 signatures
  (`pi2_real::real_end_to_end`), beside `REFERENCE_PRINTS`, the vectors and `v5z_bytecode_is_pinned`.
- **The base crates are leanVM's** (§3.1, §5 step 2, without L2 to L4): `primitives`, `parallel` and `allocator`
  are `7ded2a60`'s `experimental_primitives`, `experimental_parallel` and `allocator`, `keccak256` through
  `primitives::hash`. The call sites are ported (`uninit_vec`'s `MaybeUninit`, `Stream`, `map_reduce_chunks_mut`,
  `StdRng` in the tests); what leanVM lacks is local: the batched SHAKE256-320 from a state (`whir/src/sponge.rs`,
  about 680 lines with its backends and tests; L2 would remove it) and the transforms' affine dispatch
  (`quotient::ntt`, about 45 lines; L7). The WHIR and π1 folds' affine dispatches are dropped: no measurable effect.
  The same proofs; h3: membership 1.035 → 1.030 s, pipeline 2.293 → 2.277 s; h2 (AVX2): membership 2.576 → 2.297 s.
- **No `vendor/`** (§9): `crates/whir` (package `whir`, the former `pcs`), `crates/leanvm/flock`.
- **Deletions** (§10, step 1, partly): the unused dependencies (`whir` in `quotient`, `leanvm_univariate`,
  `leanvm_rec`; `serde`, `bincode`, `tikv-jemallocator`, `tracing-forest`), `whir`'s `Low::Table` (built only by
  tests). Not done: Flock's skip-6 code (D2), `whir_config`'s test-only parts (the tests' small configurations need
  them), the dead and test-only items of §3.5 to §3.7.

## 1. Summary

§1 to §13 describe the tree at `e0524670` (the vendored crates, leanVM pinned at `acec1409`); §0 is the current state.

- **Today: 68,335 lines** in 13 crates: 52,634 of code, of which 16,304 are tests, benches and examples; 11,329 of
  comments. 23.9K of it is under `crates/vendor/`.
- **leanVM has moved under us.** Its `main` (`029b584a`) has one prover tree, `crates/prover/*`, since
  `1dc254984e` "one prover (#1210)" (2026-12-16): the stable tree is deleted. The branch we import from
  (`lean-pcs-zk-for-free`, whose `crates/` equal our pin `acec1409`) forked the day before, still has both trees, and
  builds `lean_pcs_prover` on `stable_pcs`. So leanPCS cannot land on leanVM's `main` without moving its prover onto
  the optimized tree, which is also what lets us delete our fork (§4, L1).
- **The three vendored base crates can go: `primitives`, `parallel`, `allocator` (5,905 lines).** leanVM's optimized
  `primitives` and `parallel` and its `keccak256` at our pin cover them but for a few items. *[measured]*: with
  Cargo renames and a 199-line shim for the missing items, the workspace builds without a warning and every default
  test passes, the leanPCS byte-equality test and the pinned membership proof included (§5).
- **Our WHIR prover (`pcs`, 9,637 lines) duplicates what leanVM's optimized `pcs` now does in another structure.**
  On dense tables upstream's is as fast as ours *[measured, on a loaded machine]*. It lacks five things we use (tree
  hash as a parameter, fold grinding, a second opening of a commitment, leading-lane commitments under SHAKE, and
  interior zero lanes and compact lanes). The first four are small upstream changes; the last needs a measurement
  (§4, §6.1).
- **Flock is ours now.** No leanVM line has a Flock prover, a Keccak-f block we use or our skip zerocheck any more:
  the commit we vendor, `42422001`, is the last of `main` with `crates/flock` (§7). 2,400 of its 9,358 lines are
  unreachable from π1 *[measured]*, 3,300 with the definitions it shares with `leanvm_statement` stated once.
- **Four field types and six Keccak-f implementations** are linked today. All four fields are bit-identical *[read]*.
  One of each is enough (§5).
- **The rest is mostly intrinsic** to the protocols and the speed target: a few percent of our own crates can go
  without a decision, about 10% with the decisions of §11.

| | lines | change |
|---|---:|---|
| Today | 68.3K | |
| A. Cleanup: no change to leanVM, one decision (D2: Flock at skip 3 only); §10, phases 1 to 3 | about 62K | −6K |
| B. With leanVM's changes L1 to L6 and L10 accepted and the imports made (phase 4) | about 46K | −22K |
| C. With the recommended decisions of §11 (the non-deployed π1 variants, π2's test circuits and its two circuit types) | about 44K | −24K |

With every decision of §11 taken, about 41K. If our WHIR prover is kept (pruned, §6.1), B and C are 8.5K higher.

## 2. Method and limits

Five audits ran in parallel, one per group of crates, each reading our code against leanVM's branch
`lean-pcs-zk-for-free` (`5ef933cc`, read-only copy), `origin/main` (`029b584a`) and the commits we derive from
(`c445e3d5`, `42422001`, `651453c6`, `9d50c92a3`). Their evidence, on h4 only:

- **Unused dependencies** (`cargo machete`): `pcs` in `quotient`, `leanvm_univariate` and `leanvm_rec`; `bincode` in
  `primitives`. Confirmed by grep.
- **Dead code by the compiler**: in a copy, every `pub` of a crate demoted to `pub(crate)` but what other crates name,
  `#[allow(dead_code)]` removed, `cargo check`, the `never used` warnings collected (`flock`, `pcs`, `quotient`,
  `evm`, `evm_link`). x86-64-v4 with GFNI only: code behind another `cfg` was judged by reading.
- **The swap experiment** (§5): `primitives` and `parallel` replaced by leanVM's at `acec1409`, the default tests run.
- **Timings** of commit and open at `2^24`, `2^26`, `2^28` dense words for our prover and leanVM's three (§6.1), on
  h4 while it was loaded: indicative only.
- **Not done**: no rewrite was built; no benchmark ran on an idle machine; the ignored tests (`pipeline`, `pi2_real`,
  `prove_real`, the gas reports, the full-size openings) were not run on any modified tree; nothing was built for AVX2
  or aarch64; several large files were judged by outline and call sites, not read in full (they are marked "not read
  in full" in §3).

A coverage build (`-C instrument-coverage`) then ran the deployed path (what `bench.sh` runs) and the default tests,
to count the lines each executes: §12.

## 3. Every crate and module

**Class.** (a) leanVM has it with the same behaviour: import. (b) Importable after a change to leanVM, numbered as in
§4. (c) Ours. "dead": used by nothing. "test": only tests use it.

### 3.1 `vendor/leanvm-c445e3d5/primitives` (4,854), `parallel` (1,016), `allocator` (35)

From leanVM's optimized tree: `experimental_primitives`, `experimental_parallel` at `acec1409`, which are
`crates/prover/{primitives,parallel}` on `main` (packages `primitives` and `parallel` there; `parallel` identical, 80
lines of `primitives` differ). The stable tree does not fit: it lacks `Weights8`, `dot_base` and the kernels our
provers call, and `main` deleted it.

| module | lines | class | action | removed |
|---|---:|---|---|---:|
| `primitives/src/field/gf2_64x3.rs` | 1,390 | a | upstream's; `mul_base8` is gone there (one call, in Flock's setup) | 1,390 |
| `primitives/src/hash.rs` | 1,250 | a; b (L2) for one function | the `keccak256` crate; the batched SHAKE256 from a state needs L2 | 1,250 |
| `primitives/src/field/gf2_64.rs` | 508 | a | upstream's (`R64`, `mul_wide`, the aarch64 `pmull` forms all exist) | 508 |
| `primitives/src/field/x8.rs`, `x4.rs` | 429, 156 | dead | no crate names `F192x8`, `F64x8`, `Mixed8`, `Sum8` or their `x4` forms *[measured by grep]*: delete today | 585 |
| `primitives/src/multilinear.rs` | 322 | a | `eq_table`, `mle_eval`, `mle_eval_par` have the same signatures; `fold_high_k`, `fold_high_inplace`, `shrink_eq_low`, `eq_eval`, `poly_eval` (about 90) are dead here | 322 |
| `primitives/src/bits.rs` | 249 | a | same signature; upstream adds AVX2 paths | 249 |
| `primitives/src/{field/mod,stream,lib,transcript,test_rng}.rs`, `field/neon.rs` | 446 | a | `uninit_vec` returns `Vec<MaybeUninit<T>>` upstream (27 call sites: `pcs` 13, Flock 12, `quotient` 2); `Stream` (3 sites); `mul_by_g` a method; tests move to `rand` with upstream's `test-util` | 446 |
| `primitives` tests, bench, manifest | 136 | a | upstream has its own | 136 |
| `parallel/src/lib.rs` | 675 | a; b (L3, L7) | upstream's; `Chunks` is private there, `affine` absent | 675 |
| `parallel/src/topology.rs`, `tests/pool.rs` | 341 | a | upstream's | 341 |
| `allocator` | 35 | a | upstream's at `acec1409` today: it differs by `metadata_thp:auto` (15.79 against 15.77 GB of peak, the same times) | 35 |

Also dead today: the `serde` derives on `F64` and `F192` (nothing serializes), `bincode`, `g_pow32_by_lookup`, `mul2`,
`mul_vec2`; in `parallel`, `for_each_mut`, `fill` and the public `Topology`.

### 3.2 `vendor/leanvm-c445e3d5/pcs` (9,637)

Every module has a restructured counterpart in leanVM's optimized `pcs`
(`crates/experimental_prover/pcs` on the branch, `crates/prover/pcs` on `main`, 7.3K lines), which reached the same
low-memory designs on its own: codewords kept up to a byte budget and rows encoded again (`Keep::{Whole, BeforeDeep,
Nothing}`, `set_low_memory`), weights never written out (`Terms`, more general than our `LaneTensor`), trees cut above
their leaves (`CutTree` keeps one sixteenth, against our half).

| module | lines | class | action | removed: import / prune only |
|---|---:|---|---|---:|
| `src/whir.rs` | 4,052 | b (L1, L5, L6; L8, L9 for speed) | upstream's `whir.rs`, `whir_lanes.rs`, `stack_open/basis.rs`; else prune the dense prover kept as the tests' oracle (about 620 lines, used by tests only *[measured]*), `Low::Table` (about 150, never built by `pcs_claim`) and their tests | 4,052 / about 1,600 |
| `src/ntt/additive_ntt_f64.rs` | 3,056 | b for the dense encodes; c for `Source::Blocks`, `compact_lanes`, `sparse_log` (about 500) | upstream's `ntt/*` (2.8K, the same basis and twiddles *[read]*); a rewrite of ours alone saves nothing | 3,056 / about 50 |
| `src/whir_induce.rs` | 662 | a | inside upstream's `whir` (369 lines there) | 662 / 75 |
| `src/merkle.rs` | 544 | b (L1) | upstream's `merkle.rs` once the tree hash is a parameter | 544 / 0 |
| `src/whir/adversarial.rs` | 467 | test | goes with the dense oracle it compares with | 467 / about 300 |
| `src/whir_config.rs` | 260 | a | `verifier::WhirConfig`, already a dependency; about 220 of the 260 lines are test-only here *[measured]* | 260 / about 220 |
| `src/ntt/additive_ntt_f64/adversarial.rs` | 257 | test | goes with the NTT | 257 / 0 |
| `src/{whir_ntt_ext,transcript,lib,ntt,pack}.rs` | 339 | a; b (L1) | upstream's; Flock uses only `pack`'s `LOG_PACKING` and `PaddingSpec`, which move into Flock | 339 / about 100 |

Its only client is `pcs_claim`, through eleven items: `merkle::{Shake320, Hash40}`, `whir::{KeptCodeword, LaneTensor,
Low::Eq, LaneJob, ProverConfig, eq_bits, commit_skipping, commit_tree_skipping_into,
dense_lane_inner_products_skipping, recursive_prover_with_lane_tensors_batch,
recursive_prover_with_lane_tensors_owned}`.

### 3.3 `vendor/flock-42422001` (9,358)

All (c): nothing upstream to import (§7). "Dead at skip 3": every π1 variant runs the skip zerocheck at 3
(`univariate/src/verifier.rs:364-374`), so leanVM's own skip-6 zerocheck, kept beside ours, is reached only by tests.

| module | lines | what is live | action | removed |
|---|---:|---|---|---:|
| `src/zerocheck/multilinear.rs` | 2,032 | all: the bit passes, the storing pass, the table rounds | keep; its AVX-512-without-GFNI tier (125) and its aarch64-only scaled pass (100) are §11's tier question | 0 to 225 |
| `src/lincheck.rs` | 1,568 | about 1,010 | drop `QuirkyPoint`, `build_quirky_eq_table`, `outer_product`, `prove_padded_capture_s_hat_v` (dead) and their tests; inline the `LincheckCircuit` trait (one implementation) | 120; 450 with the tiles of other tiers |
| `src/zerocheck/univariate_skip_optimized.rs` | 1,341 | three functions, about 60 lines (`c_s`, `small_challenges`, `medium_challenges`) | delete the rest: leanVM's skip-6 round 1, its NEON kernels, its 289 lines of tests | about 1,280 |
| `src/zerocheck/skip.rs` (ours) | 921 | about 420 on a GFNI build, plus the 103-line portable round 1 | fix the skip at 3: drop `round1_words`, `round1_folded`, `Rows`; `round1_generic` a test oracle at most | 330 to 400 |
| `src/zerocheck/bit_fold.rs` | 599 | all | keep (upstream's `bit_fold.rs` shares its ancestor, not its API: §4, "Not worth asking") | 0 |
| `src/keccak.rs` (ours) | 565 | about 495 | the block's layout from `leanvm_statement::keccak_flock`, which states it a second time; `RC`, `RHO`, `keccak_f` from the one Keccak (§5); `row_values_walk` to the tests | 130 to 170 |
| `src/zerocheck.rs` | 506 | about 118 (`send_round`, `ZerocheckClaim`, constants) | delete `prove_packed_padded`, `equality_tail`, `PAIR_PASSES` and their tests | 388 |
| `src/ntt.rs`, `src/ntt/inv_table.rs` | 554 | one use: the 8×8 extension matrix of round 1 | a GF(2^8) NTT of at most 64 points, a third additive NTT; a direct Lagrange computation in `F8` replaces it (about 40 lines) | about 500 |
| `src/zerocheck/univariate_skip.rs` | 352 | `SplitEq`, `build_eq`, `ntt_extend_vec` (about 165) | delete the `cfg(test)` oracles and tests | 187 |
| `src/field/{gf2_8,phi8_tower}.rs`, `src/field.rs`, `src/lagrange.rs` | 437 | part | φ₈ and its Lagrange weights are stated again in `leanvm_statement::flock` (73 lines): one source; `F8` reduced to what round 1 needs | 220 to 320 |
| `src/{transcript,witness,slice,lib}.rs` | 272 | all | the `Transcript` trait has one implementation (`Chain` in `univariate/src/prover/flock.rs`): the prover writes to the chain | about 160 |
| `tests/keccak.rs` | 211 | | keep | 0 |

Totals: 2,400 lines by deleting only what is dead at skip 3, no kernel rewritten; 3,300 with the shared definitions
stated once and the 8×8 matrix; 4,000 to 4,500 with the tiers of other CPUs dropped. A Keccak-f-only, skip-3-only
prover written from first principles is an estimated 3,100 to 3,500 lines and 400 of tests *[inferred from the live
functions' sizes]*, against 9,358.

### 3.4 `pcs_claim` (3,016)

| module | lines | class | action | removed: with upstream's prover / without |
|---|---:|---|---|---:|
| `src/mask.rs` | 1,439 (52 of library, 1,387 of tests) | a for the library; c for the tests | `data_index` and `embed_point` are `lean_pcs_verifier::zk::{data_index, point}` (the same formulas *[read]*; already a dependency); `embed` is used only by the file's tests; the tests check the masking lemmas on real encodings (§11, D6) | 52 / 52 |
| `src/lean_pcs.rs` | 505 | c, part duplicate | keep `k320`, the EVM words, the wrappers; `PcsClaim` repeats `lean_pcs_verifier::PcsClaim` only because our `F192` is not `verifier::E` (§5); `first_level_rows` (55) is a test helper in the library | about 255 / about 70 |
| `src/lib.rs` | 440 | c | keep the elements' bytes, `FreshWords`, `mapped_words`; `Commitment`'s internals go with our prover | about 240 / about 20 |
| `src/lean_pcs/tests.rs`, `tests/*` | 632 | test | the byte-equality and self-consistency tests go if the prover is upstream's | about 380 / 0 |

### 3.5 `membership/quotient` (9,987), `membership/evm` (2,238), `evm_link` (1,623)

Nothing in current leanVM replaces these: `flock::quotient` lives only on `PCS-openings-aggregation` (`651453c6`);
upstream has no Cantor basis, no generic scalar or channel, and its transcript is a Keccak-f duplex, not our
Keccak-256 chain. Almost nothing is dead *[measured]*.

| module | lines | class | what it is for | action | removed |
|---|---:|---|---|---|---:|
| `quotient/src/ntt.rs` | 3,800 | c; b (L10) for its lanes | the Lin, Chung, Han transform in the novel basis of the Cantor basis, between coefficients and values on aligned cosets, and π1's and π2's polynomial kernels; one engine generic over a `Kind` (forward, inverse, cube), one lane backend by `cfg`: 627 lines of AVX-512, AVX2, NEON and portable lanes, 702 of engine, 323 of lane types, 1,040 of folds, prefixes and interpolation, 276 of AVX-512 fast paths, 787 of tests | keep; its 8-lane layer (about 950) from leanVM's `f192x8` after L10; a rewrite would have the same shape. Not the WHIR prover's NTT: the same field and butterfly, another basis and domain, and that one is an encoder (forward only, row-major, Merkle sinks). `gfni_reduce` (53) is copied between the two files. Only `interpolate_prefix` is unused | about 800 with L10 |
| `quotient/src/v5z/tests.rs`, `tests/v5z_hiding.rs` | 793, 289 | test | | the revealed values' uniformity is tested twice, with the helpers `rank` and `coordinates` copied: merge | about 150 |
| `quotient/src/circuit.rs` | 663 | c | the χ-gate builder and the membership circuit | `check_k`, `CheckError` test-only, `n_inputs` example-only; the random rows (`RANDOM_ROWS`, `RandomShape`, `Src::Free`) are wired, then unwired by `half::padded_sigma`: a leftover, but the Lean's `kc3-dump-circuit` differential reads them (§11, D8) | about 30; 60 more with D8 |
| `quotient/src/v5z/{prover,verifier,layout,index,circuit}.rs` | 1,655 | c | v5z | keep. `layout.rs`'s `W` layout equals upstream's `zk` layout *[read]*, but upstream resamples on bad events and draws its masks otherwise: importing it changes the proof and the Lean's coin model | about 10 |
| `quotient/examples/v5z_statement_vectors.rs` | 485 | Lean-facing | `membership-v5z-differential`'s input | keep | 0 |
| `quotient/src/half.rs` | 376 | c | v5z's labels, the pole condition, `padded_sigma` | `label` is unused; `seeded`, `double_poles` serve an example and tests | 4 to 54 |
| `quotient/src/domain.rs` | 340 | c | the Cantor basis and the scalar transform | `evaluate` test-only; its parallel fused scalar transform (about 125) repeats the engine: reduce to a reference loop only if π1's `E`-columns hold their speed | 17; about 90 more after a measurement |
| `quotient/examples/v5z_memory.rs` | 291 | example | a memory profile, cited in `V5Z.md` §8 | drop, or keep as the one profiler | 291 |
| `quotient/src/{poly,transcript,scalar,statement}.rs` | 629 | c | | keep; `poly` splits (`mul_x` is π2's) | 0 |
| `quotient/examples/v5z_bench.rs`, `benches/membership.rs` | 111, 132 | | the same measurement twice | one, with `REPEAT` | about 100 |
| `quotient/src/opening.rs` | 109 | c | a wrapper over `pcs_claim::lean_pcs` whose `Commitment` and `Claim` repeat `PcsClaim`'s fields | dissolve | about 80 |
| `evm/src/v5z.rs` | 790 (320 without tests) | c | the ABI, the deployment | `claims_contract`, `decode`, `Ending::Return` (about 75) are test scaffolding in the library: `cfg(test)` | 0 |
| `evm/src/adversarial.rs` | 628 | test | attacks, and a walker that checks revm's gas | keep | 0 |
| `evm/src/codegen.rs` | 352 | c | the nodes' EVM code | keep: it shares only four arms with the leanVM line's | 0 |
| `evm/src/lean5.rs` | 253 | Lean-facing | writes `formal/Evm5/Evm5/Graph.lean` | keep | 0 |
| `evm/src/{record,contract}.rs` | 197 | c | the recording scalar and channel | its core (hash-consed graph, `Sym`, constant folding) is written again in `leanvm/statement/src/evm/record.rs`: once, in `evm_link` | about 60 |
| `evm_link/src/machine.rs` | 595 | c | revm with `FIELD_MUL` and the frames | close to minimal; `gas_by_code` has no reader | about 20 |
| `evm_link/src/{lib,front,assemble,op}.rs` | 997 | c | the compiler and assembler | keep; `Program::checks` has no caller | 0 |

### 3.6 `leanvm/statement` (4,336), `leanvm/gf2_linear` (266)

| module | lines | class | action | removed |
|---|---:|---|---|---:|
| `src/transcript.rs` | 850 | c | keep: the Keccak-256 chain, `FsShape`, the paired sumcheck, generic over the scalar. Line 389 takes Keccak-256 from `revm`, line 130 Keccak-f from `primitives` | 0 |
| `src/field.rs` | 425 | a (a copy) | a fork of leanVM `42422001`'s `verifier/src/field.rs`, the third field of the workspace: aliases of the one field and an extension trait (`pow`, `masked`, `sum`) | about 350 to 395 |
| `src/layout.rs`, `ring_tower.rs` | 392, 341 | c | keep (not read in full) | 0 |
| `src/evm/{codegen,record,kernel,deploy}.rs` | 893 | c | the recorder's core to `evm_link`; `kernel.rs` (140: the ring weight's EVM code) only serves π1's own contract (§11, D1) | about 50; 200 more with D1 |
| `src/{keccak_flock,flock_min,flock}.rs` | 681 | c | Flock's verifier; becomes the one statement of the block's layout and of φ₈ | 0 |
| `src/{scalar,multilinear,shapes,lib}.rs` | about 330 | c | keep | 0 |
| `tests/*` | 381 | test, Lean-facing | "structured terminal = walked terminal" is checked three times (`keccak_terminal.rs`, `lean_keccak_block.rs`, `univariate/tests/lean_keccak_vectors.rs:479`); two of them write Lean inputs | 0 |
| `gf2_linear/src/lib.rs` | 266 | c | one user (`univariate/src/prover/weight.rs`), a crate of its own because `leanvm_univariate` forbids `unsafe`: keep | 0 |

### 3.7 `leanvm/univariate` (9,744) and `leanvm/rec` (12,225)

All (c), and mostly intrinsic. Current leanVM proves Keccak by GKR over its rounds and has no `SHA3` table: nothing
there replaces π1's prover, bus or quotients (§7, last paragraph).

| module | lines | what it is | action | removed |
|---|---:|---|---|---:|
| `rec/src/pi2/prover.rs` | 1,448 | formulas compiled to 8-lane kernels, the quotient on the extension coset, `h` on `V`, the openings; no code by architecture | intrinsic to the speed; the cheats of `prove_cheating` sit in the prover's body behind `test-support` (about 60) | 0; about 100 with D4 |
| `univariate/src/prover/weight.rs` | 1,323 | the piece model, `round`, and `round_pair` (the same, reading the words once for four sums) | `Weight::sum`, `Weight::new` are test-only or dead (about 80); `round` is `round_pair`'s fallback for small blocks and the main line's round: the reference shape never takes it (§12) | about 80; 140 more with D1, if no supported shape (32 to 1,000 signatures) takes the fallback (only the reference was run) |
| `univariate/src/prover/quotients.rs` | 1,319 | the scheduler of the prefix quotients, the numerators (not read in full) | two drivers for one job (`prefix_quotient`, `prefix_quotients`); an inline `mod leanvm_univariate_domain` that belongs in `domain.rs` | 0; about 80 after a measurement |
| `univariate/src/verifier.rs` | 938 | `Shape`, the reduction, the stack's column lists, `weight_at`, `batch` | intrinsic; `layouts()` (25) is test-only | 25; about 40 more with D1 |
| `rec/src/circuit/plan.rs` | 878 | the witness replayed from a plan: templates compiled to a bit program run on 64 permutations at once | exists only for the speed (the compiler's own witness takes about a minute at `2^24`); held equal to it by `tests/witness_plan.rs` | 0 |
| `rec/src/circuit/{compile,layout,spec,units,keccak16,keccak}.rs` | 3,403 | the compiler of π1's verifier into π2's circuit (not read in full); `keccak16::D16` is the Keccak-f template, `keccak::Sponge` Keccak-256 over it | `spec::example` (about 70) is test-only | about 70 |
| `rec/src/pi2/{verifier,circuit,contract,adapt}.rs` | 2,084 | π2's PIOP, its circuit type, its contract; `adapt.rs` (210) bridges `circuit::spec` to `pi2::circuit` | two circuit types and an adapter, left from two development branches (§11, D3); `contract.rs` repeats `univariate/src/contract.rs`'s skeleton (about 150 lines in common), which goes with D1 | 0; 350 to 500 with D3 |
| `univariate/tests/lean_keccak_vectors.rs` | 690 | Lean-facing: `UniKeccakTest`'s input | keep | 0 |
| `univariate/src/prover/{prove,batch,bus,prints,trace,columns,flock,poly,check,stack,fingerprint,setup,opening}.rs` | about 2,700 | π1's prover; `prints.rs` and `fingerprint.rs` are the bus fingerprints, not debug output | dead: seven items of `poly.rs`, `Stack::new`, `Config::low_memory` (always `false`); test-only in the library: `check.rs` with `bus::{all_leaves, heap}` (about 170), `Report`, `Clock`, `MEMORY_PROBE` (about 60) | about 150; `batch::prove` (68) with D1 |
| `rec/src/pi2/synth.rs` | 579 | synthetic circuits for `tests/pi2.rs` | test-only code compiled into the library: move to `tests/` | 0; about 550 with D4 |
| `univariate/src/{contract,domain,claims,stacks,heap}.rs` | 1,212 | the recorded verifier and π1's own contract; the Cantor basis a second time, over `leanvm_statement::K` | `domain.rs`'s three vanishing functions are test-only (about 75 with their tests); its basis repeats `quotient::domain::beta` and goes with the one field (§5); about 165 of `contract.rs` are π1's own contract (D1) | about 75; 165 more with D1 |
| `rec/tests/*` | 3,396 | | §8 | about 270 |
| `univariate/tests/{prove_real,flock_skip,flock_keccak,evm_vectors,keccak_vm}.rs` | 1,296 | | §8 | about 120; 300 more with D1 |

## 4. Changes proposed to leanVM

Ranked by what they remove here over what they cost there. L2 to L4 are a few lines each and together let the three
base crates go (5.9K lines); L1, L5 and L6 make our 9.6K-line WHIR prover replaceable. None changes a leanVM proof.

| | change | where in leanVM | size | for leanVM's own users | risk | unlocks here |
|---|---|---|---:|---|---|---|
| **L1** | **`lean_pcs_prover` on the one prover**: the tree hash a parameter of the optimized `pcs` (stable's `TreeHash<N>`), the fold grind in its two fold loops, `open_points` in its `stack_open` | `crates/prover/pcs` (`merkle.rs`, `whir.rs`, `stack_open.rs`), `lean_pcs/prover/Cargo.toml` | about 170 | needed by leanVM itself: `main` deleted the stable tree `lean_pcs_prover` is built on; and leanPCS gets about 3x faster (§6.1) | none for leanVM's proofs: Keccak-256 stays the default, its fold grinds are zero bits (`identical_proofs` covers it) | the precondition of deleting `pcs` |
| **L2** | **batched SHAKE256 from a given state** | `keccak256/src/lanes.rs` (`shake_many_with` already hands a zero state to `absorb_group`: expose it) | about 12 | lets leanPCS's `ShakeTree` skip a zero prefix as its Keccak-256 `LeafHasher` does | low | our `hash.rs` (1,250) |
| **L3** | **`pub struct Chunks`**; optionally `chunks_mut2`, `chunks_mut_zip` (in `c445e3d5`, removed since) and `chunks_mut3` | `crates/prover/parallel/src/lib.rs` | one word; about 45 with the options | a public type its own functions already return | none | `parallel` (1,016); without the options we port 12 call sites |
| **L4** | **`From<verifier::E> for F192` and back, `F192::pow`**; `element_bytes`, `element_of_bytes` public | `crates/prover/primitives` (the stable tree had the `From`s); `lean_pcs/verifier/src/lib.rs` | about 15, and two words | the conversion every user of both crates writes | none | five copies of `to_e`/`of_e`, three of the elements' bytes |
| **L5** | **open a commitment more than once**: `&ProverData` and `impl AsRef<[F64]>` for the stack in the optimized opening | `crates/prover/pcs/src/whir.rs`, `lean_pcs/prover/src/lib.rs` (`open` takes `Committed` by value) | about 30 | any user with several claims on one commitment (leanPCS's own claims are one point each) | low: the owned low-memory path must stay | π2's `Q` (several claims), the kept setup commitment, the membership index |
| **L6** | **leading-lane commitments in `lean_pcs_prover`**: rows padded with zeros to whole leaves in the level-0 opening, leaves hashed from the zero-prefix state (L2) | `lean_pcs/prover/src/lib.rs` (`ShakeTree::leaves` asserts every lane committed) | about 25 | tables that end in zero lanes cost what they hold | low | commitments up to the last nonzero lane |
| **L7** | **affine dispatch** (`affine`, `for_each_affine`: each worker the same contiguous range every call) | the pool's dispatch, `crates/prover/parallel/src/lib.rs` | about 75 | may help its own sumcheck folds on a multi-CCD EPYC (not measured there) | medium: the pool's core | 9 call sites; first measure what a plain dispatch costs us (no figure exists) |
| **L8** | **interior zero lanes and compact lanes** in commitments and openings | a lane map in the encode and a spread in the leaf hash, `crates/prover/pcs` | 150 or more, on its hot path | none today (leanVM's stack is dense) | medium | `T`'s 36 compact partner lanes and `Q`'s zero lanes; first measure the prover without them |
| **L9** | **known lane products, one lane pass for several openings** | `crates/prover/pcs/src/whir.rs` | about 60 | small | low | the out-of-domain products reused, π2's batch |
| **L10** | **lane permutes and blends, limb access and a wide reduce on the 8-lane types** | `crates/prover/primitives/src/field/f192x8.rs`, three backends | about six operations a backend | little | low | `quotient::ntt`'s own lane layer (about 800). The audit listed the missing operations against the stable tree's `lanes`, which `main` deleted: to redo against `f192x8` |
| L11 | the aarch64 three-lane Keccak (our `hash.rs:638-800`) | `keccak256` | about 160 | Apple silicon only (upstream's NEON is two lanes) | low | our speed on the Mac |
| L12 | the Keccak VM's execution public at `9d50c92a3` (branch `sha3-three-steps-per-block`) | that branch's `leanvm_core` | not sized | none: a dead branch | none | the trace in process: `prover/dump_keccak/*`, most of `Trace::load`, `bench.sh`'s checkout and patch (about 220), and a default test of π1's prover (§8) |

**Not worth asking.**

- **Flock back in leanVM**: it replaced Flock by `keccak_gkr`; nobody else would use it.
- **BitFold from leanVM's `primitives`**: its `bit_fold.rs` (969 lines) descends from the file ours does, but folds
  rows of 8 to 128 bytes column-major; ours folds rows of 1, 2 and 4 bytes row-major. About 100 to 150 lines there for
  545 here, of no use to leanVM.
- **An allocator flag** for 0.02 GB.
- **`E::frobenius` public and a hardware product in `verifier`**: that crate is portable integer code on purpose;
  our provers' field does both already.

## 5. One field, one Keccak

**Today.** Four field types, all `u64` limbs with bit `i` the coefficient of `x^i`, the reduction `0x1B`, and `c0, c1,
c2` with `y^3 = y + 1` *[read]*:

- `primitives::field::{F64, F192}` (vendored `c445e3d5`): what every prover computes on.
- `leanvm_statement::field::{K, E}`: a fork of `42422001`'s verifier field, what π1's and π2's verifiers compute on.
  About 80 conversions to and from `F192` in π1's and π2's provers.
- `leanvm_verifier::{K, E}` (`acec1409`): at the boundary with `lean_pcs_verifier`.
- `stable_primitives::F64`: in `pcs_claim`'s tests.

Six Keccak-f: ours (`primitives::hash`); leanVM's `keccak256`, already on the provers' hot path through
`fiat_shamir_prover`; `leanvm_verifier`'s portable one under `lean_pcs_verifier`; `revm`'s
(`statement/src/transcript.rs:389`, `evm_link`'s machine); Flock's own (`flock/src/keccak.rs:199`, with a fourth table
of round constants); `sha3` in tests. The big-endian 24-byte element exists three times, `root_halves` twice, `k320`
twice.

**Target.** Everything we compute on is leanVM's optimized `primitives::field::{F64, F192}`; every hash our code
calls is `keccak256`; the transcript stays `fiat_shamir_prover`. `leanvm_verifier::E` appears only where `pcs_claim`
calls `lean_pcs_verifier`. What stays ours: the two Keccak-256 chains for the EVM (`statement/src/transcript.rs`,
`quotient/src/transcript.rs`) and the two `Scalar` traits; their wire formats differ (24-byte against 32-byte
scalars), so one for both lines would change proofs and contracts.

**The evidence** *[measured]*. On h4, `primitives` and `parallel` replaced by `experimental_primitives` and
`experimental_parallel` at `acec1409` through Cargo renames:

- Alone, `pcs` fails with 51 errors: 42 from `uninit_vec` (ours returns `Vec<T>`, upstream's `Vec<MaybeUninit<T>>`)
  and `Stream::copy`'s destination; the rest `test_rng`, `parallel::affine`, `chunks_mut_zip`, `chunks_mut2`,
  `shake256_320` and its batch from a state, `hash::LANES`, `fill_eq_table_uninit`, `Stream::new`.
- With a 199-line shim that re-exports upstream and adds those items, `cargo check --workspace --all-targets` passes
  without a warning, and the release tests of every crate pass, `openings_are_lean_pcs_byte_for_byte` and
  `v5z::tests::proofs_are_pinned` included (one failure, `graph5_lean_is_current`, because that copy has no `formal/`).
- Not run on it: the ignored tests, any benchmark, AVX2 or aarch64 builds, Miri. The shim's `affine` is a plain
  dispatch and its SHAKE from a state hashes the zero prefix again: it shows the API and the proofs, not the speed.
- The CPU-tier machinery of leanVM (`experimental_tiers`, `tier-rustc`) is not needed: the crates are ordinary
  `cfg(target_feature)` crates and built as git dependencies under our flags.

**Speed, from the code** *[read; nothing measured]*. Upstream's batched Keccak on AVX-512 has the same in-register
transposes as ours and computes only the first row in the last permutation, which ours does not; its field kernels are
`c445e3d5`'s algorithms with an in-register reduce. Expect equal or better. To measure: `bench.sh` on an idle h3, and
the AVX2 tier on h2.

**Steps**, each leaving every proof as it is:

1. **Now, with no change to leanVM**: `leanvm_statement::field` becomes aliases of `primitives::field` and a
   30-line extension trait (about 350 to 395 lines and the 80 conversions go; `field.rs:184` already states the two
   agree limb for limb and `evm/machine.rs:19` tests it). Keccak-256 in `statement/src/transcript.rs` from
   `primitives`, not `revm`; Flock's `keccak_f`, `RC`, `RHO` from `primitives::hash`. One `k320`, `element_bytes`,
   `root_halves`, `element_word` in `evm_link::wire`. Then `revm` is a dependency of the test machine only: a prover's
   build is about 40 crates instead of about 200 *[measured: `cargo tree`, 39 for `quotient`, 176 for
   `leanvm_statement`, 202 for `leanvm_rec`]*. The gas harnesses of `univariate/src/contract.rs` and
   `rec/src/pi2/contract.rs` (`GasReport`, `measure`, `parity`) move behind the `machine` feature or to the tests.
2. **After L2, L3, L4** (and L7 or its measurement): the Cargo rename. Port the 27 `uninit_vec` sites, the 3 `Stream`
   sites, `LANES`, `mul_by_g`, `fill_eq_table`; the tests' `test_rng` becomes `rand` with upstream's `test-util`
   (`StdRng::seed_from_u64` then `random::<F192>()` draws the same three words as our `ext()` *[inferred]*, so seeded
   vectors stay); `LEANVM_NUM_THREADS` becomes a call to `parallel::set_num_threads` in the benches. Delete
   `primitives`, `parallel`, `allocator`.

## 6. The WHIR prover and `pcs_claim`

### 6.1 Import it, or keep it

*[measured]*, h4, 8 cores, dense random words, one claim, commit + open in ms. The machine was loaded (48 to 83):
indicative.

| `n` | ours (160 bits, SHAKE), codeword not kept | ours, kept | `lean_pcs_prover` (stable tree, 160 bits) | leanVM's stable `pcs` (128 bits, Keccak) | leanVM's optimized `pcs` (128 bits, Keccak) |
|---|---:|---:|---:|---:|---:|
| 24 | 33 + 59 = 92 | 31 + 45 = 76 | 92 + 105 = 197 | 94 + 61 = 155 | 26 + 28 = 53 |
| 26 | 103 + 120 = 224 | 99 + 84 = 183 | 356 + 306 = 662 | 370 + 192 = 562 | 110 + 85 = 195 |
| 28 | 440 + 490 = 930 | 450 + 420 = 870 | 1,610 + 1,529 = 3,139 | 1,769 + 1,140 = 2,909 | 499 + 463 = 961 |

Peak memory at `n = 28`, each harness holding one more 2 GiB copy: ours 7.0 GB not kept, 10.0 GB kept; the optimized
`pcs` 8.75 GB (it keeps the 4 GiB codeword; `set_low_memory` would not); `lean_pcs_prover` 9.4 GB. Not measured: the
optimized `pcs` at 160 bits with SHAKE, which it cannot run before L1 (its openings would take 1.29 times the level-0
rows and the fold grinds, as ours do); and our structured tables, `T` and π2's `Q`, where our extra features act.

What leanVM's optimized `pcs` has and lacks, against what `pcs_claim` uses *[read]*:

| ours | upstream |
|---|---|
| commitments up to the last nonzero lane | yes in the optimized `pcs`; `lean_pcs_prover` asserts every lane committed (L6) |
| low-memory commits, rows encoded again | yes, by a global budget, not our flag a commitment |
| leaf digests released | yes, better (`CutTree`) |
| weights never written out | yes, more general (`Terms`) |
| the table freed by its opening (`open_owned`) | yes, and only that: nothing opens a commitment twice (L5) |
| several openings on one commitment at once (`open_batch`) | no (L9) |
| interior zero lanes skipped, compact lanes | no (L8) |
| out-of-domain lane products reused | no (L9) |
| `commit_in` (one working allocation), `mapped_words`, `FreshWords` | no; thread-local scratch and jemalloc's huge pages. These three are the membership prover's memory plan, not PCS: they stay ours |
| the tree hash a parameter, fold grinding | the stable tree only (L1) |

The cost of going without L8 and L9 *[inferred]*: `T`'s encode does about 2.3 times the NTT work (64 dense lanes
against 28 and 36 compact) with about 1 GiB more, perhaps 15 to 25% of the membership prover; `Q` encodes 64 lanes
instead of 47 and keeps 4 GiB instead of 3; each claim on `Q` reads the stack again.

**Proposal.** L1 first, since leanVM needs it. Then, on an idle h3, `bench.sh` with `pcs_claim` on `lean_pcs_prover`
after L1, L5 and L6:

- within noise of today: delete `pcs`, and L8 and L9 are not needed;
- slower: either L8 and L9 go upstream (150 to 210 lines on leanVM's hot path for our two tables), or our prover
  stays as `crates/whir`, pruned of its dense oracle, `Low::Table` and `whir_config` (about 7.6K lines), until they do.

Importing the optimized `pcs` brings its `primitives` and `parallel`: do it after §5's step 2, or two pools and two
field types share the process.

### 6.2 Proof bytes

`cargo test --release -p pcs_claim --lib -- lean_pcs --include-ignored` passes on h4 *[measured]*: our openings equal
`lean_pcs_prover`'s byte for byte at `n` = 16, 17, 18, 20 (partial stacks, zero lanes, batched, owned, kept or not)
and at `2^24`, `2^26`, `2^28`. Read on both sides: the lane order and the leaf (the absent lanes' zeros, then the
row), the node (SHAKE256-320 of left then right), the paths (all three provers call
`fiat_shamir_prover::merkle::open`), the root as two scalars, the NTT's basis `{1, x, ..}` with the same normalized
table, the folds, query counts and grinds (all from `lean_pcs_verifier::config`), the out-of-domain point, the round
message, the order within a level. Covered by the test only, not by reading: the tail sumcheck's message, the two
SHAKE implementations, the query windows. Not checked: that the optimized tree equals the stable one byte for byte
(leanVM's `identical_proofs` states it).

## 7. Flock

**Nothing to import** *[read: `git log`, `git ls-tree` over the copy's 1,745 branches]*.

- `4af2cdddd7` "Replace BLAKE2S by KECCAK-256 (#636)" (2026-10-23), whose parent is `42422001`, deletes `crates/flock`
  and adds `keccak_gkr`. No ref dated after it has a Rust file with "flock" in its path.
- The Flock refactoring branches (`perf/flock-world-class`, `refactor/flock-objects`, `stack/r3-flock-api`,
  `flock-flat-modules`, `flock-flatten-folders`) forked on 2026-09-30, were never merged, and are larger (8.0K to
  10.0K lines) than `main`'s last crate (7.3K). leanVM did not shrink Flock before removing it.
- A Keccak block in Flock exists only on `sha3` and `sha3-three-steps-per-block` (`9d50c92a3`): three permutations a
  block with a dense θ, the design `FLOCK.md` rejects for the contract.
- `42422001`'s `flock` as a git dependency cannot give our bytes: its provers take leanVM's BLAKE2s transcript, its
  skip is 6 (ours 3), its `eq` point is always sampled (ours squares of one draw in π1-rec4), and it would bring that
  commit's `primitives` and `pcs`.
- `keccak_gkr`'s `skip_clmul.rs` and `skip_gfni.rs` share the idea, not the code: four bit-level rounds of a GKR
  layer by RMFE embeddings, against our univariate skip on φ₈ cosets through a GF(2^8) extension matrix (their module
  documentation and heads were read, not every kernel).
- Current leanVM has no GF(2^8) type, no φ₈, none of its Lagrange functions.

**So**: the crate stops being "vendored, unchanged but for": it is this repository's Flock prover for the Keccak-f
block, derived from `42422001`, at `crates/leanvm/flock`. §3.3 has what it sheds. What the verifier fixes stays bit
for bit: the seven fixed `eq` coordinates then the drawn ones, round 1's 8 values on the coset, `z`, `log n − 3`
rounds of two scalars, `v_a`, `v_b`, `α`, 11 lincheck rounds of two scalars, the 64 slices; the committed vectors
(`keccak128_rec4.txt`) and `REFERENCE_PRINTS` are the check.

**Tracking leanVM's current VM** is the only way to import Keccak proving, and it is a new protocol, not a cleanup:
π1 on the `KECCAK` opcode and `keccak_gkr` (twelve layers of sumchecks: more hashing in π1's verifier, so a larger π2
circuit, already 99.6% of `2^24` at 400 signatures), a new statement, new Lean for the VM, the block and the
recursion's graph. Not evaluated here.

## 8. Tests and examples

332 tests, 37 ignored; 16.3K lines of test code.

**Redundant.**

- `quotient/examples/v5z_bench.rs` and `benches/membership.rs`: the same measurement (one, with `REPEAT`; `bench.sh`
  reads the line `prover total`).
- `quotient/tests/v5z_hiding.rs` and `v5z::tests::revealed_values_are_uniform_by_the_padding_rows`: the same property,
  the helpers copied.
- "Structured terminal = walked terminal" three times (§3.6).
- `univariate/tests/keccak_vm.rs` and `evm_vectors.rs` overlap on the main line (parity on a sample stream, then on
  real ones).
- `rec/tests/pipeline.rs` and `pi2_real::real_end_to_end` both prove π2 of the real π1-rec4 proof and verify its
  openings; one adds π1 and the timing, the other the contract and the attacks. One setup helper would serve both: the
  chain record → compile → adapt → `Spec::of` → `Setup::new` → digest → IV is typed again in `pipeline.rs`,
  `pi2_real.rs`, `lean_statement_keccak.rs` and `witness_plan.rs`.
- Helpers copied: `deep` (a thread with a large stack) seven times, `hex` five times, `padded_example` twice,
  `to_e`/`from_e` in two test files.
- In `pcs`: about 800 lines compare the fast paths with the in-crate dense prover, while `pcs_claim` compares the same
  paths with leanVM's prover byte for byte. They differ in one thing: the dense oracle runs at the tiny shapes Miri
  needs, leanPCS starts at `2^16` words. `print_lean_levels` asserts nothing.
- In `pcs_claim`: `changed_openings_are_rejected` tests leanVM's verifier again; `claims_and_payloads` overlaps
  leanVM's `the_claim_bytes_follow_the_layout`.
- In `primitives` and `parallel`: everything, once the crates are leanVM's (it has the same tests and the same
  `hash_throughput` bench).
- Tests of code §3.3 deletes: Flock's in-file tests of the skip-6 zerocheck (about 630 lines) and, in
  `univariate/tests/flock_skip.rs`, `round1_at_six_is_leanvms`, `zerocheck_at_six_is_leanvms` and the skips 4 to 6 of
  `round1_folded_is_the_generic_round1`. The rest of `flock_skip.rs` tests Flock's internals and belongs in Flock's
  `tests/`.
- Design-time reports: `rec/tests/counts.rs`'s `count_report` and `transcript_shape` with most of `counts/count.rs`
  (239); `prove_real.rs`'s `keccak_prover_benchmark`, which the pipeline supersedes for the deployed figure;
  `quotient/examples/v5z_memory.rs`.

**Misplaced.** Test-only code compiled into libraries: `rec/src/pi2/synth.rs` (579), `univariate/src/prover/check.rs`
(129), `pcs_claim::lean_pcs::first_level_rows`, `evm/src/v5z.rs`'s `claims_contract` and `decode`.
`quotient/tests/lean_field_vectors.rs` tests `primitives`.

**Missing**, and worth more than what the list above removes:

- **No default test runs π1's prover.** Every test of `prove_real.rs` and `pipeline.rs` is ignored and needs a trace
  dumped by a patched leanVM `9d50c92a3`. `REFERENCE_PRINTS` is checked only by hand or by `bench.sh`. A small
  committed trace would give the default test without L12 (the 128-signature trace is 92 MB; a small one's size was
  not measured).
- **The deployed pipeline is the body of an ignored test** (`rec/tests/pipeline.rs:44-257`): `leanvm_rec` has no
  prove or verify function, and nothing depends on it.
- **No constant pins the real `2^22` membership proof**: `proofs_are_pinned` uses a small circuit, the bench prints
  the digest.

**Lean-facing writers** (keep; a change of their output goes with `formal/`): `univariate/tests/lean_keccak_vectors.rs`
(690), `rec/tests/lean_{circuit_keccak,graph_keccak,statement_keccak,pi2_prover,pad_counts}.rs` (1,120),
`statement/tests/lean_keccak_{tables,block}.rs`, `quotient/examples/{v5z_statement_vectors,dump_circuit,
dump_v5z_circuit}.rs`, `quotient/tests/lean_{beta,field}_vector*.rs`, `evm/src/lean5.rs`. None serves a removed
protocol; all but `lean_pad_counts` now write leanPCS data ahead of a Lean that still states the previous PCS, so
their outputs are unread today. `dump_circuit.rs` and `dump_v5z_circuit.rs` feed different differentials
(`Kc3Circuit`, `Kc5Circuit`): not duplicates.

## 9. Target layout

No `vendor/`. One leanVM revision for everything imported. The sizes are column C's of the table below.

```
crates/
  evm_link/        the graph compiler and assembler, the recorder's core, the wire formats (element bytes, K320,
                   root halves); feature `machine`: revm, for tests only                              about 1.7K
  pcs_claim/       leanPCS as the EIP's claim: K320 payloads, the EVM words, the memory plan (mapped words),
                   the masked layouts' tests; its prover is leanVM's `lean_pcs_prover`                 about 2.1K
  cantor/          from `quotient`: `domain`, `ntt`, `mul_x`: the transforms of v5z, π1 and π2         about 3.3K
  membership/
    v5z/           today `quotient` without the transforms: circuit, half, layouts, index, prover,
                   verifier, transcript, scalar                                                        about 5.1K
    evm/                                                                                               about 2.2K
  leanvm/
    statement/     the VM's tables, Flock's verifier, the chain, the recorder's nodes, the workloads   about 3.7K
    flock/         today `vendor/flock-42422001`: the Keccak-f block's Flock prover                    about 5.9K
    gf2_linear/                                                                                        0.3K
    univariate/    π1                                                                                  about 8.9K
    rec/           π2, with a `pipeline` module (setup, prove, verify) the tests and the bench call    about 11.1K
```

From leanVM, as git dependencies at one revision of the branch that has leanPCS on the one prover: `verifier`,
`lean_pcs_verifier`, `lean_pcs_prover`, `primitives`, `parallel`, `pcs` (through `lean_pcs_prover`), `keccak256`,
`fiat_shamir_prover`, `allocator`, `bench_harness`.

While our WHIR prover is kept (§6.1): `crates/whir/` (today's `pcs`, pruned, about 7.6K), and `pcs_claim` stays at
about 2.9K. The names `cantor` and `v5z` are suggestions: `quotient` is named after leanVM's `flock::quotient`, which
the membership proof no longer is.

| crate | today | A: cleanup | B: with the imports | C: with §11's recommended decisions |
|---|---:|---:|---:|---:|
| `primitives` | 4,854 | 4,100 | 0 | 0 |
| `parallel` | 1,016 | 1,000 | 0 | 0 |
| `allocator` | 35 | 0 | 0 | 0 |
| `pcs` (`whir`) | 9,637 | 9,150 | 0 | 0 |
| `flock` | 9,358 | 6,050 | 6,050 | 5,900 |
| `pcs_claim` | 3,016 | 2,930 | 2,050 | 2,050 |
| `quotient` (`cantor` + `v5z`) | 9,987 | 9,290 | 8,360 | 8,360 |
| `membership/evm` | 2,238 | 2,180 | 2,180 | 2,180 |
| `evm_link` | 1,623 | 1,700 | 1,700 | 1,700 |
| `leanvm/statement` | 4,336 | 3,940 | 3,940 | 3,740 |
| `leanvm/gf2_linear` | 266 | 266 | 266 | 266 |
| `leanvm/univariate` | 9,744 | 9,450 | 9,450 | 8,850 |
| `leanvm/rec` | 12,225 | 12,050 | 12,050 | 11,100 |
| **total** | **68,335** | **about 62,100** | **about 46,000** | **about 44,100** |

Estimates from line ranges and the audits' counts, not from trial edits. A's `pcs` figure prunes only what needs no
decision (`whir_config`, `Low::Table`, the test-only NTT entries); the full prune (7.6K) pays only if the prover
stays.

## 10. Sequencing

Every step is one or a few commits on a feature branch, each with the default tests, and before a merge the pins of
step 0 and an adversarial review. A step that touches a prover's hot path also takes `bench.sh` on an idle h3
(medians of five interleaved runs against the commit before) and is kept only within noise.

**0. Pins.** What every later step is checked against:

- the real `2^22` membership proof's digest and index commitment as constants, in an ignored test;
- `REFERENCE_PRINTS` (π1's stream and openings, π2's stream and openings) and the committed vectors;
- the two contracts' bytecode digests (`v5z_bytecode_is_pinned`; π2's contract has no such test: add it) and their
  gas reports;
- `bench.sh`'s medians on an idle h3, and the AVX2 figure on h2.

**1. Deletions that need nothing** (no hot path touched; about −4.4K):

- the unused dependencies (`pcs` in three crates, `bincode`, `serde`);
- `primitives`' `x4.rs`, `x8.rs` and dead functions (760);
- Flock's code dead at skip 3 with its tests (2,400), after §11's D2 is answered yes;
- `pcs`'s `whir_config`, `Low::Table`, test-only NTT entries (about 500);
- the dead and test-only items of §3.5 to §3.7; `allocator` from leanVM; the stale comments
  (`rec/Cargo.toml:3,9,24`, `rec/src/pi2/mod.rs:10`, `prover/setup.rs:6`, `rec/tests/witness_plan.rs:2-5`,
  `keccak_vm.rs:3`);
- the renames out of `vendor/`: `crates/whir`, `crates/leanvm/flock`, and `crates/{primitives,parallel}` until
  step 4; headers, `AGENTS.md` and the READMEs follow.

**2. One field and one Keccak inside the repository** (§5, step 1; about −0.4K): `leanvm_statement::field` as
aliases, the conversions removed, Keccak-256 from one place, the wire helpers once, `revm` behind `machine`. The
verifiers' arithmetic changes type, not values: the vectors, `REFERENCE_PRINTS` and the bytecode pins are the check,
and `bench.sh`, since π1's verifier runs inside the pipeline's setup.

**3. Structure** (moves and merges; about −1.4K):

- `cantor` split from `quotient`; `opening.rs` dissolved; the bench and the example merged; the hiding tests merged;
- a `pipeline` module in `leanvm_rec` that the test and `bench.sh` call (the thread hand-off of
  `pipeline.rs:113-170` kept as it is); `synth.rs` and `check.rs` to the tests; the test helpers once;
- the recorder's core in `evm_link` (node creation order kept, so the bytecode is the same);
- Flock's shared definitions from `leanvm_statement` (the block's layout, φ₈, the Lagrange weights) and its 8×8
  extension matrix computed directly (about −900): the committed vectors are the check. Flock then depends on
  `leanvm_statement`, which is free of `revm` since step 2.

**4. leanVM's changes, then the imports** (about −16K):

- leanVM: L1 to L6 accepted, the leanPCS branch rebased on `main`; our pin moves to it (the `stable_primitives`
  dev-dependency goes with the stable tree).
- `primitives`, `parallel`, the hashes from leanVM (§5, step 2): default tests, then `bench.sh`. If the plain
  dispatch costs, L7 or the nine `affine` sites keep a local helper.
- `pcs_claim` on `lean_pcs_prover`: `bench.sh` decides between deleting `pcs`, asking for L8 and L9, or keeping
  `crates/whir` (§6.1).
- `quotient::ntt`'s lanes from leanVM's `f192x8` after L10: `bench.sh` on h3, h2 and the Mac, since this is the
  transforms' inner loop on three backends.

**5. The decisions of §11**, each on its own.

## 11. Decisions for the maintainer

| | decision | removes | loses |
|---|---|---:|---|
| **D1** | drop `KECCAK_MAIN` and `KECCAK_REC3` with π1's own EVM contract (only π1-rec4 is deployed, and it has no contract) | about 300 in `univariate/src`, 200 in `statement`, 300 of tests, three vectors (67 KB) | "π1 alone as a contract" (8,081 B, 232,243 gas) in `AGENTS.md`; the only test that runs the recorder and codegen on π1's large graph as EVM code (π2's own parity covers the deployed line); the Rust counterpart of the Lean's `keccakMain` and `keccakRec3` verifiers (`UniKeccakTest` reads their vectors; no Lean build breaks, and the Lean still uses `keccakRec3`'s definitions) |
| **D2** | Flock at skip 3 only: delete leanVM's skip-6 zerocheck kept beside ours | 2,400 (in A above) | the tests "our skip at 6 is leanVM's" (`zerocheck_at_six_is_leanvms`, `round1_at_six_is_leanvms`); no proof changes |
| **D3** | which CPUs must be fast: AVX-512 with GFNI only, or also AVX2 (h2, the NUC) and aarch64 (the Mac) | 700 to 1,200 in Flock (the tiers of other CPUs), about 220 in π1's prover (`quotients.rs:159-222, 827-858`, `prints.rs:124-216`) | speed on the dropped targets; the proofs stay the same everywhere through the portable paths |
| **D4** | π2's tests on small circuits built by the real compiler instead of `synth.rs`, then drop the prover's `Compiled::E` branch | about 550 | `synth`'s sinks cover formula shapes the real compiler may not emit |
| **D5** | one circuit type in `leanvm_rec` (the compiler emits `pi2::circuit::Circuit`; `adapt.rs` goes) | 350 to 500 | nothing in Rust, but `formal/RecCircuit` and `formal/RecStatement` transcribe both types and the adapter: with the Lean port, not before |
| **D6** | `pcs_claim::mask`'s tests (1,387 lines: the masking lemmas checked on real encodings, `W`'s layout, `T`'s kernel and partner layouts, four full-size or longer runs), now that the Lean proves zero knowledge | 1,387, whole: the tests share their solvers and cancellation helpers, so a partial cut saves little | the only executable check of the layouts on leanPCS (the Lean states the previous PCS); leanVM has no equivalent for `T`'s |
| **D7** | L8 and L9 upstream, or our WHIR prover kept (§6.1) | 9.6K if imported; 2.0K (the prune) if kept | to decide on a measurement: the speed of `T`'s and `Q`'s commitments, or 150 to 210 lines on leanVM's hot path |
| **D8** | the random rows of `circuit.rs`, wired then unwired | 60 to 80 | the Lean's `kc3-dump-circuit` differential reads them |
| **D9** | the trace in process (L12) | about 220, and π1's prover gets a default test | a commit on a dead leanVM branch, and that revision's prover in our build |

Recommended: D1 and D2 yes; D3 keep AVX2 and aarch64 (the membership prover's AVX2 figures are published in
`PERF_PROVER.md`), dropping only the AVX-512-without-GFNI tier (125 lines), which none of the machines in use runs; D4 yes if a
pass over `pi2.rs`'s cases shows the compiler reaches them; D5 and D8 with the Lean port; D6 keep, at least until the
Lean states leanPCS; D7 by `bench.sh`; D9 no.

## 12. What the deployed path and the tests execute

*[measured]* A build with `-C instrument-coverage` on h4, one prover thread: first what `bench.sh` runs (the
membership bench, the pipeline on the 128-signature trace, `gas_report` and `real_end_to_end`; all four pass, the
pipeline with its reference prints), then every default test. Lines are those that carry a code region outside test
modules (26.8K of the 36.3K lines of code outside tests; `evm/src/lean5.rs`, a `cfg(test)` module in a file of its
own, is counted).
Only code compiled on x86-64-v4 with GFNI is counted: the AVX2, NEON and portable arms are outside it. `pcs`'s own
tests did not finish under the instrumentation (stopped after 20 minutes), so its last two columns are not separated;
`parallel`'s `pool` tests need more than one thread.

| crate | lines | run by the deployed path | by tests only | by neither |
|---|---:|---:|---:|---:|
| `flock` | 3,801 | 1,994 (52%) | 1,438 | 369 |
| `pcs` | 4,251 | 2,942 (69%) | 1,309 together | |
| `primitives` | 1,236 | 731 (59%) | 435 | 70 |
| `parallel` | 363 | 219 (60%) | 13 | 131 |
| `pcs_claim` | 518 | 411 (79%) | 103 | 4 |
| `membership/quotient` | 3,486 | 2,921 (84%) | 430 | 135 |
| `membership/evm` | 595 | 358 (60%) | 227 | 10 |
| `evm_link` | 832 | 781 (94%) | 9 | 42 |
| `leanvm/statement` | 1,852 | 1,357 (73%) | 345 | 150 |
| `leanvm/gf2_linear` | 82 | 72 (88%) | 10 | 0 |
| `leanvm/univariate` | 4,486 | 3,528 (79%) | 443 | 515 |
| `leanvm/rec` | 5,298 | 4,144 (78%) | 827 | 327 |
| **total** | **26,800** | **19,458 (73%)** | 4,518 | 2,824 |

So 27% of the compiled code is off the deployed path. It agrees with the audits, file by file (lines run by the
deployed path, of the file's lines):

- **Flock**: `univariate_skip_optimized.rs` 25 of 353, `zerocheck.rs` 15 of 143, `univariate_skip.rs` 39 of 151,
  `skip.rs` 243 of 659 (its `round1_words`, `round1_folded`, `round1_generic` and `Rows` are run by tests only),
  `lincheck.rs` 211 of 498 and `zerocheck/multilinear.rs` 756 of 1,076: more than the compiler's dead-code lint
  finds, since the tiers chosen at run time (the tiles and passes a GFNI build never takes) compile but do not run.
- **`pcs`**: `whir.rs` 1,425 of 2,111, `whir_induce.rs` 269 of 429, `additive_ntt_f64.rs` 1,034 of 1,340,
  `whir_config.rs` 0 of 111.
- **`primitives`**: `field/x8.rs` 0 of 184 (its own tests only).
- **`leanvm/rec`**: `pi2/synth.rs` 0 of 393, `circuit/spec.rs` 186 of 416 (`example` and the call helpers).
- **`leanvm/univariate`**: `prover/check.rs` 0 of 82; `contract.rs` 79 of 229 (π1's own contract);
  `prover/batch.rs:160-217` (`batch::prove`, the main line's) and `prover/prove.rs:539-583` are run by nothing, no
  default test running π1's prover; `prover/weight.rs:482-621` (`Weight::round`, `round_pair`'s fallback) is not run
  at the reference shape, nor `Weight::sum` (`397-445`).
- **`leanvm/statement`**: `evm/kernel.rs` 0 of 97 and `evm/deploy.rs` 0 of 57 (π1's own contract, the gas tooling).
- **`membership/quotient`**: `ntt.rs` 1,295 of 1,633 (258 by tests only, 80 by nothing).

The reports, the line ranges (`cov-ranges.py <file>`) and the profiles are in `~/minimal-audit/` on h4
(`cov-report.txt`, `prod.lcov`, `all.lcov`).

## 13. What this audit leaves on h4

Under `~/minimal-audit/` (nothing elsewhere): `leanPCS/` (the copy of `e0524670` without `formal/`), `cov/`,
`target-cov/`, `prof-prod/` and `prof-tests/` (the coverage build and its profiles), `target-main/`, `prim-audit/`
(the swap experiment, 1.4 GB, with its logs `swapA..E*.log`),
`pcs-audit/` (the timing harness and its logs), `flock-audit/` and `memb-audit/` (the dead-code experiments' scripts
and results). To delete once this plan is read.
