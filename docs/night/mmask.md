# Night note `mmask`: cheaper zero-knowledge masks for the membership prover

Goal: make the membership prover (v5c on `night-opt`) cheaper by masking less, keeping zero knowledge over plain
leanPCS openings with a bound comparable to v5z/v5c's. Result: **the pruned layouts** — only the lanes the
zero-knowledge constructions use carry masks: `W` has 42 nonzero lanes of 64 (64 before), `T` 35 (64 before). The
proof format, the transcripts, the verifier and the contract are unchanged (the masks are the prover's private
choice); the honest proofs verify with `lean_pcs_verifier` as before. Measured: **AVX2 8 P-cores (Core Ultra 7 265) 2.09–2.13 →
1.98–1.99 s (−5 to −7%), AVX-512 8 cores (EPYC 9355P) 1.043 → 0.995 s (−4.6%)**, peak memory unchanged (3.89 → 3.91 GiB). The zero-knowledge
bound is v5z's (§3). The rest of this note says why the structural costs (`W` at `2^26`, `T` at `2^28`) cannot be cut
with masks alone, and what failed (§5).

**Status (2026-12-21).** The pruned layouts are deployed (v5c, as v5d's PIOP). The figures below were measured with
`crates/whir`'s prover (its zero-prefix sponge state, `whir::Spread`), removed the same night (`nowhir.md`); every
commitment is now `lean_pcs_prover`'s. The format paragraph's 313 B and 35,776 gas are the frame-of-claims model's
(today: `eipfaithful.md`).

## 1. Where the masked tables' cost is

On 8 threads, AVX2 code (EPYC 9355P, `examples/v5z_memory.rs`, `night-opt` at `e928d58e`): `W` 0.26 s (layout 0.02, commitment
0.19) + its opening 0.18 s; `T` 0.71 s (commitment) + its opening 0.73 s; the rest (index, `h`, `q`, `b`, the index's
opening) about 0.33 s. Synthetic tables of the same shapes (`crates/pcs_claim/examples/lane_patterns.rs`: commit and
open one claim, by lane pattern, `N=28`, 8 threads, AVX2 code on the EPYC):

| `2^28`, lanes | commit | open |
|---|---|---|
| 64 dense | 0.952 s | 1.213 s |
| `T` before (24 data + 4 dense partner lanes, 36 sparse) | 0.811 | 1.209 |
| `T` pruned (24 data + 4 dense + 4 short partners + `B_1`'s lane) | 0.800 | 1.077 |
| 28 dense, 36 zero interleaved (lanes 47 .. 63 zero) | 0.683 | 1.059 |
| 28 dense, 36 zero at the top (lanes 28 .. 63 zero) | 0.567 | 1.041 |

- A commitment is mostly its leaves' hashing: a row is 64 words (512 bytes), four SHAKE256 blocks, whatever its
  lanes hold; only a **zero prefix** of the row (the top lanes: row word `63 − l` is lane `l`) skips whole blocks
  (`whir`'s zero-prefix sponge state). Each skipped block saves about 0.1 s at `2^28`.
- An opening's cost is mostly its later levels (`f_1`, `2^{n−6}` elements of `E`, committed at rate `1/16`): fixed by
  `n`, whatever the lanes. Level 0's lane passes and its rows encoded again scale with the nonzero lanes.

So masks cost through the **number of nonzero lanes** (the encodes, level 0's passes and rows), and through **the
tables' sizes** (`W` four times its data, `T` twice its kernel layout), which fix the hashing and the later levels.

## 2. The pruned layouts

A lane is `a + 2g`: `a` its bit 0 (the first variable WHIR folds, the claim's coordinate `0`), `g` its group (lane
bits 1..5). Two fixed sets of groups (`pcs_claim::mask::PARTNER_DENSE`, `PARTNER_SHORT`):

  `D = {0, 1, 2, 3}`, `S = {4, 8, 16, 17, 18, 19}`, `G = D ∪ S` (10 groups).

`r` with `2^r ≥ |Q| + 2` (`|Q|` leanPCS's first-level queries: 288 / 289 at `n = 26 / 28`, so `r = 9`); the short
run `R = 2^{r+3} = 4096` positions (`pcs_claim::mask::short_run`), as v5z's `T` already had.

**`W`** (`2^26`, `d = 20`, data at `h = 1, a = 0`), `layout::masked_witness`:

| lane | `h = 0` half | `h = 1` half |
|---|---|---|
| data, `a = 0` (32) | uniform at `x < R`, else 0 | the data |
| partner, `g ∈ D` (4) | uniform at `x < R`, else 0 | uniform |
| partner, `g ∈ S` (6) | uniform at `x < R`, else 0 | uniform at `x < 64` (`H_RUN`), else 0 |
| partner, `g ∉ G` (22) | 0 | 0 |

v5z had every partner lane and every `h = 0` half uniform. The commitment leaves out the trailing zero lane (63), so
the opening's words are made without it (`layout::committed_witness`).

**`T`** (`2^28`, the kernel layout with partner lanes: slots `(f, a)`, masks in `N`, a multiple `μ κ` at `a = 0`,
the four `a = 1` slots free), `layout::kernel_masks`: dense in the groups `D` (both lanes, every position, as
before); at `x'' < R` at `a = 0` of the groups `4 ..= 24` (the data's and `B_1`'s) and at `a = 1` of `S`; **nothing**
at `a = 0` of the groups `25 .. 31` (no data) and at `a = 1` of the 22 groups outside `G`. 29 lanes zero (v5z masked
all 64; 36 of them sparse).

**Format.** No change: the claims, their points, the transcript `membership-v5c`, the calldata (313 B), the gas
(35,776) and the contract are v5c's. Only the distribution of the prover's masks changes (uniform on a smaller space
`M'`); pinned proof digests change with the masks' words (`proofs_are_pinned`, `completeness_on_membership`).

## 3. Zero knowledge

Theorems 1 and 5 of [`ZK_PLAIN_WHIR.md`](../ZK_PLAIN_WHIR.md) hold with the masks uniform on `M'` (Theorems 1', 5'),
with the same bad-coin bound and a smaller Merkle term; the application's argument ([`../membership/V5Z.md`](../membership/V5Z.md)
§4, [`mgas.md`](mgas.md) §2.2 for v5c) is unchanged, so **the zero-knowledge bound is v5c's: about
`2^-86.6 + Q · 2^-119` on leanPCS** (as asserted in `V5Z160.md` §5, an extrapolation of the Lean's bound on the previous
PCS), the grinding of `λ` its floor.

By Lemma 2 (the coupling `R ↦ R + ρ`), each theorem is the construction, for every data difference `δ` with
`δ(P) = 0` and every coins outside a bad set, of `ρ ∈ M'` with `V(embed(δ) + ρ) = 0` (`V`: the answers and the claim,
level 0's round polynomials, the rows at the queries, `f_1`). Lemmas 3 and 6 build `ρ` in three stages; each stage
already acts on few lanes, so the pruned constructions (Lemmas 3', 6') are the same stages on these lanes:

- **Stage 1** (`f_1`'s data part, `W`'s `h = 1` half or `T`'s `f_1 mod E κ`): three dense partner lanes whose fold
  weights `c'_g = eq(α_B, g)` form a `K`-basis of `E`, chosen among `D`. **(N1')**: `{c'_g}_{g ∈ D}` spans `E` over `K`.
  `D` is the 2-cube on the group's bits `t_1, t_2` (lane bits 1, 2; the others zero): with `x_b = α_b/(1 + α_b)` the weights are proportional to
  `1, x_1, x_2, x_1 x_2`, which span `E` unless `x_1 ∈ K` or `x_2 ∈ K + K x_1` with `x_1 x_2 ∈ K + K x_1`, i.e.
  unless `α_1 ∈ K` or `α_2 ∈ K` (`2 · 2^-128`; no field lies strictly between `K` and `E`).
- **The claim's moves (P)**: `ν ⊗ H` with `ν ∈ N'_α|_G` (the `K`-relations of `c'_g` over `G`, dimension 7), `H` at
  three in-lane positions `< 64` with `H(P^{x'}) = e` arbitrary (N2, unchanged). They must set the five values
  `σ(R'_0), .., σ(R'_4)`, `R'_j = (α_{B, ≤ j}, P_{B, > j})`: by Lemma 4c on `G`, solvable when **(N3')** the eight
  vectors `eq(R'_0..R'_4, ·)|_G`, `eq(φ^t(α_B), ·)|_G` (`t < 3`) are independent.
- **Stage 2** (the rows, and `f_1`'s other part): every nonzero lane's own short run (interpolants of degree
  `< 2^r`), three basis lanes solving `f_1`'s rest (for `T` among the dense lanes of `D`, whose `κ`-masks are dense: they
  solve the dense `φ`). Zero lanes have zero rows in both worlds and take nothing.
- **Stage 3 (Z)** (the out-of-domain answer's six points): `ν ⊗ G ⊗ κ`, `ν ∈ N_α|_L` (`L` the nonzero lanes), `G`
  at positions `< 2^{r+3}` (N4, unchanged): **(N5')** the nine vectors `eq(R^z_0..R^z_5, ·)|_L`, `eq(φ^t(α), ·)|_L`
  independent.

**(N3') and (N5') by triangular separation** (Lemma 4b on a subset). If for points `p_1, .., p_M` there are
multilinear products `F_k = Π_{b ∈ B_k} (t_b − κ_b) · Π_{b ∉ B_k} eq(t_b, 0)`, each supported (as a function on the
cube) inside the subset, with `F_k(p_k) ≠ 0` and `F_k(p_i) = 0` for `i > k`, then the `eq(p_i, ·)` restricted to the
subset are independent (a relation paired with `F_1, F_2, ..` in turn kills its coefficients one by one). For (N3') on
the group bits `1..5`, in the order `φ(α_B), φ²(α_B), α_B, R'_4, R'_3, R'_2, R'_1, R'_0`:

| point | `F` | support (groups) |
|---|---|---|
| `φ(α_B)` | `(t_5 − P_5)(t_1 − α_1)(t_2 − φ²α_2)` | `{0,1,2,3,16,17,18,19}` |
| `φ²(α_B)` | `(t_5 − P_5)(t_1 − α_1)` | `{0,1,16,17}` |
| `α_B` | `(t_5 − P_5)` | `{0,16}` |
| `R'_4` | `(t_4 − P_4)` | `{0,8}` |
| `R'_3`, `R'_2`, `R'_1` | `(t_3 − P_3)`, `(t_2 − P_2)`, `(t_1 − P_1)` | `{0,4}`, `{0,2}`, `{0,1}` |
| `R'_0` | `1` | `{0}` |

(`t_5 − P_5` kills every `R'_j`, which all have `P_5` there; `t_j − P_j` kills `R'_{<j}`.) The union of the supports is
exactly `G`: that is how `S` was chosen. The diagonal is nonzero unless `α_1, α_2 ∈ K` (`φ^t α_b = α_b`), or one of a
few dozen equalities `φ^t α_b = P_b`, `α_b = P_b`, `φ^t α_b = 1`, `P_b = 1` holds (each `≤ 3 · 2^-192` over `α`, drawn
after `P`; `P_b ≠ 1` holds always for `T`'s claim (its coordinates are `w/(1+w)`, `ζ/(1+ζ)` and `k_s/(1+k_s)`-type
ratios, never 1), and for `W`'s fails only at `t = 1`, `2^-192`). Indices: in (N3') `α_b` is `α`'s coordinate on
the group bit `t_b` (lane bit `b`), in (N5') on the lane bit `t_b`; both name `α`'s lane-bit coordinates, so
"`α_0, α_1, α_2 ∉ K`" below covers both. For (N5') on the lane bits `0..5` (`L` contains every
`a = 0` lane of the groups `0 ..= 24` and the partner lanes of `G`), the same order `φα, φ²α, α, R^z_5, .., R^z_0` with
`(t_5 − z_5)(t_0 − α_0)(t_1 − φ²α_1)`, `(t_5 − z_5)(t_0 − α_0)`, `(t_5 − z_5)`, then `(t_j − z_j)` for `R^z_{j+1}`:
supports `{0,1,2,3,32,33,34,35}`, `{0,1,32,33}`, `{0,32}`, `{0,16}`, `{0,8}`, `{0,4}`, `{0,2}`, `{0,1}`, `{0}` (lanes),
all in `L` (lanes 1, 3, 33, 35 are the partner lanes of the groups 0, 1, 16, 17 ∈ `G`). Conditions: `α_0, α_1 ∉ K` and
distinctness of the same kind.

**The bad set.** The genericity conditions are a subset of v5z's (which asks every coordinate of `α` and `z` outside
`K`) plus distinctness conditions of the same form at the separating points: `ε_Bad` is bounded as in §3 of
`ZK_PLAIN_WHIR.md`, below about `2^-122`; the `K`-conditions are `α_0, α_1, α_2 ∉ K` and those of (N2) and (N4),
as in the Lean's `MaskBad` for v5z (its deployed `BadBound` `9/2^128` an opening), the rest `2^-190`-type
distinctness conditions, a few dozen.

**Smaller sets fail (tested).** Five partner groups (two relations for five conditions) cannot meet (P); eight groups
forming the 3-cube on group bits `0..2` confuse `R'_3` and `R'_4` (they agree there up to a scale): both panic in the
construction (`five_partner_groups_are_too_few`, `a_three_cube_of_partner_groups_does_not_separate`). Eight well-chosen
groups do work numerically, but the independence is then a polynomial condition whose degree in `α`'s `K`-coordinates
gives only `~2^-58` by Schwartz–Zippel (the conjugates `φ(α)` have degree `2^64` as polynomials over `E`); the
triangular separation needs the 10 groups above and gives `2^-128`-type conditions, as v5z's.

**(V5), the Merkle hybrid.** The Lean's argument (`formal/ZK5End`, `LeafProgOpen.lean`'s `hunpred`,
`FlagStep.lean`) replaces every leaf's sponge chain from its **first** permutation call, which needs each unopened
row's first block (17 words, lanes 47..63) unpredictable given the view and the commitment's answer: `|E| · |K|^-k`
for `k` masked lanes in it.

- `W`: the first block holds 8 masked data lanes: `2^192 · 2^-512 = 2^-320` a call. The argument carries over as is.
- `T` as deployed: the first block holds one masked lane (`B_1`'s, 64 bits): the first-block argument fails (an
  adversary can guess that block, and a simulator programming an opened row's first call collides with a pre-proof
  query with probability about `Qpre · 289 · 2^-64`). It is not a leak: the argument must leave **every chain's first
  call to the real permutation** (unopened rows, opened rows and the simulator's alike) and replace and program from
  the **second** absorption, whose input `s_1 ⊕ B_2` is unpredictable because `B_2` (lanes 30..46: 13 masked lanes,
  832 bits) is uniform given the view and `B_1`: `2^192 · 2^-832 = 2^-640` a call. Stage 2 with one more query moves
  those lanes of an unopened row by any `τ` (tested). The Lean's Merkle hybrid must be rebuilt for this (one more
  layer of chain, its first call real); Theorems 1 and 5's algebra is unchanged.
- `T` with `layout::MASK_EMPTY_GROUPS` (short `μ` runs at `a = 0` of the groups `25 .. 31` too, 42 lanes not zero):
  the first block holds 8 masked lanes and v5z's first-block argument carries over as is, at about **+42 ms** on
  AVX2 (EPYC, AVX2 code: `T`'s commitment 0.695 → 0.720 s, its opening 0.656 → 0.673 s). Tested
  (`Support::pruned_t_first_block`); off as deployed. Turn it on if the Lean's hybrid is not to be rebuilt.

(Found by the adversarial review of this change; its other findings are fixed: `W`'s masks are checked present to the
end of their runs, the two-answer cases against `2^{r+5}`, the notation below.)

**Each masked commitment opened once**, the claim point fixed before the opening's coins, the masks independent of the
padding rows: unchanged. Statistical zero knowledge needs true randomness; deployed, ChaCha12 (computational), as
before.

**For the Lean** (later): `MaskBad`'s conditions at the separating points of the tables above (with `α_b ≠ 1`,
`z_b ≠ 1`, `P_b ≠ 1` from the `eq(t_b, 0)` factors); the masks' space `M'` (the `layout` functions); the Merkle hybrid
(`W` as v5z's; `T` from the second sponge block, or `MASK_EMPTY_GROUPS` on and v5z's); the deployed random streams
(`W`'s `h = 1` masks now `STREAM_W + 64 + lane`, zero lanes drawn from no stream: `V5z.End.deployed_coins` and
`Statement5`'s prover follow the Rust no more, beyond the leanPCS gap that existed). Lemmas 3 and 6's algebra needs no
new idea.

## 4. Tests and measurements

**Tests** (`cargo test --release -p pcs_claim --lib mask`, `-p quotient --lib v5z`, `-p evm`; on an AMD EPYC 9355P):

- `pcs_claim::mask`: Lemmas 3 and 6 take a lane support (`Support`: the full ones of v5z, the pruned ones), and every
  check asserts `ρ ∈ M'` (`assert_in_w_masks`, `assert_in_t_masks`: zero lanes zero, short runs short).
  `the_pruned_construction_cancels_the_view` (`2^20`, `2^18`; one and two answers), `the_pruned_partner_kernel_layout_
  cancels_the_view` (`2^22`, `2^20`), at full size (ignored, both pass: `2^26` and `2^28`, 33 s); the negative
  controls above; the whole opening's inventory at the same coins (`the_whole_opening_of_{w,t}_...`, on pruned tables),
  the unopened rows' blocks, and Lemmas 3', 6' at the coins of real proofs (`lemma_{3,6}_at_the_real_coins_of_{w,t}`,
  toy and full circuit: view cancelled).
- `quotient::v5z`: `the_tables_are_laid_out` checks the zero lanes (29 of `T`'s, 22 of `W`'s) and the runs;
  `the_openings_rows_carry_the_masks` and `level0_coins` check that a row word the openings show is nonzero exactly in
  the masked lanes; `completeness_on_membership` (ignored, real circuit: the three openings verify).
- `evm`: the contract = the Rust verifier on a real `2^22`-row proof, its openings accepted by `lean_pcs_verifier`,
  the calldata and frame attacks rejected (unchanged, passing).

**Prover** (`cargo bench -p quotient --bench membership`, `LEANVM_NUM_THREADS=8 taskset -c 0-7`, medians of five
interleaved runs, base `night-opt` `e928d58e`):

| | base | pruned |
|---|---|---|
| Core Ultra 7 265, AVX2 (x86-64-v3 + GFNI + VPCLMUL), 8 P-cores, 5 runs | 2.094 s | **1.992 s** (−4.9%) |
| Core Ultra, the same, 7 runs (later) | 2.131 s | **1.981 s** (−7.0%) |
| EPYC 9355P, AVX-512, 8 cores, 5 runs | 1.043 s | **0.995 s** (−4.6%) |
| peak memory | 3.89 GiB | 3.91 GiB |

(The Core Ultra's load average was 4–6 and two runs of each series of seven were disturbed: the columns are comparable, not
absolute. Undisturbed Core Ultra runs: base 2.08–2.14 s, pruned 1.94–1.99 s.)
Per stage (8 threads, AVX2 code on an idle EPYC, three interleaved runs, identical each time): `W` 0.263 → 0.238 s,
`T` 0.713 → 0.692, `T`'s opening 0.730 → 0.656, `W`'s words made again 0.019 → 0.009, `W`'s opening 0.181 → 0.165:
−0.143 s. On AVX-512 (EPYC) `T`'s commitment is 23 ms slower (0.289 → 0.312 s): its zero lanes take the commitment's
skipping path, whose rows are spread to whole rows before hashing (`whir::Spread`), where v5z's sparse lanes took the
compact path; on AVX2 the encode saved outweighs it. Skipping the spread's re-zeroing of lent buffers was tried and
is slower (0.316–0.321 s): rejected.

## 5. What masks alone cannot do (and dead ends)

- **`T` at `2^27`** (about 0.4 s and 1 GiB on the Core Ultra, per [`mprov.md`](mprov.md)). The masks that a one-point claim does
  not read must come from coordinates the claim reads with **fixed** weights (a Boolean `0`, or constants). Per
  in-lane position, `F` such fixed bits give `2^F` slots of which the claim reads one `E`-value: data density `3/2^F`
  for `E`-valued data. Rows need in-lane masks (the limb kernel, `F = 2`, `3/4`); `f_1` and the claim's round
  polynomials need masks the first fold mixes but the claim does not read, which only a Boolean lane coordinate gives
  (the partner bit: another factor `1/2`; `ZK_PLAIN_WHIR.md` §5 shows the limb kernel alone leaks). So `T`'s density is
  at most `3/8`, and its data (`9 · 2^23` `K`-words) needs `2^28`. `T` at `2^27` needs randomness that is not a mask:
  the padding rows', through `q` (which depends on them; `P = y h` does not, `h` vanishing at the padding rows' fixed
  points), with a rank theorem for every functional the whole opening reveals (about `3,000` elements of `E` at levels
  1..5, at every scale of the folds). Not proved; a research item.
- **`W` without `h`, by the padding rows** (`W` at `2^25`). The PCS's encoding domain contains the PIOP's domain `T'`,
  and the novel basis is the same: a lane's codeword at a point of `T'` is a sum of cells' values (a Möbius transform
  of the domain's blocks), so a row opened there shows cell values directly, which no padding randomness hides. Needs
  a PIOP domain disjoint from the encoding domain (a coset): a protocol change, not pursued.
- **Short masks in `f_1`** (hiding only `f_1`'s revealed functionals at levels `≥ 1`, not `f_1`): each level folds
  four variables, so a mask supported on few positions loses rank level by level (the final level, `2^6` coefficients
  at `n = 28`, is opened at 18 rows of 16: fully revealed); the masks must be dense in the high bits at every scale,
  that is dense. Stage 1's three dense partner lanes are the minimum.
- **A zero prefix for `T`'s rows** (one hash block of four, about 70 ms on the Core Ultra): needs lanes 47..63 zero, i.e. every
  nonzero `a = 0` group below 24. The data take 24 groups and `B_1` (`P`'s second digit, the `b` correction's constant)
  a 25th, at `(kind 1, digit 1)`: no bit order fits 25 groups below 24, and `b` cannot move (its claim weight is
  `k d eq(c, 0)`; elsewhere it would be read with another weight; removing the correction needs `ζ = Z'`, whose
  `B_1*(0)` lets a cheater shift the copy sum). `W`'s data fill every `a = 0` lane: no prefix either.
- **Fewer partner groups**: §3.

## 6. Next

- **Upstream**: leanPCS's own zero-knowledge mode (`lean_pcs_prover::zk::commit`, leanVM `5b22238c`) is `W`'s v5z
  layout (the data at `h = 1, a = 0`, every other word uniform): it can take `W`'s pruned layout as is (42 lanes of
  64 not zero, the same theorem), the verifier unchanged.
- The Lean: Theorems 1', 5' (the mask spaces and the separating points of §3), the Merkle hybrid's block.
- `T`'s commitment on AVX-512: the skipping path's spread before hashing (moot with `crates/whir` removed: the
  commitment is `lean_pcs_prover`'s).
- `T` at `2^27` by the padding rows' randomness (§5): the largest prize left in the masked tables.
