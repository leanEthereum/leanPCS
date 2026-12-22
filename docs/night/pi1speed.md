<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# π1's prover time on 8 AVX2 cores (night run `pi1speed`, 2026-12-19)

The goal: make π1 (the inner proof of the 128-signature Keccak-VM trace) much faster to prove on 8 AVX2 cores, under
three decisions:
- the current recursion (π1-rec4 → π2v8) stays byte-identical, and a π1 redesign goes into a separate third benchmark,
  "fast recursion";
- the recursion's gas stays under 75,000;
- Keccak-f[1600] stays everywhere: no arithmetization-friendly hash.

This run delivers one prover change that keeps every byte (§1). For the fast-recursion design it gives measured cost
shares and estimates (§2–§4); none of that design is built.

**Status (2026-12-21).** §1 is kept. The gas figures (50,552, "3,560 gas a claim declared", π1's claims hashed into
`K320` payloads) are π2v8's in the frame-of-claims model, history: π2v10 pays 41,480 and hashes each of π1's claims
with `h40` (`eipfaithful.md` §7). `lvmnative.md`, cited below, is another run's note, not kept in this repository.

Base: `rec-opt` (`3ada4189`). Builds (AVX2: `-C target-cpu=x86-64-v3 -C
target-feature=+pclmulqdq,+vpclmulqdq,+gfni,+aes`; AVX-512: AGENTS.md's flags). Timed on an Intel Core Ultra 7 265 (Arrow Lake, AVX2,
8 P-cores, `taskset -c 0-7`) and on an AMD EPYC 9355P (AVX-512, `taskset -c 0-7`). The benchmark is `crates/leanvm/rec/tests/pipeline.rs` in its default low-memory mode,
`LEANVM_NUM_THREADS=8`, `PIPELINE_REPEAT=3`. Each run's figure is the median of its three warm passes; the
baseline and the change ran interleaved, three runs each.

## 1. Built: the zerocheck skips copied Keccak-f blocks (`89076bf6`), the same proof

**The observation.** π1's padding `SHA3` rows all hold the same thing: Keccak-f of `END_BIT·e₁₆`, the padding row's
input. At 128 signatures 17,712 of the table's 32,768 rows are active, so 15,056 of Flock's blocks (46%) are copies of
one block. Every pass of Flock's zerocheck computes `Σ_hi eq_hi[hi] · S(hi)` over tasks `hi`: the high part of the
split eq table times `S(hi)`. `S(hi)` depends only on task `hi`'s bytes and on weights that every task shares
(`eq_lo`, the fold's matrices, the Lagrange weights). So tasks with equal bytes have equal `S`. The sum then equals
`Σ_hi w[hi] S(hi)`, where `w` sends each task's weight to the first task with the same bytes and is 0 on the copies,
which are skipped. `F192` addition is exact, so the message is the same bit for bit; only the order of the additions
changes.

- `flock::keccak::block_dedup(z)`: in a valid witness every slot is the output of a row, so a block is a function of
  its 25 input lanes. Blocks are grouped by their input lanes; `rep[i]` is the first block with block `i`'s input.
  For a `z` that is not a valid witness, the zerocheck's message would be that of another `z`, and the proof fails
  either way: the grouping touches completeness only.
- `multilinear::Dedup` (`canonical`, `weights`) and `PackedWitness::{with_dedup, task_weights}` decide when two tasks
  are equal. A task inside one block equals the same task in that block's first copy. A task spanning several blocks
  equals another task when their blocks' first copies are the same, in order.
- The kernels that use it: round 1 (`round1_rows` on AVX2 with GFNI, `round1_bytes` on AVX-512), level 0
  (`bytes_gfni_avx2`, `bytes_gfni`), the pair passes (`bit_round_pair_kernel`, `pair_lanes`) and the storing pass,
  where a copied task's folded chunks are copied from its first copy's. The other kernels (other targets, other
  skips) ignore the weights and compute every task, with the same result.
- Tests:
  - `flock` `zerocheck::skip::tests::copied_blocks_skipped_give_the_same_zerocheck` (64 blocks: 8 distinct, the same
    8 again, two more, then the generator's padding) at skips 3, 4 and 6 and both eq points, with and without the
    skipping: equal claims, so equal transcripts. It passes in AVX2 and AVX-512 builds.
  - The pipeline's pins (`6d1721f5 / dd9036d2 / aa63bde2 / 62302112`; π1's stream is the committed
    `keccak128_rec4.txt`) are unchanged in AVX2 and AVX-512 builds.
  - `flock_skip` and `flock_keccak` pass.

**Measured** (3 interleaved runs each, medians of 3 warm passes):

| | `rec-opt` | with `89076bf6` | |
|---|---:|---:|---:|
| **AVX2: π1-rec4 to its stream** | 1.496 / 1.503 / 1.503 s | **1.304 / 1.321 / 1.310 s** | **−0.19 s (−13%)** |
| AVX2: Flock (zerocheck, lincheck, slices) | 0.501 / 0.500 / 0.503 | 0.309 / 0.313 / 0.314 | −0.19 s (−38%) |
| AVX2: π1's openings, π2's proof, π2's openings | 0.495, 1.339, 0.746 | 0.498, 1.343, 0.747 | even |
| **AVX2: pipeline total** | 4.066 / 4.088 / 4.093 s | **3.889 / 3.924 / 3.901 s** | **−0.19 s (−4.6%)** |
| **AVX-512: π1-rec4 to its stream** | 0.853 / 0.858 / 0.872 s | **0.725 / 0.725 / 0.726 s** | **−0.13 s (−15%)** |
| AVX-512: Flock | 0.331 / 0.329 / 0.344 | 0.197 / 0.196 / 0.197 | −0.14 s |
| **AVX-512: pipeline total** | 2.170 / 2.181 / 2.199 s | **2.032 / 2.037 / 2.038 s** | **−0.14 s (−6.6%)** |

Flock's stages on an AMD EPYC 9575F (AVX2 build, 8 threads): round 1 0.049 → 0.028 s, level 0 0.187 → 0.102 s, level 2 0.146 →
0.080 s, level 4 0.055 → 0.030 s, the storing pass 0.038 → 0.024 s. The table rounds (0.016 s) and the lincheck do not
skip copies.

Calldata, claims, gas (50,552), π2's circuit, the soundness and the Lean are unchanged.

## 2. Where π1's time goes now (Core Ultra, AVX2, 8 P-cores)

π1-rec4's phases on the Core Ultra at `rec-opt` (measured, `PIPELINE_NOTES=1`), with Flock as the change leaves it:

| phase | s | what scales it |
|---|---:|---|
| `C1` WHIR commit (`2^27` stack, `2^26.21` used) | 0.275 | `C1`'s stack: `q_flock` is `2^26` words of it |
| Flock | 0.50 → **0.31** | the active `SHA3` rows × `2^17` bits (§1) |
| heap, tree quotient | 0.09 | the heap, `2^22` `E` |
| the tables' leaves and `Q_W`'s parts | 0.233 | `SHA3`'s leaf (54.5 pieces of `n`), the copies |
| memory/bytecode leaves, constraints, `C2` chunks | 0.05 | |
| `C2` WHIR commit (`2^26` stack, `2^25.35` used) | 0.132 | the heap `T` and `Q_tree` (`2^22` `E` each, half of `C2`) |
| batching sumcheck (27 variables) | 0.163 | the longest stack (`C1`) |
| **π1's three openings** (`C1` `2^27`, `C2` `2^26`, `F` `2^23`) | **0.495** | about stack size; `C1` the largest |
| **π1 + openings** | **2.00 → 1.81** | |

The PCS part (two commits and three openings, about 0.90 s) is now half of π1. `C1`'s stack size (`2^27`) drives
0.5–0.6 s of it, through its commit, its opening and the batch's length. `C1` holds `2^26.21` words: `q_flock`
(`2^26`) plus every column (`2^23.26`: memory `4 · 2^20`, `SHA3`'s 86 columns `2.8M`, the rest). Those last `2^23.26`
words double the stack.

## 3. What π1 must provide, and the options (for "fast recursion")

What π2 needs from π1's verifier: few Keccak-f in its transcript (π1-rec4: 107; each is 122,880 of π2's positions,
about 14–17 ms of π2's AVX2 time, measured in `lvmnative.md`), few `E` operations, and a few single-point leanPCS
claims (each about 3,560 gas declared; π1's three are hashed into their `K320` payloads inside π2's circuit). π2's
circuit at 128 signatures uses 15,967,064 of `2^24` positions (95.2%; 0.81M free).

leanVM's own prover proves a comparable statement in 0.112 s on the Core Ultra (`lvmnative.md`). It commits `2^22.7` words in all
and proves Keccak by GKR, so its verifier has 775 permutations. π1 commits every round's state (`2^27.6` words in
all) and its verifier has 107. Those are the two ends of one trade: each GKR layer is about 40 inner permutations,
about 4.9M of π2's positions (0.6 s of π2 on the Core Ultra), so π2 rules out a GKR over all of Keccak's rounds and also a GKR
bus (the bus's GKR alone is 187 permutations in leanVM). A denser sponge (π1-rec4 already draws up to five
challenges a permutation and fills the rate with its messages, 107 against the 105 minimum on its stream, SPEC.md
§14.4) leaves little to gain on π1-rec4's own transcript. The levers that keep π1's transcript at about 107
permutations are therefore the ones that **commit less with the same verifier shape**. Every option below keeps
Keccak-f[1600] for the hash being proved and for the transcript.

Estimates are marked as estimates. "π1" means the proof to its stream plus its openings on the Core Ultra, after §1 (1.81 s).
Gas is the recursion's total (today 50,552); the cap is 75,000.

| option | what changes | π1 on AVX2 (est.) | π2 positions (est.) | gas (est.) | verdict |
|---|---|---:|---|---:|---|
| **A. Sparse `q_flock`**: padding blocks zero, not committed | the lincheck's constant pin becomes the active-row indicator; `q_flock` committed as one column a set bit of the `SHA3` count (5 cubes at 128 sigs, `2^25.11` words); `C1` `2^27 → 2^26` | **−0.32 s** (commit −0.14, opening −0.12, batch −0.06) → ≈ 1.49 | +≈ 60K (the ring term on 5 cubes) −≈ 120K (batch 26 variables: one Keccak-f fewer) | **50,552** (same claims) | **best first step** |
| B. Denser Keccak block (`k_log = 16`, `C` general) | `q_flock` `2^10` words a permutation; `v_c` sent; structured terminal with `C`'s 12 nonzeros a row | −0.29 s on top of A (Flock −0.15, `C1` `2^26 → 2^25`: commit and opening −0.14) → ≈ 1.2 | +≈ 25K (terminal), ±0 Keccak-f | 50,552 | second step; Flock kernels with a third witness |
| C. `q_flock` in its own commitment | 4 claims: `C1'` `2^24`, `Q` `2^26` | −0.2 s | +≈ 0.37M (a root, a `K320`) | +3,560 → ≈ 54,100 | dominated by A |
| D. Lower-degree `SHA3` leaf (commit `fp·o`) | `SHA3`'s leaf 54.5 → 28.5 pieces | −≈ 0.01–0.03 s | +≈ 7 copies in `Q_W` | 50,552 | small |
| E. One proof commitment (bus by GKR, constraints by sumcheck) | `C2` gone | −0.3–0.5 s | +≈ 190 Keccak-f (bus GKR) +≈ 70 (table sumcheck): ≈ +32M, `2^25`–`2^26` | ≈ 50K | **no**: π2 grows to 2–4×, slower overall |
| F. Keccak by GKR over some rounds (commit every `d`-th round's state) | `q_flock` ÷ `d`; GKR over `d − 1` rounds between committed states | up to −0.6 s | ≈ 40 Keccak-f a GKR layer; `d = 2` (12 layers): ≈ +59M | ≈ 50K | **no**: each GKR layer costs π2 ≈ 0.6 s on AVX2 |
| G. Smaller `C2` (heap, `Q_tree`) | the bus's product tree on `2^21` leaves is half of `C2` | — | — | — | open: no cheaper grand product without GKR rounds |

**A + B together** (estimate): `C1` at `2^25` (`2^24.11` of `q_flock`, `2^23.26` of columns); `C2` (`2^26`) becomes
the longest stack. On the Core Ultra, π1 plus openings ≈ 1.81 − 0.32 − 0.29 ≈ **1.2 s**, and the pipeline ≈ 3.9 − 0.6 ≈ **3.3 s**
(EPYC ≈ 1.75 s). Gas stays 50,552, π2's circuit stays at `2^24`, memory drops about 1–1.5 GB. **Under 1 s for the
pipeline is out of reach while π2 itself is 2.1 s on the Core Ultra** (π2's proof 1.34 s plus its openings 0.75 s, measured), as
`lvmnative.md` also finds. π1 alone at A + B + §1 would be about 1.2 s; below that, the floor is `C2` (heap and
quotients, about 0.45 s with its opening) and the quotients (0.3 s).

## 4. Design A, sparse `q_flock` (not built): the protocol change and its soundness

**The change** (a new variant, say `KECCAK_FAST`: its own Fiat–Shamir name and contract IV, its own vectors, its own
π2 circuit compiled from its recorded verifier; π1-rec4 untouched):

1. **The constant pin.** The block R1CS is linear (`A z ∘ B z = z`, every constant read through the constant wire),
   so `z = 0` satisfies every row of a block. Only the lincheck's pin `α³ eq(bits(const), χ_in') s_const` against
   the value `α³ · 1` forces the constant wire to 1 in every block. The pin's value becomes `α³ · Act(x_out)`, where
   `Act` is the multilinear indicator of the active `SHA3` rows and `x_out` the zerocheck's instance coordinates.
   A count's bit `b < r` owns rows `[2^r − 2^(b+1), 2^r − 2^b)` (SPEC.md §13, F1b), which is a subcube: its top
   `r − b − 1` bits are 1 and bit `b` is 0. So `Act(x) = Σ_(b < r set) (1 + x_b) Π_(b<j<r) x_j`, or `Act = 1` for
   a full table (bit `r`): at most about `2r` `E` products, from the announced row count's bits.
2. **Padding blocks are zero.** The prover writes zero blocks for padding rows. Their lane columns are set to what
   the copy identities then force (`in_16 = END_BIT`, every other lane 0). The bus never reads them: the leaf
   identity forces padding leaves to 1.
3. **`q_flock` committed sparse.** `q_flock = Σ_(b set) sel_b(x_top) · q_b(x_low)`, one column `q_b` of
   `2^(b + 11)` words a set bit (at 128 signatures: `2^25, 2^21, 2^19, 2^16, 2^15` words, `2^25.11` in all). The
   ring switch's weight `Φ(eq(p, ·)) = Σ_k c_k eq(p^(2^k), ·)` splits by the cubes' fixed top bits into five twisted
   terms, `Σ_k c_k eq(p_top^(2^k), top_b) · eq(p_low^(2^k), ·)` on `q_b`. Likewise `Q_W`'s `QflockSlot` term (the
   copies' combined slot table at `y(t)`) becomes one point a cube, times `sel_b(y_top(t))`. The verifier's
   `weight_at` evaluates five ring terms instead of one: about 5 × 1,664 products in π2, ≈ +60K positions,
   estimate. The Flock prover runs on the full logical witness, its zero blocks skipped as copies (§1).

**Soundness** (Q/ε). Nothing new is committed and no challenge is added. The pin is the same Schwartz–Zippel
argument: the lincheck's batching by `α` is of degree 3 as before, and the pin's claim
`Σ_inst eq(χ, inst) z_const(inst) = Act(χ)` forces the multilinear `z_const` to equal `Act`. So the constant wire is
1 on every active block, which then computes Keccak-f of its input port as before, and 0 on padding blocks, which no
relation reads. The ring switch and the copies are the same linear forms of the same polynomial `q_flock`, written
over its nonzero cubes. They are more relations in `C1`'s `ρ`-combination (≈ 116 → ≈ 124: `ρ`'s error
`123/|E|`, 159.9 bits after the lists, against 160.3). `C1` at `2^26` has a larger level-0 list than at `2^27`
(leanPCS: 86 at `n = 26`, between 86 and 58 at 27), costing about 0.3 bits on the rounds drawn after `C1`. The
weakest round stays the batch's narrow pairs (now 13 pairs and no plain round). π1's figure on leanPCS would be
about **139.3 bits** as `Q/ε` at `Q = 2^64` (π1-rec4: 139.61), estimate. The extracted witness is `C1` as committed,
its padding blocks zero.

**What it needs, in code** (estimate: one to two days with tests):
- `flock`: zero padding blocks; the lincheck's pin weight `Act` in `prove_padded_capture_s_hat_v_rows`.
- `leanvm_statement`: `flock_min`'s pin value (`keccak_flock`'s terminal reads `s_const` unchanged), the new variant
  and its recorder nodes.
- `leanvm_univariate`: `stacks::c1_columns` with the cube columns, `verifier::reduce`'s ring and slot terms on cubes,
  `weight_at`, the prover's `Weight` with five `TwistedMap`s, zero padding in `Trace::keccak_flock`.
- `leanvm_rec`: a π2 circuit compiled for it, and a pipeline entry `PI1_VARIANT=fast`.
- The vectors, written by `tests/prove_real.rs`.

## 5. What was not done, and why

- Design A and Design B are not built: each touches the verifier, its recorded graph, π2's compiled circuit and the
  vectors, more than the run's time allowed; they are specified above.
- The batching sumcheck over copied blocks (0.163 s on the Core Ultra) is not done. The ring weight is a sum of 64 twisted eq
  terms, each a product of an instance factor and a word factor, so the padding blocks' contribution is
  `Σ_word C_pad(word) Σ_k c_k E_k eq(p_w^(2^k), word)`, with `E_k` the twisted eq summed over the padding instances:
  `2^11` words × 64 terms, computed once. It is not wired into `Weight`'s generic pieces; the estimated gain is −0.04
  to −0.06 s, as a prover change with the same proof.
- Witness generation of the copied blocks (each padding block's Keccak-f computed again) costs about 0.01 s: not worth
  changing.
- The `C1` and `C2` commits of stacks that are mostly zero in their upper half: the PCS side (leanVM `10e6fd15`'s lane
  shapes skip zero lanes) is `lean_pcs_prover`'s (`nowhir.md`). π1's `C1` (`2^26.21` of `2^27`) would gain there with
  no change to π1.
