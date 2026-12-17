<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# `V5zCore`: the shared interfaces of the v5z Lean port (WP0)

WP0 of [`docs/LEAN_V5Z_PLAN.md`](../../docs/LEAN_V5Z_PLAN.md): the definitions and the statements (`Prop`-valued
definitions, no `sorry`, no `axiom`) the work packages are written against. A package **imports** the module named
below, **proves** the statement named, and adds its own library next to `V5zCore` in
[`formal/EndToEnd/lakefile.toml`](../EndToEnd/lakefile.toml) (same form: `srcDir = "../<Lib>"`, `globs`,
`leanOptions = { warningAsError = true }`) with a `#guard_msgs` axiom check of its end lemmas (as `Axioms.lean`
here). Merges are sorry-free. A package that needs an interface changed says so in its report and only adds to
`V5zCore` on its own branch.

## What is defined

| Module | Exports |
|---|---|
| `V5zCore.Field` | `CubicOver K E` (`finrank K E = 3`); `finrank_KE` and `instance : CubicOver K E` for mumbai's `K = BF64`, `E = BF64.Ext3`; `ofK_eq_algebraMap` |
| `V5zCore.View` | `Table n := Fin (2^n) → K`, `Table.eval` (`Σ_i eq(p, bits i) t_i`), `toColumn`, `toArray`; `OpenCoins n m nq` (`z`, `lam`, `α`, `Q`; a `Fintype`); `View n m nq` (`answers`, `value`, `rounds`, `rows`, `f₁`; a `K`-module); `view c P t`; its parts `stackClaims`, `weight₀`, `stack₀`, `foldsUpTo`, `roundAt`, `fold₁`, `leaf`, `firstBlock` |
| `V5zCore.Layout` | `Layout` (`n`, `dv`, `point`, `dataDim`, `dataOf`, `maskDim`, `maskOf`), `Layout.table`, `MasksInvisible`, `dataValue`; `selectLin`; `haLayout n` (`haDataSel`, `haMaskSel`, `haPoint`); `kerLayout` (`kerDataSel`, `kerMaskSel`, `kerPoint`, `kerSupport`, `kerPlace`, `kerSupportCard`); `Y`; `wLayout = haLayout 26`, `tLayout = kerLayout` |
| `V5zCore.Hiding` | `Layout.Cancels`, `BlockFree`, `ViewIndist`, `BadBound`, `sampleMask`, `OpeningDistinguisher`, `openExp`, `OpeningZK N2 ε` (at claim points meeting the point condition `N2`, the paper's (N2)); `Theorem1 N2 ε`, `Theorem5 N2 ε` |
| `V5zCore.Kc5` | `Kc5.gate`, `Cell`, `Term = Row ⊕ Fin 11`, `Wiring` (`σ`, `pins`), `pinCell`, `Owns`, `PoleAt`, `Peeled`, `P5z`, `edgeDen`, `termDen`, `errorsPart` (`B`), `copyPart` (`A`); statements `Wiring.ErrorsZero`, `Wiring.LinearCopyResidues`, `MergeY3`; `Kc5.label`, `Kc5.Params` (`R'`, `γ`, `wiring`, `hLabel`, `hSum`), `T'`, `ℓ`, `Sat`, `Params.P5z` |
| `V5zCore.Protocol5` | `logRows5`, `usedRows`, `padRows` (`= 315,689`), `indexVars`; `Event5`, `transcript5`; `Coins5` (`pad`, `maskW`, `maskT`); `ReductionProof5` |
| `V5zCore.Axioms` | the axiom checks |

**Conventions.** *Fields*: the algebra (`Kc5`, WP-A's `ZkAlg`, Lemma 4) is over abstract
`[Field K] [Field E] [Algebra K E] [Fintype K] [Fintype E] [CharP E 2] [CubicOver K E]`; everything that runs WHIR is
over mumbai's `LeanVM.Parameters.K`, `E` (`ofK = algebraMap K E` by `rfl`; `CharP K 2`, `CharP E 2` are CompPoly's).
**`BF64.Ext3` has `Algebra BF64 BF64.Ext3` and `finrank 3`** (`V5zCore.finrank_KE`, by `|E| = 2^192 = |K|^3`).
*Points* are `Fin n → E` (`List.ofFn` where mumbai takes lists). *Table coordinates*: bit `b` of the word index is
coordinate `b`; `d = n − 6` in-lane bits, then the six lane bits, which WHIR folds first (`α 0` folds lane bit `0`,
coordinate `d`). *Leaves* are mumbai's `stackWord` (reverse lane order: word `j` is lane `63 − j`).

## The view (`ZK_PLAIN_WHIR.md` §1 in mumbai's terms)

`view c P t` is level 0 of `honestOpening n R t.toColumn claims` (`Whir/Complete/Opening.lean`) with
`claims = stackClaims c P` (`f(z_0) … f(z_{m−1})`, then `f(P)`, batched by `powers λ (m + 1)`; at `m = 1`,
`pcsStackClaims`' weight `eq(z, ·) + λ eq(P, ·)`): (V1) `answers`, `value`; (V2) `rounds i = (roundC0 W g,
roundC2 W g)`, `W`, `g` the weight and stack tables folded at `α 0 … α (i−1)` (`hRound W₀ f₀`, then the first five
rounds of `hFoldRounds 6`); (V3) `rows j = leaf t (Q j)`; (V4)'s input `f₁ = foldAll f₀ α`. `P₆` (the sixth fold
round), level 1's commitment and every later move are functions of `f₁`, the folded weight table and the coins
(`hLevels`): WP-G proves it.

## The layouts (decided here)

- **`haLayout n`** (`W` at `n = 26`): data word `j = x' + 2^(d−1) u` at in-lane index `x' + 2^(d−1)` of lane `2u`
  (`h = 1`, `a = 0`); the other `3 · 2^(n−2)` words are mask coordinates, by class `(h, a) = (0,0), (0,1), (1,1)`,
  then place. The point inserts `1` at coordinate `d − 1`, `0` at `d`.
- **`kerLayout`** (`T`, `n = 28`): bits `0–19` coefficient, `20` limb bit `f₀`, `21` limb bit `f₁`, `22` `a`, `23–27`
  the group `g`. Data `3 · 2^25` coordinates (`3 e + l`, `e = x'' + 2^20 g`), limbs `0, 2, 1` in the slots
  `(0,0), (1,0), (0,1)` at `a = 0` (weights `1, Y², Y`; slot `(1,1)`, weight `Y³`, no data). The point fixes
  `f₀ = Y²/(1 + Y²)`, `f₁ = Y/(1 + Y)`, `a = 0`. **`M`**: at each supported `(g, x'')` five coordinates, `t` on the
  `a = 0` slots as `t κ`, `κ = (1, 0, 1, 1)` (`1 + Y + Y³ = 0`), and the four `a = 1` slots; supported: every
  position of the groups `0–3`, positions `< 2^11` of the groups `4–31` (§9.4). WP-D proves Lemma 6 for this `M`;
  WP-L checks it against `mask.rs` (the coordinates' order may differ from the Rust's draw: bridge by uniformity).

## The statements, by work package

| WP | Import | Prove (names fixed here) | Notes |
|---|---|---|---|
| **A** `ZkAlg` | `V5zCore.Field` | its own: Frobenius `φ x = x ^ Fintype.card K` as `E →ₐ[K] E`, `Tr = id + φ + φ²` into `K`, Lemma 4 (a)–(c), the eq/MLE lane–in-lane split | abstract `K ⊂ E`; avoid the Galois API (R6) |
| **B** `PlainView` | `V5zCore.View` | `viewLin c P : Table n →ₗ[K] View n m nq` with `viewLin_apply : viewLin c P t = view c P t`; `vanish_of_lines`; rows as lane evaluations | linearity of `stackTable`, `stackWord` (`encKAt`), `foldAll`, `roundC0/C2` in the table |
| **C** `MaskHA` | `V5zCore.Hiding` | `(haLayout n).MasksInvisible`; `NConds c p → wLayout.Cancels c p`; `BlockFree` at `π ∉ Q` under the conditions for `Q ∪ {π}` | `NConds` is WP-C's (shared with WP-E); `m ≤ 2` (R10) |
| **D** `MaskKer` | `V5zCore.Hiding` | the same for `kerLayout` (`KConds`), masks in `M` as `kerMaskSel` defines it | (C1), (C2): `decide +kernel` or an evaluated `Prop` (R7) |
| **E** `MaskBad` | C's, D's conditions | `wLayout.BadBound m nq p εBadHA`, `tLayout.BadBound m nq p εBadKer` at points with (N2) | coins uniform and independent; `Q` after `z` is WP-O's |
| **E** `N2Claims` | E, L | (N2) at the deployed claim points for `s ∉ K` (`wN2`, `tN2`); `wLayout_badBound_claim`, `tLayout_badBound_claim`, `claims_badBound` (`9 / 2^128` each) | the digits `w_k = (X² + X)^{∘k}`: roots in `K`; `s ∈ K` is `2^-128` (`card_s_inK`) |
| **F** `Coupling` | `V5zCore.Hiding` | `L.Cancels c p → L.ViewIndist c p` (any `L`), `dist_eq`, `block_uniform` | needs B's linearity |
| **G** `WhirView` | `V5zCore.View` | `honestOpening` (then `openingFast`, `pcsOpeningScript`, `proveClaimWith`) factors through `view` and level 0's tree | in the `Script` language (R3: no assumption) |
| **H** `MerkleHide` | `V5zCore.Hiding`, G | the level-0 hybrid: real ≈ leaf digests fresh, within `Q · 2^(d+1) · 2^-1088` + collisions | `firstBlock`, `BlockFree`; rows pairwise distinct per layout |
| **I** `PlainZkTable` | all of the above | `Theorem1 N2W ε`, `Theorem5 N2T ε` with explicit `ε` ((N2) at the point) | fixed claim point: see "Composition" |
| **J1** | `V5zCore.Kc5` | `MergeY3 K E` (any `K ⊂ E`), `∀ W ℓ, W.LinearCopyResidues ℓ`; `sum_eq_A_add_Y3B` on its own `identity5` | |
| **J2** | `V5zCore.Kc5` | `∀ (W : Wiring Row) ℓ, W.ErrorsZero ℓ`; the `(2n + d)/|E|` count | cleared numerators, a derivative at a label (R2) |
| **J3** | `V5zCore.Kc5` | the protocol on `Kc5.Params` (identity, `consistent_sum5`, rounds, `roundError_deployed`) | `hSum` is over `K[X]`; the `E[X]` form by coordinates |
| **K1**, **K2** | `V5zCore.Kc5` | the deployed `Kc5.Params` (padding rows, `paddedSigma`, `halfLabel`), then its `P5z` | `Peeled` by structure: an order on terms |
| **L** `Statement5` | `V5zCore.Protocol5`, `Layout` | the Rust v5z transcribed in the order `transcript5`, with `Coins5`, `ReductionProof5`; executable layouts equal to `selectLin (haDataSel …)` etc. | the Rust follows `transcript5` (R9) |
| **M**–**R** | as the plan | as the plan | |

## Composition: what the end theorem must do (read before WP-H, WP-I, WP-P)

`OpeningZK` (Theorems 1 and 5) fixes the claim point before the commitment, as `ZK_PLAIN_WHIR.md`'s Theorem 1 does.
In v5z the points depend on the roots: `s` is squeezed after `W`'s and `T`'s commitments. Two consequences:

- **The simulator must program the permutation.** A simulator that sees the statement only and programs nothing (the
  plan's §(e) wording) would be a prover without a witness, its proofs accepted with the real distribution. Concretely
  it commits before `s` (the challenges come from its roots), yet `T`'s opened value must meet the identity at `s`,
  which no table built without a witness does for most `s`. So the end theorem keeps `ZeroKnowledgeWith`'s
  programmable oracle (`simOracle`), as today's does.
- **The hybrid carries the adaptivity.** WP-H's hybrid makes level 0's leaf digests fresh, so the root does not depend
  on the table; there the table may be fixed after the point (`ViewIndist` per point), and the simulator programs the
  opened leaves' hashes. WP-H and WP-I should state their hybrid with the point chosen after the commitment by an
  oracle computation; `OpeningZK` at a fixed point stays the plan's per-table statement.

## Building (h3, h4, h5)

Never build on the Mac. Lean builds run under `/root/pcs-quotient-fv/` on **h3** (64 cores, 188 GB), **h4** (64
cores, 188 GB) and **h5** (128 cores, 377 GB), each with leanerVM `6175f1a0` at `/root/pcs-quotient-fv/leanervm`
(the `lean_vm` package and every dependency under `lean_vm/.lake/packages`; Lean `v4.34.1` through elan). That
directory is shared: never edit it.

**Per agent**, a directory of its own, `/root/pcs-quotient-fv/<package>/` (e.g. `v5z-wpc`):

```sh
# from the agent's worktree on the Mac (no .lake; the committed link formal/leanervm -> /root/pcs-quotient-fv/leanervm
# comes along)
rsync -a --exclude .lake formal/ h5:/root/pcs-quotient-fv/<package>/formal/
ssh h5 'cd /root/pcs-quotient-fv/<package>/formal/EndToEnd && export PATH=$HOME/.elan/bin:$PATH LEAN_NUM_THREADS=8 &&
  systemd-run --scope -q -p MemoryMax=48G lake build V5zCore <YourLib>'
```

The first build in a fresh directory compiles the repository's modules it imports (`V5zCore` pulls the Statement's
`PcsQuotient`: about two minutes on h5); mumbai's modules and Mathlib come from the shared build. Afterwards rsync the
changed files and rebuild. **Concurrent builds**: h3 three, h4 three, h5 seven (48 GB, 8 threads each; h3 and h4 have
other users). `lake build --no-build <targets>` lists what would be compiled: if it names a module of `lean_vm`,
`Statement`, `common` or a package (not your directory's), stop and ask the coordinator, because two agents compiling
the same shared module at once race on its `.olean`.

**The shared builds** (2026-12-17). h3's `leanervm` had lost its `.lake` (the sources and `.git` remained); it was
rebuilt on h3 and h5 by `/root/pcs-quotient-fv/v5z-wp0/envbuild.sh J M C` (in `leanervm/lean_vm`: `lake exe cache
get`, then `python3 -I ../lake-build.py . <the WHIR targets>`, then `… LeanVM`, the checkout's `run-build.sh`; log
`v5z-wp0/envbuild.log`). The WHIR targets and everything `V5zCore` needs were built first (19:36 UTC); the full
`LeanVM` target was still building at this commit on h3 and h5. h4's copy was taken from h3 mid-build: finish it with
the same `lake-build.py … LeanVM` (or re-copy from h5 once its log says `EXIT 0`). **Copy between the hosts
directly, never through the Mac**: from h3, `rsync -a /root/pcs-quotient-fv/leanervm/ root@88.216.197.5:/root/pcs-quotient-fv/leanervm/`
(h4) or `root@88.216.197.242` (h5), or `ssh h3 'tar -C /root/pcs-quotient-fv -cf - leanervm' | ssh h5 'tar -C
/root/pcs-quotient-fv -xf -'` for the 208 MB source tree alone. Toolchains: h5 had no `v4.34.1`; elan installed it
on the first `lake` call.
