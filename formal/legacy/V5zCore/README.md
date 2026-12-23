<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# `V5zCore`: v5z's shared definitions

The definitions and `Prop`-valued statements the v5z libraries are written against (no `sorry`, no `axiom`): the
field tower, the level-0 view of a plain WHIR opening, the masked layouts of `W` and `T`, the hiding statements, the
wiring and pole condition of `Kc5`, the transcript order and the prover's coins. The end theorems are in
`formal/V5z/V5z/End.lean`. The WHIR here is mumbai's (leanVM `c445e3d5`'s), the PCS before leanPCS
([`docs/membership/V5Z160.md`](../../docs/membership/V5Z160.md) §9).

## What is defined

| Module | Exports |
|---|---|
| `V5zCore.Field` | `CubicOver K E` (`finrank K E = 3`); `finrank_KE` and `instance : CubicOver K E` for mumbai's `K = BF64`, `E = BF64.Ext3`; `ofK_eq_algebraMap` |
| `V5zCore.View` | `Table n := Fin (2^n) → K`, `Table.eval` (`Σ_i eq(p, bits i) t_i`), `toColumn`, `toArray`; `OpenCoins n m nq` (`z`, `lam`, `α`, `Q`; a `Fintype`); `View n m nq` (`answers`, `value`, `rounds`, `rows`, `f₁`; a `K`-module); `view c P t`; its parts `stackClaims`, `weight₀`, `stack₀`, `foldsUpTo`, `roundAt`, `fold₁`, `leaf`, `firstBlock` |
| `V5zCore.Layout` | `Layout` (`n`, `dv`, `point`, `dataDim`, `dataOf`, `maskDim`, `maskOf`), `Layout.table`, `MasksInvisible`, `dataValue`; `selectLin`; `haLayout n` (`haDataSel`, `haMaskSel`, `haPoint`); `kerLayout` (`kerDataSel`, `kerMaskSel`, `kerPoint`, `kerSupport`, `kerPlace`, `kerSupportCard`); `Y`; `wLayout = haLayout 26`, `tLayout = kerLayout` |
| `V5zCore.Hiding` | `Layout.Cancels`, `BlockFree`, `ViewIndist`, `BadBound`, `sampleMask`, `OpeningDistinguisher`, `openExp`, `OpeningZK N2 ε` (at claim points meeting the point condition `N2`, the paper's (N2)); `Theorem1 N2 ε`, `Theorem5 N2 ε` |
| `V5zCore.Kc5` | `Kc5.gate`, `Cell`, `Term = Row ⊕ Fin 11`, `Wiring` (`σ`, `pins`), `pinCell`, `Owns`, `PoleAt`, `Peeled`, `P5z`, `edgeDen`, `termDen`, `errorsPart` (`B`), `copyPart` (`A`); statements `Wiring.ErrorsZero`, `Wiring.LinearCopyResidues`, `MergeY3`; `Kc5.label`, `Kc5.Params` (`R'`, `γ`, `wiring`, `hLabel`, `hSum`), `T'`, `ℓ`, `Sat`, `Params.P5z` |
| `V5zCore.Protocol5` | `logRows5`, `usedRows`, `padRows` (`= 315,689`), `indexVars`; `Event5`, `transcript5`; `Coins5` (`pad`, `maskW`, `maskT`); `ReductionProof5` |

**Conventions.** *Fields*: the algebra (`Kc5`, `ZkAlg`, Lemma 4) is over abstract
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
(`hLevels`): `WhirView` proves it.

## The layouts (decided here)

- **`haLayout n`** (`W` at `n = 26`): data word `j = x' + 2^(d−1) u` at in-lane index `x' + 2^(d−1)` of lane `2u`
  (`h = 1`, `a = 0`); the other `3 · 2^(n−2)` words are mask coordinates, by class `(h, a) = (0,0), (0,1), (1,1)`,
  then place. The point inserts `1` at coordinate `d − 1`, `0` at `d`.
- **`kerLayout`** (`T`, `n = 28`): bits `0–19` coefficient, `20` limb bit `f₀`, `21` limb bit `f₁`, `22` `a`, `23–27`
  the group `g`. Data `3 · 2^25` coordinates (`3 e + l`, `e = x'' + 2^20 g`), limbs `0, 2, 1` in the slots
  `(0,0), (1,0), (0,1)` at `a = 0` (weights `1, Y², Y`; slot `(1,1)`, weight `Y³`, no data). The point fixes
  `f₀ = Y²/(1 + Y²)`, `f₁ = Y/(1 + Y)`, `a = 0`. **`M`**: at each supported `(g, x'')` five coordinates, `t` on the
  `a = 0` slots as `t κ`, `κ = (1, 0, 1, 1)` (`1 + Y + Y³ = 0`), and the four `a = 1` slots; supported: every
  position of the groups `0–3`, positions `< 2^11` of the groups `4–31` (§9.4). `MaskKer` proves Lemma 6 for this `M`;
  `Statement5`'s layouts are proved equal to these (`Statement5/PcsQuotient5/Bridge.lean`).
