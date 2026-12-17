-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP0; `docs/ZK_PLAIN_WHIR.md` §3, §9.2–9.4). The opening experiment runs the
-- Statement's real PCS (`formal/Statement/PcsQuotient`: `commitmentWith`, `proveClaimWith`, `coinWord`) in
-- leanerVM `mumbai`'s random-permutation model (6175f1a0, MIT OR Apache-2.0).
import V5zCore.Layout
import PcsQuotient.Security

/-!
# Theorems 1 and 5 as statements

Three levels, each a `Prop`-valued definition on a layout `L`; the work packages prove them.

1. **The construction** (Lemmas 3 and 6, WP-C, WP-D): at good coins, every data difference the claim reads as zero
   is cancelled in the view by a mask (`L.Cancels c p`), and for (V5) every shift of an unopened leaf's first block
   is made by a mask the view does not see (`L.BlockFree c p π`).
2. **The view's distribution** (Lemma 2, WP-F): at coins where `L.Cancels c p` holds, data with equal claims give
   equally distributed views over a uniform mask (`L.ViewIndist c p`; the counting form of "identically
   distributed", the mask coordinates uniform on `K^maskDim`). The bad coins' share: `L.BadBound m nq p ε`
   (WP-E), with the coins uniform and independent (the real opening's coins are Fiat–Shamir outputs: WP-E, WP-O).
3. **The opening** (Theorems 1 and 5, WP-I): `L.OpeningZK ε`, one real WHIR opening (commitment, then
   `proveClaimWith` with `nonceFuel` nonces, all over the random permutation `π`) of the data `D` or `D'` with
   uniform mask coordinates, a fixed data point `p` with `D(p) = D'(p)`, then any distinguisher of at most `Q` calls
   of `π`, `π⁻¹` given the commitment and the opening: its verdicts differ in probability by at most `ε Q`.
   `Theorem1 N2 ε := wLayout.OpeningZK N2 ε`, `Theorem5 N2 ε := tLayout.OpeningZK N2 ε`, at the claim points
   meeting the layout's point condition `N2` ((N2), without which the construction fails for every coin).

**The claim point is fixed** in (3), as in `ZK_PLAIN_WHIR.md`'s Theorem 1. In v5z the points depend on the roots
(`s` is squeezed after both commitments): the end theorem (WP-P) must handle that, by the hybrid of WP-H (level 0's
leaf digests fresh, the root independent of the table, so the table may be fixed after the point) and a simulator
that programs the opened leaves' hashes; a simulator that programs nothing cannot exist for an argument of knowledge
(it would be a prover without a witness). See `formal/V5zCore/README.md`, "Composition".
-/

namespace V5zCore

open LeanVM.Parameters LeanVM.Protocol LeanVM.Semantics
open PcsQuotient OracleComp OracleSpec Common
open scoped ENNReal

noncomputable section

namespace Layout

variable (L : Layout)

/-! ## (1) The construction -/

/-- **Lemma 3 / Lemma 6's conclusion** at the coins `c` and the data point `p`: every data difference `δ` with
`δ(p) = 0` is cancelled in the view by some mask, `view (δ + ρ) = 0`. -/
def Cancels {m nq : ℕ} (c : OpenCoins L.n m nq) (p : Fin L.dv → E) : Prop :=
  ∀ δ : Fin L.dataDim → K, L.dataValue δ p = 0 →
    ∃ r : Fin L.maskDim → K, view c (L.point p) (L.dataOf δ + L.maskOf r) = 0

/-- **(V5)'s construction** at leaf `π` (`construction_block`): every shift `τ` of the leaf's first block is made by
a mask the view does not see. Needed for `π` outside the opened leaves. -/
def BlockFree {m nq : ℕ} (c : OpenCoins L.n m nq) (p : Fin L.dv → E) (π : ℕ) : Prop :=
  ∀ τ : Fin 17 → K, ∃ r : Fin L.maskDim → K,
    view c (L.point p) (L.maskOf r) = 0 ∧ firstBlock (L.maskOf r) π = τ

/-! ## (2) The view's distribution -/

open Classical in
/-- **The views of data with equal claims are equally distributed** at the coins `c` (`R` uniform on
`K^maskDim`): for every view `v`, as many masks give `v` with `D` as with `D'`. -/
def ViewIndist {m nq : ℕ} (c : OpenCoins L.n m nq) (p : Fin L.dv → E) : Prop :=
  ∀ D D' : Fin L.dataDim → K, L.dataValue D p = L.dataValue D' p → ∀ v : View L.n m nq,
    (Finset.univ.filter fun r : Fin L.maskDim → K ↦ view c (L.point p) (L.table D r) = v).card =
      (Finset.univ.filter fun r : Fin L.maskDim → K ↦ view c (L.point p) (L.table D' r) = v).card

open Classical in
/-- **The bad coins' share** at the data point `p`: the coins (out-of-domain points, `λ`, `α`, the query positions)
where the construction fails, or (V5)'s fails at some leaf off the opened ones, are at most an `ε` share. -/
def BadBound (m nq : ℕ) (p : Fin L.dv → E) (ε : ℝ≥0∞) : Prop :=
  ((Finset.univ.filter fun c : OpenCoins L.n m nq ↦
      ¬ (L.Cancels c p ∧ ∀ π : Fin (2 ^ (L.n - 5)), (∀ j, c.Q j ≠ π) → L.BlockFree c p π)).card : ℝ≥0∞) ≤
    ε * Fintype.card (OpenCoins L.n m nq)

/-! ## (3) The opening -/

/-- `maskDim` uniform words of `K`, from the model's coins (`coinWord`, as `sampleCoins`). -/
def sampleMask : OracleComp RandomPermutationOracles (Fin L.maskDim → K) := do
  let w ← (List.range L.maskDim).mapM fun _ ↦ coinWord
  return fun j ↦ K.ofLane (w.getD j.val 0)

/-- A distinguisher of one opening: given the commitment and the opening (`none` if the prover failed), a verdict,
with oracle access to `π` and `π⁻¹`. -/
abbrev OpeningDistinguisher : Type := Commitment → Option Compile.Proof → OracleComp RandomPermutationOracles Bool

/-- **The experiment of one opening**: uniform mask coordinates, the real commitment (`commitmentWith`) of
`dataOf D + maskOf r` over `π`, the real opening (`proveClaimWith`, `nonceFuel` nonces a proof of work) of its claim
at `point p` with the table's value there, then the distinguisher, against the lazily sampled permutation. -/
def openExp (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : OpeningDistinguisher) : ProbComp Bool :=
  runWithRandomPermutation do
    let r ← L.sampleMask
    let table := (L.table D r).toArray
    let (tree, com) ← commitmentWith queryPermutation L.n table
    let point := List.ofFn (L.point p)
    let o ← proveClaimWith queryPermutation nonceFuel tree table com ⟨point, tableEval table point⟩
    A com o

/-- **One opening hides the data beyond the claim** (Theorems 1 and 5), within `ε Q` for a distinguisher of at most
`Q` calls of `π` and `π⁻¹`: for data `D`, `D'` with the same claim at a fixed point `p` meeting the point condition
`N2` (the paper's (N2), `ZK_PLAIN_WHIR.md` §3: the theorem holds only there; the work packages that instantiate it
name the layout's condition, e.g. WP-C's `Surjective (H ↦ mleK H (pLo p))` for `W`, `MaskBad.N2At` for `T`). -/
def OpeningZK (N2 : (Fin L.dv → E) → Prop) (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ (D D' : Fin L.dataDim → K) (p : Fin L.dv → E), N2 p → L.dataValue D p = L.dataValue D' p →
  ∀ (A : OpeningDistinguisher) (Q : ℕ), (∀ com o, QueryCostAtMost (A com o) permutationCallCost Q) →
    Pr{let b ← L.openExp D p A}[b = true] ≤ Pr{let b ← L.openExp D' p A}[b = true] + ε Q ∧
      Pr{let b ← L.openExp D' p A}[b = true] ≤ Pr{let b ← L.openExp D p A}[b = true] + ε Q

end Layout

/-- **Theorem 1** (`ZK_PLAIN_WHIR.md` §3) for `W`'s layout, within `ε`, at the claim points meeting `N2`
(`PlainZkTable.N2W`: WP-C's (N2)). -/
def Theorem1 (N2 : (Fin wLayout.dv → E) → Prop) (ε : ℕ → ℝ≥0∞) : Prop := wLayout.OpeningZK N2 ε

/-- **Theorem 5** (`ZK_PLAIN_WHIR.md` §9.2) for `T`'s layout, within `ε`, at the claim points meeting `N2`
(`PlainZkTable.N2T` = `MaskBad.N2At`). -/
def Theorem5 (N2 : (Fin tLayout.dv → E) → Prop) (ε : ℕ → ℝ≥0∞) : Prop := tLayout.OpeningZK N2 ε

end

end V5zCore
