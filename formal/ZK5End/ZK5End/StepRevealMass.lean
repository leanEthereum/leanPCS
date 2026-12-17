-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` §2(e), WP-P, `StepReveal`): `RevealMass5` from its three parts, by the
-- independence of v5z's coins (`Coins5`: the padding rows' words, `W`'s and `T`'s mask coordinates).
import ZK5End.StepReveal

/-!
# `RevealMass5` from its three parts

The prover's six revealed scalars read three independent groups of coins: `W`'s answer reads the padding rows' words
and `W`'s masks, `T`'s the padding rows' words and `T`'s masks, `X, C, Y, V` the padding rows' words alone. So
(**`revealMass5_of`**) `RevealMass5 δ (Good5 GW GT)` follows from

* **`MaskWUniform GW`**: at a point `z ∈ GW`, `W`'s answer is uniform over `W`'s masks, whatever the other coins
  (where the masks' answer map at `z` is onto `E`; Theorem 1's (V1));
* **`MaskTUniform GT`**: at `z ∈ GT` (and `denom5 α ≠ 0`), `T`'s answer is uniform over `T`'s masks, whatever the
  other coins (Theorem 5's (V1));
* **`ValuesClose δ`**: at `s ∉ K`, `X, C, Y, V` take every value with at least `1 − δ` times its uniform mass over
  the padding rows' words (`Zk5Reveal.revealedUniform5`, `δ = |K|^11/|K|^padRows`, on v5z's columns).

`Good5 GW GT` asks `z_W ∈ GW` and, past `α`, `z_T ∈ GT` and `s ∉ K`.
-/

namespace V5z

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open PcsQuotient PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open PcsQuotient.EndToEnd (coinsOf eDist)
open scoped ENNReal

noncomputable section

/-- `n` uniform words. -/
def wordsDist (n : ℕ) : ProbComp (Fin n → K) := simulateQ coinsOf (sampleWords n)

/-- The padding rows' words, uniform. -/
def padDist : ProbComp (Fin padRows → K × K × K) := do
  let x ← wordsDist padRows
  let y ← wordsDist padRows
  let c ← wordsDist padRows
  return fun k ↦ (x k, y k, c k)

theorem coinsDist5_eq : coinsDist5 = do
    let p ← padDist
    let mW ← wordsDist wLayout.maskDim
    let mT ← wordsDist tLayout.maskDim
    return (⟨p, mW, mT⟩ : Coins5) := by
  simp only [coinsDist5, sampleCoins5, padDist, wordsDist, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]

/-- **Good phase outputs**: `z_W ∈ GW`; past `α`, `z_T ∈ GT` and `s ∉ K`. -/
def Good5 (GW GT : List E → Prop) (_ : Statement) (o : PhaseOut5) : Prop :=
  GW o.pW.z ∧ ∀ r ∈ o.rest, GT r.1.z ∧ r.2.2.1 ∉ Set.range (algebraMap K E)

/-- **`W`'s answer is uniform over `W`'s masks** at the points of `GW`, whatever the other coins. -/
def MaskWUniform (GW : List E → Prop) : Prop :=
  ∀ stmt w, Relation stmt w → ∀ z, GW z → ∀ p mT (a : E),
    Pr{let mW ← wordsDist wLayout.maskDim}[revG5 stmt w ⟨p, mW, mT⟩ (.oodW z) = a] = Pr{let y ← eDist}[y = a]

/-- **`T`'s answer is uniform over `T`'s masks** at the points of `GT` (where the prover goes on, `denom5 α ≠ 0`),
whatever the other coins. -/
def MaskTUniform (GT : List E → Prop) : Prop :=
  ∀ stmt w, Relation stmt w → ∀ α z, denom5 circuit5 stmt α ≠ 0 → GT z → ∀ p mW (a : E),
    Pr{let mT ← wordsDist tLayout.maskDim}[revG5 stmt w ⟨p, mW, mT⟩ (.oodT α z) = a] = Pr{let y ← eDist}[y = a]

/-- **`X, C, Y, V` within `δ` of uniform** (relative mass) over the padding rows' words, at `s ∉ K`. -/
def ValuesClose (δ : ℝ≥0∞) : Prop :=
  ∀ stmt w, Relation stmt w → ∀ s : E, s ∉ Set.range (algebraMap K E) → ∀ mW mT (v : Fin 4 → E),
    (1 - δ) * ∏ j, Pr{let y ← eDist}[y = v j] ≤
      Pr{let p ← padDist}[revG5 stmt w ⟨p, mW, mT⟩ (.value 0 s) = v 0 ∧
        revG5 stmt w ⟨p, mW, mT⟩ (.value 1 s) = v 1 ∧ revG5 stmt w ⟨p, mW, mT⟩ (.value 2 s) = v 2 ∧
        revG5 stmt w ⟨p, mW, mT⟩ (.value 3 s) = v 3]

/-- An event `A ∧ B x` with `A` constant, over `X`. -/
theorem tsum_ite_and {α : Type} (X : ProbComp α) (A : Prop) (B : α → Prop) {_ : Decidable A}
    {_ : ∀ x, Decidable (A ∧ B x)} :
    ∑' x, Pr{let y ← X}[y = x] * (if A ∧ B x then 1 else 0) = (if A then 1 else 0) * Pr{let x ← X}[B x] := by
  classical
  by_cases hA : A
  · rw [if_pos hA, one_mul, prEvent_eq_tsum_ite]
    refine tsum_congr fun x ↦ ?_
    by_cases hB : B x
    · rw [if_pos ⟨hA, hB⟩, if_pos hB, mul_one]
    · rw [if_neg fun h ↦ hB h.2, if_neg hB, mul_zero]
  · rw [if_neg hA, zero_mul]
    refine ENNReal.tsum_eq_zero.2 fun x ↦ ?_
    rw [if_neg fun h ↦ hA h.1, mul_zero]

theorem prEvent_pure_ite {α : Type} (a : α) (P : α → Prop) [DecidablePred P] :
    Pr{let y ← (pure a : ProbComp α)}[P y] = if P a then 1 else 0 := by
  classical
  rw [prEvent_pure]

theorem revAns5_oodW_congr (c : HalfCircuit) (stmt : Statement) (cells₀ : Array K) {r r' : RunCoins}
    (hp : r.pad = r'.pad) (hw : r.maskW = r'.maskW) (z : List E) :
    revAns5 c stmt cells₀ r (.oodW z) = revAns5 c stmt cells₀ r' (.oodW z) := by
  simp only [revAns5, colsOf, padCells, witnessTable5, hp, hw]

theorem revAns5_value_congr (c : HalfCircuit) (stmt : Statement) (cells₀ : Array K) {r r' : RunCoins}
    (hp : r.pad = r'.pad) (j : Fin 4) (s : E) :
    revAns5 c stmt cells₀ r (.value j s) = revAns5 c stmt cells₀ r' (.value j s) := by
  simp only [revAns5, colsOf, padCells, hp]

/-- The `W` answer reads no `T` mask. -/
theorem revG5_oodW_mT (stmt : Statement) (w : Secret) (p) (mW) (mT : Fin tLayout.maskDim → K) (z : List E) :
    revG5 stmt w ⟨p, mW, mT⟩ (.oodW z) = revG5 stmt w ⟨p, mW, 0⟩ (.oodW z) := by
  unfold revG5
  apply revAns5_oodW_congr
  · simp only [RunCoins.ofCoins5]
  · simp only [RunCoins.ofCoins5]

/-- The values read no mask. -/
theorem revG5_value_m (stmt : Statement) (w : Secret) (p) (mW) (mT : Fin tLayout.maskDim → K) (j : Fin 4) (s : E) :
    revG5 stmt w ⟨p, mW, mT⟩ (.value j s) = revG5 stmt w ⟨p, 0, 0⟩ (.value j s) := by
  unfold revG5
  apply revAns5_value_congr
  simp only [RunCoins.ofCoins5]

attribute [local irreducible] revG5 revAns5

theorem tsum_prEvent_mul_ite {α : Type} (X : ProbComp α) (B : α → Prop) {_ : ∀ x, Decidable (B x)} :
    ∑' x, Pr{let y ← X}[y = x] * (if B x then 1 else 0) = Pr{let x ← X}[B x] := by
  classical
  rw [prEvent_eq_tsum_ite]
  refine tsum_congr fun x ↦ ?_
  by_cases hB : B x
  · rw [if_pos hB, if_pos hB, mul_one]
  · rw [if_neg hB, if_neg hB, mul_zero]

theorem revealMass5_of {δ : ℝ≥0∞} {GW GT : List E → Prop} (hW : MaskWUniform GW) (hT : MaskTUniform GT)
    (hV : ValuesClose δ) : RevealMass5 δ (Good5 GW GT) := by
  classical
  intro stmt w hrel o hg hden
  obtain ⟨indexTree, index, pW, oW, α, rest⟩ := o
  obtain ⟨hgW, hgR⟩ := hg
  rcases rest with _ | ⟨pT, oT, s, vals⟩
  · -- the prover stopped at `α`: `W`'s answer alone
    simp only [queriesOf5, answersOf5, List.map_cons, List.map_nil, List.cons.injEq, and_true, uMass5,
      List.prod_cons, List.prod_nil, mul_one]
    rw [coinsDist5_eq]
    simp only [prEvent_bind_eq_tsum, prEvent_pure_ite]
    have h2 : ∀ x x1, ∑' x2, Pr{let z ← wordsDist tLayout.maskDim}[z = x2] *
        (if revG5 stmt w ⟨x, x1, x2⟩ (.oodW pW.z) = oW then 1 else 0) =
        if revG5 stmt w ⟨x, x1, 0⟩ (.oodW pW.z) = oW then 1 else 0 := by
      intro x x1
      simp only [revG5_oodW_mT stmt w x x1 _ pW.z]
      rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
    simp only [h2, tsum_prEvent_mul_ite, hW stmt w hrel _ hgW, ENNReal.tsum_mul_right,
      tsum_prEvent_eq_one, one_mul]
    exact mul_le_of_le_one_left' tsub_le_self
  · obtain ⟨hgT, hs⟩ := hgR _ rfl
    have hd : denom5 circuit5 stmt α ≠ 0 := hden rfl
    simp only [queriesOf5, answersOf5, List.map_cons, List.map_nil, List.cons.injEq, and_true, uMass5,
      List.prod_cons, List.prod_nil, mul_one]
    rw [coinsDist5_eq]
    simp only [prEvent_bind_eq_tsum, prEvent_pure_ite]
    set V : (Fin padRows → K × K × K) → Prop := fun x ↦ revG5 stmt w ⟨x, 0, 0⟩ (.value 0 s) = vals 0 ∧
      revG5 stmt w ⟨x, 0, 0⟩ (.value 1 s) = vals 1 ∧ revG5 stmt w ⟨x, 0, 0⟩ (.value 2 s) = vals 2 ∧
      revG5 stmt w ⟨x, 0, 0⟩ (.value 3 s) = vals 3
    have hV' : ∀ x x1 x2, (revG5 stmt w ⟨x, x1, x2⟩ (.value 0 s) = vals 0 ∧
        revG5 stmt w ⟨x, x1, x2⟩ (.value 1 s) = vals 1 ∧ revG5 stmt w ⟨x, x1, x2⟩ (.value 2 s) = vals 2 ∧
        revG5 stmt w ⟨x, x1, x2⟩ (.value 3 s) = vals 3) ↔ V x := by
      intro x x1 x2
      simp only [V, revG5_value_m stmt w x x1 x2]
    have h2 : ∀ x x1, ∑' x2, Pr{let z ← wordsDist tLayout.maskDim}[z = x2] *
        (if revG5 stmt w ⟨x, x1, x2⟩ (.oodW pW.z) = oW ∧ revG5 stmt w ⟨x, x1, x2⟩ (.oodT α pT.z) = oT ∧
          revG5 stmt w ⟨x, x1, x2⟩ (.value 0 s) = vals 0 ∧ revG5 stmt w ⟨x, x1, x2⟩ (.value 1 s) = vals 1 ∧
          revG5 stmt w ⟨x, x1, x2⟩ (.value 2 s) = vals 2 ∧ revG5 stmt w ⟨x, x1, x2⟩ (.value 3 s) = vals 3
          then 1 else 0) =
        (if revG5 stmt w ⟨x, x1, 0⟩ (.oodW pW.z) = oW ∧ V x then 1 else 0) * Pr{let y ← eDist}[y = oT] := by
      intro x x1
      have hc : ∀ x2, (if revG5 stmt w ⟨x, x1, x2⟩ (.oodW pW.z) = oW ∧
          revG5 stmt w ⟨x, x1, x2⟩ (.oodT α pT.z) = oT ∧
          revG5 stmt w ⟨x, x1, x2⟩ (.value 0 s) = vals 0 ∧ revG5 stmt w ⟨x, x1, x2⟩ (.value 1 s) = vals 1 ∧
          revG5 stmt w ⟨x, x1, x2⟩ (.value 2 s) = vals 2 ∧ revG5 stmt w ⟨x, x1, x2⟩ (.value 3 s) = vals 3
          then (1 : ℝ≥0∞) else 0) =
          if (revG5 stmt w ⟨x, x1, 0⟩ (.oodW pW.z) = oW ∧ V x) ∧
            revG5 stmt w ⟨x, x1, x2⟩ (.oodT α pT.z) = oT then 1 else 0 := by
        intro x2
        refine if_congr ?_ rfl rfl
        rw [← hV' x x1 x2, revG5_oodW_mT stmt w x x1 x2]
        tauto
      simp only [hc]
      rw [tsum_ite_and, hT stmt w hrel α pT.z hd hgT x x1 oT]
    simp only [h2]
    have h1 : ∀ x, ∑' x1, Pr{let z ← wordsDist wLayout.maskDim}[z = x1] *
        ((if revG5 stmt w ⟨x, x1, 0⟩ (.oodW pW.z) = oW ∧ V x then 1 else 0) * Pr{let y ← eDist}[y = oT]) =
        (if V x then 1 else 0) * (Pr{let y ← eDist}[y = oW] * Pr{let y ← eDist}[y = oT]) := by
      intro x
      simp only [← mul_assoc, ENNReal.tsum_mul_right]
      have hc : ∀ x1, (if revG5 stmt w ⟨x, x1, 0⟩ (.oodW pW.z) = oW ∧ V x then (1 : ℝ≥0∞) else 0) =
          if V x ∧ revG5 stmt w ⟨x, x1, 0⟩ (.oodW pW.z) = oW then 1 else 0 :=
        fun x1 ↦ if_congr and_comm rfl rfl
      simp only [hc]
      rw [tsum_ite_and, hW stmt w hrel _ hgW x 0 oW]
    simp only [h1]
    have hsum : ∑' x, Pr{let z ← padDist}[z = x] * ((if V x then 1 else 0) *
        (Pr{let y ← eDist}[y = oW] * Pr{let y ← eDist}[y = oT])) =
        Pr{let x ← padDist}[V x] * (Pr{let y ← eDist}[y = oW] * Pr{let y ← eDist}[y = oT]) := by
      simp_rw [← mul_assoc]
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, tsum_prEvent_mul_ite]
    rw [hsum]
    have hv := hV stmt w hrel s hs 0 0 vals
    simp only [Fin.prod_univ_four] at hv
    have hv' : (1 - δ) * (Pr{let y ← eDist}[y = vals 0] * Pr{let y ← eDist}[y = vals 1] *
        Pr{let y ← eDist}[y = vals 2] * Pr{let y ← eDist}[y = vals 3]) ≤ Pr{let x ← padDist}[V x] := hv
    calc _ = ((1 - δ) * (Pr{let y ← eDist}[y = vals 0] * Pr{let y ← eDist}[y = vals 1] *
          Pr{let y ← eDist}[y = vals 2] * Pr{let y ← eDist}[y = vals 3])) *
          (Pr{let y ← eDist}[y = oW] * Pr{let y ← eDist}[y = oT]) := by ring
      _ ≤ _ := mul_le_mul' hv' le_rfl

/-! ### `StepReveal` and the end theorem from the parts -/

/-- **`StepReveal` from its parts**: the masks' answers uniform at good points, `X, C, Y, V` within `δ` of uniform at
`s ∉ K`, and the simulator's phase good but with probability `εph`. -/
theorem stepReveal_parts {δ εph : ℝ≥0∞} {GW GT : List E → Prop} (hW : MaskWUniform GW) (hT : MaskTUniform GT)
    (hV : ValuesClose δ) (hp : PhaseGood5 εph (Good5 GW GT)) : StepReveal fun _ ↦ δ + εph :=
  stepReveal_of (revealMass5_of hW hT hV) hp

/-- **v5z is zero knowledge over plain WHIR, `StepReveal` replaced by its parts** (no free Fiat–Shamir term): within
`[εMerkle QpW Q + εBad + εSinK] + [εMerkle QpT Q + εBad + εSinK] + [εRevealBad + εph]`, `εph` the probability that
the simulator's challenge phase leaves `Good5 GW GT` (`PhaseGood5`). -/
theorem zeroKnowledge_plain_parts {QpW QpT : ℕ} {εph : ℝ≥0∞} {GW GT : List E → Prop}
    (hWs : StepW fun Q ↦ εMerkle QpW Q + εBad + εSinK) (hTs : StepT fun Q ↦ εMerkle QpT Q + εBad + εSinK)
    (hW : MaskWUniform GW) (hT : MaskTUniform GT) (hV : ValuesClose εRevealBad)
    (hp : PhaseGood5 εph (Good5 GW GT)) :
    ZeroKnowledgeWith5 (realPcs queryPermutation nonceFuel) simS₀ simulator5 progOracle
      (fun Q ↦ (εMerkle QpW Q + εBad + εSinK) + (εMerkle QpT Q + εBad + εSinK) + (εRevealBad + εph)) :=
  zeroKnowledge_plain_of_steps hWs hTs (stepReveal_parts hW hT hV hp)

end

end V5z
