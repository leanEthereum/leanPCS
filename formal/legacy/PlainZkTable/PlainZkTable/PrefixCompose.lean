-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I; `docs/ZK_PLAIN_WHIR.md` §3, §9.2). Assembles WP-H's hybrid
-- (`formal/MerkleHide`), the prefix view's history sets (`PrefixHist`), the hybrids' coupling (`CoupleTrace`) and
-- the bad-coin swap (`CoupleBad`).
import PlainZkTable.PrefixHist
import PlainZkTable.CoupleBad
import PlainZkTable.CoupleTrace

/-!
# Theorems 1 and 5 from a table game with a prefix view

`Game.Sound`'s fields `hist` and `coupled` are discharged here for the **frozen** game (`TGame.freeze`: the honest
data oracle until its first bad step, then answers independent of the mask), and the swap between the real and the
frozen oracles costs the probability of a bad step (`TGame.badProb`). The chain, for data `D`, `D'` with equal
claims:

  `openExp D = real_D ≤ realF_D + εbad ≈ hybF_D = hybF_D' ≈ realF_D' ≤ real_D' + εbad = openExp D'`

* `openExp D = real_D`: `represents` (the honest opening as the real game of the table game `Γ`, another agent's);
* `real_D ≤ realF_D + εbad`, both ways: `TGame.real_le_freeze_add`, `freeze_le_real_add` (identical until bad);
* `realF_D ≈ hybF_D`: WP-H's `real_close_hyb` with the frozen game's history sets (`histAt_freeze`) at
  `pBlock = 2^-1088`, and the game's permutation calls (`queries`);
* `hybF_D = hybF_D'`: the coupling (`freeze_hyb_eq`), from Lemma 2's shifts at every good state (`Shifts`: from
  `Cancels` at the claim point, or with an adaptive point, `shifts_adaptive`).

**`openingZK_of_prefix`**: `L.OpeningZK (fun Q ↦ 2 · merkleTerm + 2 εbad)`; **`theorem1_of_prefix`**,
**`theorem5_of_prefix`** at the deployed layouts with WP-C's and WP-D's pair conditions.
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable

open LeanVM.Parameters LeanVM.Protocol LeanVM.Semantics LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec Common MerkleHide MerkleHide.KeccakLeaf
open PcsQuotient
open PcsQuotient.EndToEnd (CloseF)
open scoped ENNReal

noncomputable section

variable {L : Layout} [Fintype Digest]

/-- **WP-H's step, from its parts**: the history sets, no leaf revealed at the start, the game's calls. -/
theorem real_close_hyb_parts {Γ : Game L} {samp : ProbComp (Fin L.maskDim → K)} {Qp : ℕ} {pU : ℝ≥0∞}
    (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher) (Q : ℕ)
    (hist : Γ.HistAt samp pU D p) (hrev : (Γ.data D p).revealed Γ.d₀ = ∅)
    (hQ : ∀ dg, QueryCostAtMost (Γ.G p A dg) (permCost (S := KeccakState) (DQ := Γ.DQ) (DA := Γ.DA)) (Q + Qp))
    {εleaf : ℝ≥0∞}
    (hleaf : ∑' ω, Pr{let w ← samp}[w = ω] * leafErr keccakChain (rowOf L D ω) [] ≤ εleaf) :
    CloseF (realExp (Γ.setup D p) (Γ.G p A) [] Γ.d₀ samp) (hybExp (Γ.setup D p) (Γ.G p A) [] Γ.d₀ samp)
        (merkleTerm L εleaf pU Qp Q) ∧
      CloseF (hybExp (Γ.setup D p) (Γ.G p A) [] Γ.d₀ samp) (realExp (Γ.setup D p) (Γ.G p A) [] Γ.d₀ samp)
        (merkleTerm L εleaf pU Qp Q) := by
  let _ := Γ.decDS
  let _ := Γ.decDA
  obtain ⟨HF, hH0⟩ := hist
  have h₁ := real_close_hyb (Γ.setup D p) [] Γ.d₀ samp HF hH0 hrev next_injective (2 ^ 1344)
    (by positivity) card_out_fibre (Γ.G p A) (Q + Qp) hQ
  have h₂ := real_close_hyb_symm (Γ.setup D p) [] Γ.d₀ samp HF hH0 hrev next_injective (2 ^ 1344)
    (by positivity) card_out_fibre (Γ.G p A) (Q + Qp) hQ
  have hle : (∑' ω, Pr{let w ← samp}[w = ω] * leafErr (Γ.setup D p).chain ((Γ.setup D p).row ω) []) +
      ((Q + Qp : ℕ) : ℝ≥0∞) * hybBeta KeccakState (nLeaves L) 3 pU (2 ^ 1344) ≤ merkleTerm L εleaf pU Qp Q := by
    unfold merkleTerm
    gcongr
    exact hleaf
  exact ⟨h₁.mono hle, h₂.mono hle⟩

variable [SampleableType (Fin L.maskDim → K)]

/-- **One opening hides the data beyond the claim, from a table game with prefix views**: the honest opening as
the real game of `Γ` (`represents`), the game's own `Qp` permutation calls (`queries`), a prefix view at every
claim point, Lemma 2's shifts for data with equal claims (`shifts`), the bad steps' probability `εbad`, the leaves'
collisions `εleaf`. Within `2 (εleaf + (Q + Qp) β) + 2 εbad`. -/
theorem openingZK_of_prefix (Γ : TGame L) (P : ∀ p, Γ.PrefixView p) (N2 : (Fin L.dv → E) → Prop) {Qp : ℕ}
    {εleaf εbad : ℝ≥0∞}
    (represents : ∀ D p A, Pr{let b ← L.openExp D p A}[b = true] =
      Pr{let b ← realExp (Γ.toGame.setup D p) (Γ.toGame.G p A) [] Γ.toGame.d₀ ($ᵗ (Fin L.maskDim → K))}[b = true])
    (queries : ∀ p (A : Layout.OpeningDistinguisher) (Q : ℕ),
      (∀ com o, QueryCostAtMost (A com o) permutationCallCost Q) →
        ∀ dg, QueryCostAtMost (Γ.G p A dg) (permCost (S := KeccakState) (DQ := Γ.DQ) (DA := Γ.DA)) (Q + Qp))
    (shifts : ∀ D D' p, N2 p → L.dataValue D p = L.dataValue D' p → (P p).Shifts D D')
    (hbad : ∀ D p A, N2 p → Γ.badProb (fun q ↦ (P q).bad) D p A ≤ εbad)
    (hleaf : ∀ D, ∑' ω, Pr{let w ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[w = ω] *
      leafErr keccakChain (rowOf L D ω) [] ≤ εleaf) :
    L.OpeningZK N2 fun Q ↦ 2 * merkleTerm L εleaf pBlock Qp Q + 2 * εbad := by
  intro D D' p hN hp A Q hA
  set Γb := Γ.freeze fun q ↦ (P q).bad
  set samp : ProbComp (Fin L.maskDim → K) := $ᵗ (Fin L.maskDim → K)
  have hyb : ∀ D₁ : Fin L.dataDim → K,
      CloseF (realExp (Γb.toGame.setup D₁ p) (Γb.toGame.G p A) [] Γb.toGame.d₀ samp)
          (hybExp (Γb.toGame.setup D₁ p) (Γb.toGame.G p A) [] Γb.toGame.d₀ samp) (merkleTerm L εleaf pBlock Qp Q) ∧
        CloseF (hybExp (Γb.toGame.setup D₁ p) (Γb.toGame.G p A) [] Γb.toGame.d₀ samp)
          (realExp (Γb.toGame.setup D₁ p) (Γb.toGame.G p A) [] Γb.toGame.d₀ samp) (merkleTerm L εleaf pBlock Qp Q) :=
    fun D₁ ↦ real_close_hyb_parts (Γ := Γb.toGame) D₁ p A Q ((P p).histAt_freeze D₁)
      ((P p).revealed₀_freeze D₁) (queries p A Q hA) (hleaf D₁)
  have side : ∀ D₁ D₂ : Fin L.dataDim → K, L.dataValue D₁ p = L.dataValue D₂ p →
      Pr{let b ← L.openExp D₁ p A}[b = true] ≤
        Pr{let b ← L.openExp D₂ p A}[b = true] + (2 * merkleTerm L εleaf pBlock Qp Q + 2 * εbad) := by
    intro D₁ D₂ h₁₂
    set m := merkleTerm L εleaf pBlock Qp Q
    have c₂ := TGame.freeze_hyb_eq (P p) D₁ D₂ (shifts D₁ D₂ p hN h₁₂) A
    have c := ((hyb D₁).1.trans c₂).trans (hyb D₂).2
    have e₁ := c.prEvent_le (· = true)
    have s₁ := Γ.real_le_freeze_add (fun q ↦ (P q).bad) D₁ p A
    have s₂ := Γ.freeze_le_real_add (fun q ↦ (P q).bad) D₂ p A
    have hb₁ := hbad D₁ p A hN
    have hb₂ := hbad D₂ p A hN
    rw [represents D₁ p A, represents D₂ p A]
    set R₁ := Pr{let b ← realExp (Γ.toGame.setup D₁ p) (Γ.toGame.G p A) [] Γ.toGame.d₀ samp}[b = true]
    set R₂ := Pr{let b ← realExp (Γ.toGame.setup D₂ p) (Γ.toGame.G p A) [] Γ.toGame.d₀ samp}[b = true]
    set F₁ := Pr{let b ← realExp (Γb.toGame.setup D₁ p) (Γb.toGame.G p A) [] Γb.toGame.d₀ samp}[b = true]
    set F₂ := Pr{let b ← realExp (Γb.toGame.setup D₂ p) (Γb.toGame.G p A) [] Γb.toGame.d₀ samp}[b = true]
    have e₁' : F₁ ≤ F₂ + (m + 0 + m) := e₁
    calc R₁ ≤ F₁ + Γ.badProb (fun q ↦ (P q).bad) D₁ p A := s₁
      _ ≤ (R₂ + Γ.badProb (fun q ↦ (P q).bad) D₂ p A) + (m + 0 + m) +
          Γ.badProb (fun q ↦ (P q).bad) D₁ p A := by
        gcongr
        exact e₁'.trans (add_le_add_left s₂ _)
      _ ≤ (R₂ + εbad) + (m + 0 + m) + εbad := by gcongr
      _ = R₂ + (2 * m + 2 * εbad) := by ring
  exact ⟨side D D' hp, side D' D hp.symm⟩

/-- **Theorem 1 from a table game with prefix views** (`W`'s layout): within
`2 (leafBound 2^21 + (Q + Qp) β) + 2 εbad`, given WP-C's pair conditions. -/
theorem theorem1_of_prefix [SampleableType (Fin wLayout.maskDim → K)] (Γ : TGame wLayout)
    (P : ∀ p, Γ.PrefixView p) {Qp : ℕ} {εbad : ℝ≥0∞}
    (represents : ∀ D p A, Pr{let b ← wLayout.openExp D p A}[b = true] =
      Pr{let b ← (realExp (Γ.toGame.setup D p) (Γ.toGame.G p A) [] Γ.toGame.d₀
        ($ᵗ (Fin wLayout.maskDim → K)))}[b = true])
    (queries : ∀ p (A : Layout.OpeningDistinguisher) (Q : ℕ),
      (∀ com o, QueryCostAtMost (A com o) permutationCallCost Q) →
        ∀ dg, QueryCostAtMost (Γ.G p A dg) (permCost (S := KeccakState) (DQ := Γ.DQ) (DA := Γ.DA)) (Q + Qp))
    (shifts : ∀ D D' p, N2W p → wLayout.dataValue D p = wLayout.dataValue D' p → (P p).Shifts D D')
    (hbad : ∀ D p A, N2W p → Γ.badProb (fun q ↦ (P q).bad) D p A ≤ εbad) (hpair : PairCoinsW) :
    Theorem1 N2W fun Q ↦ 2 * merkleTerm wLayout (leafBound (2 ^ 21)) pBlock Qp Q + 2 * εbad :=
  openingZK_of_prefix Γ P _ represents queries shifts hbad fun D ↦
    expect_leafErr_le_bound wLayout D (pairShift_W hpair)

/-- **Theorem 5 from a table game with prefix views** (`T`'s layout): within
`2 (leafBound 2^23 + (Q + Qp) β) + 2 εbad`, given WP-D's pair conditions. -/
theorem theorem5_of_prefix [SampleableType (Fin tLayout.maskDim → K)] (Γ : TGame tLayout)
    (P : ∀ p, Γ.PrefixView p) {Qp : ℕ} {εbad : ℝ≥0∞}
    (represents : ∀ D p A, Pr{let b ← tLayout.openExp D p A}[b = true] =
      Pr{let b ← (realExp (Γ.toGame.setup D p) (Γ.toGame.G p A) [] Γ.toGame.d₀
        ($ᵗ (Fin tLayout.maskDim → K)))}[b = true])
    (queries : ∀ p (A : Layout.OpeningDistinguisher) (Q : ℕ),
      (∀ com o, QueryCostAtMost (A com o) permutationCallCost Q) →
        ∀ dg, QueryCostAtMost (Γ.G p A dg) (permCost (S := KeccakState) (DQ := Γ.DQ) (DA := Γ.DA)) (Q + Qp))
    (shifts : ∀ D D' p, N2T p → tLayout.dataValue D p = tLayout.dataValue D' p → (P p).Shifts D D')
    (hbad : ∀ D p A, N2T p → Γ.badProb (fun q ↦ (P q).bad) D p A ≤ εbad) (hpair : PairCoinsT) :
    Theorem5 N2T fun Q ↦ 2 * merkleTerm tLayout (leafBound (2 ^ 23)) pBlock Qp Q + 2 * εbad :=
  openingZK_of_prefix Γ P _ represents queries shifts hbad fun D ↦
    expect_leafErr_le_bound tLayout D (pairShift_T hpair)

end

end V5zCore.PlainZkTable

/-- info: 'V5zCore.PlainZkTable.TGame.PrefixView.histAt_freeze' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.TGame.PrefixView.histAt_freeze

/-- info: 'V5zCore.PlainZkTable.openingZK_of_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.openingZK_of_prefix

/-- info: 'V5zCore.PlainZkTable.theorem1_of_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.theorem1_of_prefix

/-- info: 'V5zCore.PlainZkTable.theorem5_of_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.theorem5_of_prefix
