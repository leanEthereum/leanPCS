-- New here: the hybrids over the requests in the random-permutation model, the deployed prover against hybW1's.
module

public import Membership.Zk.Compose.Multi.Hyb
public import Membership.Zk.Compose.Real.Close

/-!
# Several proofs: the deployed prover to `hybW1`'s, in the random-permutation model

The transfer for several proofs (`MultiTransfer`) starts in the random-permutation model, where the requests are
answered one at a time by `hybW1`'s prover (`maskedRpm`, a refusal read as no proof, `maskedNone`) instead of the
deployed one (`honestProof`):

* `hybR j D n`: the requests in scope numbered below `j` answered by `maskedNone`, the others by the deployed prover.
  **`hybR_real`**: from `j` on, it is the real world's interpretation (`realAnswer`); **`hybR_masked`**: below `j`
  requests in all, every request is answered by `maskedNone` (`maskedAnswer`).
* `cutR j D n`: `D` up to its request in scope numbered `j` (the earlier ones answered by `maskedNone`): that
  request's pair and the continuation with the deployed prover, or `D`'s verdict if it stops first.
  **`hybR_cut_dep`**, **`hybR_cut_mask`**: hybrids `j` and `j + 1` are the cut, then the deployed or the masked
  proof, then the continuation.
-/

@[expose] public section

set_option linter.unusedSectionVars false
-- The layout is an instance of leanPCS's development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace Membership.Zk.Compose.Multi

open LeanVM LeanVM.Parameters LeanVM.Semantics Spec.Membership
open Security.Membership (MultiQuery MultiDistinguisher)

/-- **`hybW1`'s prover in the model**, a refusal read as no proof. -/
noncomputable def maskedNone (statement : Statement) (witness : Witness) : Rpm.Comp (Option Proof) :=
  (fun o ↦ o.getD none) <$> maskedRpm statement witness

open Classical in
/-- The answers of `hybW1`'s prover in the model: a request in scope by `maskedNone`, another by `none`. -/
noncomputable def maskedAnswer : (q : MultiQuery) → Rpm.Comp q.Answer
  | .model q => Rpm.Free.ask q
  | .prove statement witness => if InScope statement witness then maskedNone statement witness else pure none

open Classical in
/-- **Hybrid `j` in the model**: the requests in scope numbered below `j` (from `n`) by `maskedNone`, the others by
the deployed prover. -/
noncomputable def hybR (j : Nat) : MultiDistinguisher → Nat → Rpm.Comp Bool
  | .pure b, _ => pure b
  | .query (.model q) k, n => Rpm.Free.ask q >>= fun r ↦ hybR j (k r) n
  | .query (.prove statement witness) k, n =>
    if InScope statement witness then
      (if n < j then maskedNone statement witness else Security.Membership.honestProof statement witness) >>=
        fun p ↦ hybR j (k p) (n + 1)
    else hybR j (k none) n

/-- What the cut returns: `D`'s verdict, or a request in scope and the continuation on its answer. -/
abbrev CutR : Type := Bool ⊕ {x : Statement × Witness × (Option Proof → Rpm.Comp Bool) // InScope x.1 x.2.1}

open Classical in
/-- **`D` cut at its request in scope numbered `j`** (counted from `n`), the earlier ones answered by `maskedNone`,
the later ones by the deployed prover. -/
noncomputable def cutR (j : Nat) : MultiDistinguisher → Nat → Rpm.Comp CutR
  | .pure b, _ => pure (.inl b)
  | .query (.model q) k, n => Rpm.Free.ask q >>= fun r ↦ cutR j (k r) n
  | .query (.prove statement witness) k, n =>
    if h : InScope statement witness then
      if n < j then maskedNone statement witness >>= fun p ↦ cutR j (k p) (n + 1)
      else pure (.inr ⟨(statement, witness, fun p ↦ (k p).interp Security.Membership.realAnswer), h⟩)
    else cutR j (k none) n

/-- The rest of a cut with an answer computation for its request. -/
noncomputable def finish (answer : Statement → Witness → Rpm.Comp (Option Proof)) : CutR → Rpm.Comp Bool
  | .inl b => pure b
  | .inr ⟨(statement, witness, d), _⟩ => answer statement witness >>= d

/-- The real world's answer to a proof request is the honest proof in scope, else `none`. -/
theorem realAnswer_prove (statement : Statement) (witness : Witness) [Decidable (InScope statement witness)] :
    Security.Membership.realAnswer (.prove statement witness) =
      if InScope statement witness then Security.Membership.honestProof statement witness else pure none := by
  classical
  simp only [Security.Membership.realAnswer, InScope]
  congr 1

/-- **From `j` on, every request is the deployed prover's**: the real world's interpretation. -/
theorem hybR_real (j : Nat) : ∀ (D : MultiDistinguisher) (n : Nat), j ≤ n →
    hybR j D n = D.interp Security.Membership.realAnswer
  | .pure b, n, _ => rfl
  | .query (.model q) k, n, hn => by
    simp only [hybR, Rpm.Free.interp_query, Security.Membership.realAnswer]
    exact bind_congr fun r ↦ hybR_real j (k r) n hn
  | .query (.prove statement witness) k, n, hn => by
    classical
    have hj : ¬ n < j := by omega
    rw [Rpm.Free.interp_query, realAnswer_prove]
    by_cases h : InScope statement witness
    · simp only [hybR, h, hj, ↓reduceIte]
      exact bind_congr fun p ↦ hybR_real j (k p) (n + 1) (by omega)
    · simp only [hybR, h, ↓reduceIte, pure_bind]
      exact hybR_real j (k none) n hn

/-- **Below `j` requests in all, every request is `hybW1`'s prover's.** -/
theorem hybR_masked (j : Nat) : ∀ (D : MultiDistinguisher) (n r : Nat),
    D.QueryCostAtMost MultiQuery.proofCost r → n + r ≤ j → hybR j D n = D.interp maskedAnswer
  | .pure b, _, _, _, _ => rfl
  | .query (.model q) k, n, r, hD, hr => by
    simp only [hybR, Rpm.Free.interp_query, maskedAnswer]
    exact bind_congr fun u ↦ hybR_masked j (k u) n _ (hD.2 u) (by simp only [MultiQuery.proofCost]; omega)
  | .query (.prove statement witness) k, n, r, hD, hr => by
    classical
    have h1 : 1 ≤ r := hD.1
    have hj : n < j := by omega
    by_cases h : InScope statement witness
    · simp only [hybR, Rpm.Free.interp_query, maskedAnswer, h, hj, ↓reduceIte]
      exact bind_congr fun p ↦ hybR_masked j (k p) (n + 1) _ (hD.2 p) (by simp only [MultiQuery.proofCost]; omega)
    · simp only [hybR, Rpm.Free.interp_query, maskedAnswer, h, ↓reduceIte, pure_bind]
      exact hybR_masked j (k none) n _ (hD.2 none) (by simp only [MultiQuery.proofCost]; omega)

/-- **Hybrid `j` is the cut at `j`, then the deployed proof, then the continuation.** -/
theorem hybR_cut_dep (j : Nat) : ∀ (D : MultiDistinguisher) (n : Nat), n ≤ j →
    hybR j D n = cutR j D n >>= finish Security.Membership.honestProof
  | .pure b, n, _ => rfl
  | .query (.model q) k, n, hn => by
    simp only [hybR, cutR, bind_assoc]
    exact bind_congr fun r ↦ hybR_cut_dep j (k r) n hn
  | .query (.prove statement witness) k, n, hn => by
    classical
    by_cases h : InScope statement witness
    · by_cases hj : n < j
      · simp only [hybR, cutR, h, hj, ↓reduceIte, ↓reduceDIte, bind_assoc]
        exact bind_congr fun p ↦ hybR_cut_dep j (k p) (n + 1) (by omega)
      · simp only [hybR, cutR, h, hj, ↓reduceIte, ↓reduceDIte, pure_bind, finish]
        exact bind_congr fun p ↦ hybR_real j (k p) (n + 1) (by omega)
    · simp only [hybR, cutR, h, ↓reduceIte, ↓reduceDIte]
      exact hybR_cut_dep j (k none) n hn

/-- **Hybrid `j + 1` is the cut at `j`, then `hybW1`'s proof, then the continuation.** -/
theorem hybR_cut_mask (j : Nat) : ∀ (D : MultiDistinguisher) (n : Nat), n ≤ j →
    hybR (j + 1) D n = cutR j D n >>= finish maskedNone
  | .pure b, n, _ => rfl
  | .query (.model q) k, n, hn => by
    simp only [hybR, cutR, bind_assoc]
    exact bind_congr fun r ↦ hybR_cut_mask j (k r) n hn
  | .query (.prove statement witness) k, n, hn => by
    classical
    have hj1 : n < j + 1 := by omega
    by_cases h : InScope statement witness
    · by_cases hj : n < j
      · simp only [hybR, cutR, h, hj, hj1, ↓reduceIte, ↓reduceDIte, bind_assoc]
        exact bind_congr fun p ↦ hybR_cut_mask j (k p) (n + 1) (by omega)
      · simp only [hybR, cutR, h, hj, hj1, ↓reduceIte, ↓reduceDIte, pure_bind, finish]
        exact bind_congr fun p ↦ hybR_real (j + 1) (k p) (n + 1) (by omega)
    · simp only [hybR, cutR, h, ↓reduceIte, ↓reduceDIte]
      exact hybR_cut_mask j (k none) n hn

/-- info: 'Membership.Zk.Compose.Multi.hybR_cut_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hybR_cut_mask

end Membership.Zk.Compose.Multi

end
