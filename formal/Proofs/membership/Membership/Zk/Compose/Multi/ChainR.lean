-- New here: the deployed prover's hybrid over the requests, chained, in the random-permutation model.
module

public import Membership.Zk.Compose.Multi.StepR

/-!
# Several proofs: every deployed proof to `hybW1`'s, in the random-permutation model

* `realInterp_cost`, `cutR_cost`: with each proof of at most `C` calls of `π`, `π⁻¹` (`ProofCostR`), the real world's
  interpretation of a distinguisher of `Q` calls and `r` requests makes at most `Q + r · C` calls, and so does each
  cut with its continuation.
* **`chainR`**: the real world and `D` with every request answered by `hybW1`'s prover (`maskedAnswer`) are within
  `k · gapError (Q + k · C)` and the refusals' probabilities at the `k` cuts (`abortR`), given `DeployedClose`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
-- The layout is an instance of leanPCS's development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace Membership.Zk.Compose.Multi

open LeanVM LeanVM.Parameters LeanVM.Semantics Spec.Membership
open Security.Membership (MultiQuery MultiDistinguisher)

/-! ## Calls -/

/-- A budget before a continuation can grow, if what the continuation needs can. -/
theorem qcw_mono {Q' : Type} {A : Q' → Type} {α : Type} (cost : Q' → ℕ) {next : α → ℕ → Prop}
    (hn : ∀ a r r', next a r → r ≤ r' → next a r') :
    ∀ {c : Rpm.Free Q' A α} {a b : ℕ}, c.QueryCostWithin cost a next → a ≤ b → c.QueryCostWithin cost b next
  | .pure x, a, b, h, hab => hn x a b h hab
  | .query _ k, _, _, h, hab => ⟨by have := h.1; omega, fun r ↦ qcw_mono cost hn (c := k r) (h.2 r) (by omega)⟩

/-- A computation, then one within a budget before a continuation: within the sum. -/
theorem qcw_bind {Q' : Type} {A : Q' → Type} {α β : Type} (cost : Q' → ℕ) {next : β → ℕ → Prop}
    (hn : ∀ a r r', next a r → r ≤ r' → next a r') :
    ∀ {c : Rpm.Free Q' A α} {f : α → Rpm.Free Q' A β} {a b : ℕ}, c.QueryCostAtMost cost a →
      (∀ x, (f x).QueryCostWithin cost b next) → (c >>= f).QueryCostWithin cost (a + b) next
  | .pure x, _, _, _, _, hf => qcw_mono cost hn (hf x) (Nat.le_add_left _ _)
  | .query q k, f, a, b, hc, hf => ⟨by have := hc.1; omega, fun r ↦ by
      have h := qcw_bind cost hn (c := k r) (hc.2 r) hf
      rwa [show a + b - cost q = a - cost q + b by have := hc.1; omega]⟩

/-- **A proof's calls in the model**: the deployed prover's and `hybW1`'s (a refusal read as no proof) make at most
`C` calls of `π`, `π⁻¹` for a request in scope. -/
structure ProofCostR (C : Nat) : Prop where
  deployed : ∀ statement witness, InScope statement witness →
    (Security.Membership.honestProof statement witness).QueryCostAtMost Rpm.permutationCallCost C
  masked : ∀ statement witness, InScope statement witness →
    (maskedNone statement witness).QueryCostAtMost Rpm.permutationCallCost C

variable {C : Nat}

/-- `C + (r - 1) · C = r · C` for `r ≥ 1`. -/
theorem split_mul {r C : Nat} (h1 : 1 ≤ r) : C + (r - 1) * C = r * C := by
  have : (r - 1) * C + C = r * C := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
  omega

/-- **The real world's interpretation** of a distinguisher of `Q` calls and `r` requests makes at most `Q + r · C`
calls. -/
theorem realInterp_cost (hC : ProofCostR C) : ∀ (D : MultiDistinguisher) (Q r : Nat),
    D.QueryCostAtMost MultiQuery.callCost Q → D.QueryCostAtMost MultiQuery.proofCost r →
    (D.interp Security.Membership.realAnswer).QueryCostAtMost Rpm.permutationCallCost (Q + r * C)
  | .pure _, _, _, _, _ => trivial
  | .query (.model q) k, Q, r, hc, hp => by
    have hq : Rpm.permutationCallCost q ≤ Q := hc.1
    refine ⟨by omega, fun u ↦ ?_⟩
    refine PcsUse.queryCostAtMost_mono _ (realInterp_cost hC (k u) _ _ (hc.2 u) (hp.2 u)) ?_
    simp only [MultiQuery.callCost, MultiQuery.proofCost, Nat.sub_zero]
    omega
  | .query (.prove statement witness) k, Q, r, hc, hp => by
    classical
    have h1 : 1 ≤ r := hp.1
    rw [Rpm.Free.interp_query, realAnswer_prove]
    have hk : ∀ p, ((k p).interp Security.Membership.realAnswer).QueryCostAtMost Rpm.permutationCallCost
        (Q + (r - 1) * C) := fun p ↦ by
      simpa [MultiQuery.callCost, MultiQuery.proofCost] using realInterp_cost hC (k p) _ _ (hc.2 p) (hp.2 p)
    by_cases h : InScope statement witness
    · rw [ite_eq_left h]
      exact PcsUse.queryCostAtMost_mono _ (PcsUse.queryCostAtMost_bind _ (hC.deployed _ _ h) hk)
        (le_of_eq (by rw [← split_mul h1]; omega))
    · rw [ite_eq_right h]
      exact PcsUse.queryCostAtMost_mono _ (hk none)
        (by have := Nat.mul_le_mul_right C (Nat.sub_le r 1); omega)

/-- What a cut's continuation needs: at most the budget left, for every proof. -/
def CutNext (c : CutR) (rest : Nat) : Prop :=
  ∀ proof, (decR c proof).QueryCostAtMost Rpm.permutationCallCost rest

theorem cutNext_mono (c : CutR) (r r' : Nat) (h : CutNext c r) (hr : r ≤ r') : CutNext c r' :=
  fun proof ↦ PcsUse.queryCostAtMost_mono _ (h proof) hr

/-- **A cut and its continuation** make at most `Q + r · C` calls. -/
theorem cutR_cost (hC : ProofCostR C) (j : Nat) : ∀ (D : MultiDistinguisher) (n Q r : Nat),
    D.QueryCostAtMost MultiQuery.callCost Q → D.QueryCostAtMost MultiQuery.proofCost r →
    (cutR j D n).QueryCostWithin Rpm.permutationCallCost (Q + r * C) CutNext
  | .pure _, _, _, _, _, _ => fun _ ↦ trivial
  | .query (.model q) k, n, Q, r, hc, hp => by
    have hq : Rpm.permutationCallCost q ≤ Q := hc.1
    refine ⟨by omega, fun u ↦ ?_⟩
    refine qcw_mono _ cutNext_mono (cutR_cost hC j (k u) n _ _ (hc.2 u) (hp.2 u)) ?_
    simp only [MultiQuery.callCost, MultiQuery.proofCost, Nat.sub_zero]
    omega
  | .query (.prove statement witness) k, n, Q, r, hc, hp => by
    classical
    have h1 : 1 ≤ r := hp.1
    have hle : (r - 1) * C ≤ r * C := Nat.mul_le_mul_right C (Nat.sub_le r 1)
    by_cases h : InScope statement witness
    · by_cases hj : n < j
      · simp only [cutR, h, hj, ↓reduceIte, ↓reduceDIte]
        have hk : ∀ p, (cutR j (k p) (n + 1)).QueryCostWithin Rpm.permutationCallCost (Q + (r - 1) * C)
            CutNext := fun p ↦ by
          simpa [MultiQuery.callCost, MultiQuery.proofCost] using
            cutR_cost hC j (k p) (n + 1) _ _ (hc.2 p) (hp.2 p)
        exact qcw_mono _ cutNext_mono (qcw_bind _ cutNext_mono (hC.masked _ _ h) hk)
          (le_of_eq (by rw [← split_mul h1]; omega))
      · simp only [cutR, h, hj, ↓reduceIte, ↓reduceDIte]
        intro proof
        refine PcsUse.queryCostAtMost_mono _ (realInterp_cost hC (k proof) _ _ (hc.2 proof) (hp.2 proof)) ?_
        simp only [MultiQuery.callCost, MultiQuery.proofCost, Nat.sub_zero]
        omega
    · simp only [cutR, h, ↓reduceDIte]
      refine qcw_mono _ cutNext_mono (cutR_cost hC j (k none) n _ _ (hc.2 none) (hp.2 none)) ?_
      simp only [MultiQuery.callCost, MultiQuery.proofCost]
      omega

/-- A cut's request is in scope: its statement well-formed. -/
theorem selR_wellFormed : ∀ (c : CutR) (st : Statement) (w : Witness), selR c = some (st, w) →
    st.wellFormed = true
  | .inl _, _, _, h => by simp [selR] at h
  | .inr ⟨(st', w', _), hs⟩, st, w, h => by
    simp only [selR, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Completeness.wellFormed_of_valid (choice := ⟨st', w'⟩) ⟨hs.1, hs.2⟩

/-! ## The chain -/

/-- `k` steps of `e j` each, in `Rat`. -/
theorem telescopeR (P e : Nat → Rat) : ∀ k : Nat, (∀ j < k, P j ≤ P (j + 1) + e j) →
    P 0 ≤ P k + ∑ j ∈ Finset.range k, e j
  | 0, _ => by simp
  | k + 1, h => by
    have ih := telescopeR P e k fun j hj ↦ h j (by omega)
    have := h k (by omega)
    rw [Finset.sum_range_succ]
    linarith

/-- **Every deployed proof to `hybW1`'s, in the model**: the real world of several proofs and `D` with every request
answered by `hybW1`'s prover (a refusal read as no proof) are within `k · gapError (Q + k · C)` and the refusals'
probabilities at the cuts, given the deployed prover's step. -/
theorem chainR (hd : DeployedClose) (hC : ProofCostR C) (D : MultiDistinguisher) (k Q : Nat)
    (hc : D.QueryCostAtMost MultiQuery.callCost Q) (hp : D.QueryCostAtMost MultiQuery.proofCost k) :
    Rpm.Pr (Rpm.run (D.interp Security.Membership.realAnswer)) (· = true) ≤
        Rpm.Pr (Rpm.run (D.interp maskedAnswer)) (· = true) +
          ∑ j ∈ Finset.range k, (gapError (Q + k * C) + abortR (cutR j D 0)) ∧
      Rpm.Pr (Rpm.run (D.interp maskedAnswer)) (· = true) ≤
        Rpm.Pr (Rpm.run (D.interp Security.Membership.realAnswer)) (· = true) +
          ∑ j ∈ Finset.range k, (gapError (Q + k * C) + abortR (cutR j D 0)) := by
  let P : Nat → Rat := fun j ↦ Rpm.Pr (Rpm.run (hybR j D 0)) (· = true)
  let e : Nat → Rat := fun j ↦ gapError (Q + k * C) + abortR (cutR j D 0)
  have hs : ∀ j, P j ≤ P (j + 1) + e j ∧ P (j + 1) ≤ P j + e j := fun j ↦
    stepR hd j D _ (cutR_cost hC j D 0 Q k hc hp) selR_wellFormed
  have h0 : P 0 = Rpm.Pr (Rpm.run (D.interp Security.Membership.realAnswer)) (· = true) := by
    simp only [P]; rw [hybR_real 0 D 0 le_rfl]
  have hk : P k = Rpm.Pr (Rpm.run (D.interp maskedAnswer)) (· = true) := by
    simp only [P]; rw [hybR_masked k D 0 k hp (by omega)]
  have hf := telescopeR P e k fun j _ ↦ (hs j).1
  have hb := telescopeR (fun j ↦ P (k - j)) (fun j ↦ e (k - (j + 1))) k fun j hj ↦ by
    have := (hs (k - (j + 1))).2
    rwa [show k - (j + 1) + 1 = k - j by omega] at this
  simp only [Nat.sub_zero, Nat.sub_self] at hb
  have hrev : ∑ j ∈ Finset.range k, e (k - (j + 1)) = ∑ j ∈ Finset.range k, e j := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    congr 1
    omega
  rw [hrev] at hb
  rw [← h0, ← hk]
  exact ⟨hf, hb⟩

/-- info: 'Membership.Zk.Compose.Multi.chainR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chainR

end Membership.Zk.Compose.Multi

end
