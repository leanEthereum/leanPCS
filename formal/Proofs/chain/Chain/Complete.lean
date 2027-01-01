module

public import Chain.Compose

/-!
# The chain's completeness from π2's honest frame

The honest chain ends with a failure of the stock prover, of M or of the frame, or with an accepted frame. The chain's
completeness charges the first two to their own fixed-function runs. So it follows from the frame's failure bound
`OuterComplete` (`completeness_of`).
-/

open LeanPCS

@[expose] public section

namespace Chain

open Security Security.Middle

/-- π2's honest frame on M's honest proof. For an execution in scope, the frame fails with probability at most
`completenessBound fold q`. -/
def OuterComplete (d : Deployment) (fold : Spec.Pi2.Fold) (base : StockProver) (outer : OuterProver) : Prop :=
  ∀ a q, Budget a q →
    probability (honestChain d fold base outer a) (fun ((i, e), r) ↦ ExecutionInScope d i e ∧ r = .frameFailure) ≤
      Recursion.completenessBound fold q

/-- The chain's completeness follows from π2's honest frame. -/
theorem completeness_of {d : Deployment} {fold : Spec.Pi2.Fold} {base : StockProver} {outer : OuterProver}
    (h : OuterComplete d fold base outer) : ChainCompleteness d fold base outer := by
  intro a q budget
  let game := honestChain d fold base outer a
  let fails := fun (p : Result → Prop) (x : (Input × Execution) × Result) ↦ ExecutionInScope d x.1.1 x.1.2 ∧ p x.2
  have split₁ := splitEvent (Rpm.run game) (fails (· ≠ .accepted))
    (fun x ↦ fails (· = .frameFailure) x ∨ fails (· = .middleFailure) x) (fails (· = .stockFailure)) (by
      rintro ⟨c, r⟩ ⟨hs, hr⟩
      cases r with
      | stockFailure => exact Or.inr ⟨hs, rfl⟩
      | middleFailure => exact Or.inl (Or.inr ⟨hs, rfl⟩)
      | frameFailure => exact Or.inl (Or.inl ⟨hs, rfl⟩)
      | accepted => exact absurd rfl hr)
  have split₂ := splitEvent (Rpm.run game) (fun x ↦ fails (· = .frameFailure) x ∨ fails (· = .middleFailure) x)
    (fails (· = .frameFailure)) (fails (· = .middleFailure)) fun _ h ↦ h
  exact Rat.le_trans split₁ (Rat.add_le_add_right.mpr (Rat.le_trans split₂ (Rat.add_le_add_right.mpr (h a q budget))))

end Chain

end
