module

public import Chain.Complete.Zero
public import Chain.Complete

/-!
# π2's honest frame on π1, from the honest run's bound

`proposedBound`: the bound of the honest run's stops and degenerate challenges, Security's bound at either fold
(`proposedBound_eq`). A bound on the honest run's stops (`Needs`) gives `Chain.OuterComplete`
(`outerComplete_of_needs`).
-/

@[expose] public section

open Security

namespace Chain.Complete

section

open Security

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Field
open LeanVM (bytecodeWords)
open Security.Recursion
open PcsUse.Honest (mergeE)

/-- **The bound of the honest run's stops and degenerate challenges** at `Q` calls of the adversary: the chain's
degenerate challenges `(Q + 2^35) / 2^160 + (Q + 2^35)² / 2^317` and leanPCS's completeness for π2's three openings,
`2^35` bounding the setups', the provers' and the frame check's calls (membership's form, `needsBound`). -/
def proposedBound (Q : ℕ) : ℚ :=
  ((Q : ℚ) + 2 ^ 35) / 2 ^ 160 + ((Q : ℚ) + 2 ^ 35) ^ 2 / 2 ^ 317 + 3 * Security.LeanPcs.completenessBound (Q + 2 ^ 35)

/-! ## The three events -/

/-- `proposedBound` reaches `1` past `2^200` calls. -/
theorem proposedBound_big (Q : ℕ) (hQ : 2 ^ 200 ≤ Q) : 1 ≤ proposedBound Q := by
  unfold proposedBound
  have hq : (2 : ℚ) ^ 200 ≤ Q := by exact_mod_cast hQ
  have h1 : (1 : ℚ) ≤ ((Q : ℚ) + 2 ^ 35) / 2 ^ 160 := by
    rw [le_div_iff₀ (by positivity)]
    have : (2 : ℚ) ^ 160 ≤ 2 ^ 200 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have : (0 : ℚ) ≤ 2 ^ 35 := by positivity
    linarith
  have h2 : (0 : ℚ) ≤ ((Q : ℚ) + 2 ^ 35) ^ 2 / 2 ^ 317 := by positivity
  have h3 : (0 : ℚ) ≤ 3 * Security.LeanPcs.completenessBound (Q + 2 ^ 35) := by
    unfold Security.LeanPcs.completenessBound; positivity
  exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg h1 h2) h3

/-- **`proposedBound` is Security's bound**, at either fold (π2's own claims three in both). -/
theorem proposedBound_eq (F : Fold) : proposedBound = completenessBound F := by
  funext Q
  cases F <;> simp [proposedBound, completenessBound, Fold.ownClaims]

end

open Spec Spec.Pi2
open Security.Pi1
open Security.Recursion (Setup)

/-- The honest run's stops and degenerate challenges. The frame fails, and π2's proof is
not made or the frame check's `α` is degenerate. -/
def Stopped (o : TOut) : Prop :=
  o.result = .frameFailure ∧ (o.made = false ∨ ∃ h, o.head = some h ∧ h.alpha ∈ Pi2.Complete.alphaBad o.circuit)

/-- What the PCS layer must bound at a target, for π1's deployment and the stock prover.
It bounds the honest run's stops and degenerate challenges below `2^200` calls of the adversary. -/
def Needs (d : Deployment) (T : Target) (base : StockProver) (bound : ℕ → ℚ) : Prop :=
  ∀ (a : Setup → Rpm.Comp (Input × Execution)) (Q : ℕ), Budget a Q → Q < 2 ^ 200 →
    Rpm.Pr (Rpm.run (expT d T base a)) Stopped ≤ bound Q

/-- π2's honest frame on π1's honest proof, from the honest run's bound. -/
theorem outerComplete_of_needs {d : Deployment} {fold : Fold} {graph : Root → Spec.Record.Graph} {base : StockProver}
    (hg : Graphed d fold graph) (hm : Pi1Honest d) (hw : WitnessFacts (targetOf d fold graph))
    (ha : AlgebraClaims fold) (hnz : WitnessNonzero (targetOf d fold graph)) (hd : Deployed (targetOf d fold graph))
    (hn : Needs d (targetOf d fold graph) base (Recursion.completenessBound fold)) :
    OuterComplete d fold base plainOuter := by
  intro a Q hQ
  refine (PcsUse.Pr_run_mono (q := fun x ↦ x.2 = Result.frameFailure) _ fun ⟨⟨_, _⟩, _⟩ hx ↦ hx.2).trans ?_
  rw [← PcsUse.Pr_run_map Prod.snd _ (· = Result.frameFailure), expT_eq hg hm, PcsUse.Pr_run_map]
  by_cases hQs : Q < 2 ^ 200
  · have hev : ∀ o : TOut, o.result = .frameFailure → Stopped o ∨ Zero o := by
      intro o hr
      cases hm' : o.made
      · exact Or.inl ⟨hr, Or.inl hm'⟩
      · by_cases ha' : ∃ h, o.head = some h ∧ h.alpha ∈ Pi2.Complete.alphaBad o.circuit
        · exact Or.inl ⟨hr, Or.inr ha'⟩
        · exact Or.inr ⟨hr, hm', fun h hh hb ↦ ha' ⟨h, hh, hb⟩⟩
    refine (PcsUse.Pr_run_mono _ hev).trans ((PcsUse.Pr_run_or_le _ _ _).trans ?_)
    rw [zero hw ha hnz hd hm (fun f i stream ↦ hg.recorded f i stream) base a Q hQ hQs, add_zero]
    exact hn a Q hQ hQs
  · refine (PcsUse.Honest.Pr_run_le_one _ _).trans ?_
    rw [← Chain.Complete.proposedBound_eq fold]
    exact Chain.Complete.proposedBound_big Q (Nat.le_of_not_lt hQs)

end Chain.Complete

end
