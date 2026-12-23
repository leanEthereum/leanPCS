module

public import Pi2.Contract.Values

/-!
# The reduction with the sumcheck fold (S32)

The replay's `reduceSumcheckR` simulates `Spec.Pi2.reduceSumcheckWith` at Keccak-f[1600]: the sumcheck's rounds
(`Sim.sumcheckRounds`, the verifier's `for` loop as a fold, `Sim.forIn`), `at_t`'s indicators by runs
(`runGroupR_is`), `eq_cells` (`eqCellsR_is`), `formula_bilinear` and `pushes_bilinear` (`bilinearR_is`,
`pushesBilinearR_is`), `σ(t)` solved, and the claims (`Sim.reduceSumcheck`).
-/

@[expose] public section

namespace Pi2.Contract

open Spec Spec.Evm Spec.Pi2 Base.Evm LeanVM.Parameters

namespace Ctx

variable (C : Ctx)

/-- **A `for` loop whose every step yields** is simulated by a fold. -/
theorem Sim.forIn {α β γ : Type} {fR : α → γ → RecM α} {F : γ → β → ChanM Id (ForInStep β)} {R : α → β → Prop}
    (l : List γ) (hm : ∀ a x, RMono (fR a x))
    (hf : ∀ x ∈ l, ∀ a b, R a b → C.Sim (fR a x) (F x b) fun a' s ↦ ∃ b', s = .yield b' ∧ R a' b') :
    ∀ a b, R a b → C.Sim (l.foldlM fR a) (forIn l b F) R := by
  induction l with
  | nil => exact fun a b h ↦ Sim.pure C h
  | cons x l ih =>
    intro a b h
    simp only [List.foldlM_cons, List.forIn_cons]
    refine Sim.bind C (hf x List.mem_cons_self a b h) (fun a' ↦ RMono.foldlM l hm a') fun a' s ⟨b', hs, hR⟩ ↦ ?_
    subst hs
    exact ih (fun y hy ↦ hf y (List.mem_cons_of_mem _ hy)) a' b' hR

omit C in
theorem forall₂_set {α β : Type} {R : α → β → Prop} {l : List α} {lE : List β} (h : List.Forall₂ R l lE) (i : Nat)
    {a : α} {b : β} (hab : R a b) : List.Forall₂ R (l.set i a) (lE.set i b) := by
  induction h generalizing i with
  | nil => simp
  | cons hxy _ ih =>
    rcases i with _ | i
    · exact List.Forall₂.cons hab (by assumption)
    · exact List.Forall₂.cons hxy (ih i)

theorem IsA.set! {is : Array Nat} {es : Array E} (h : C.IsA is es) (i : Nat) {k : Nat} {e : E} (hk : C.Is k e) :
    C.IsA (is.set! i k) (es.set! i e) := by
  simp only [IsA, Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]
  exact forall₂_set h i hk

end Ctx

end Pi2.Contract

end
