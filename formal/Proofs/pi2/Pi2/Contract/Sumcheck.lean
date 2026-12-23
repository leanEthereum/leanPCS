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

/-- The sumcheck loop's state: the round's coefficients, the sum, the point. -/
def RoundRel (st : (Nat × Nat × Nat) × Nat × Array Nat) (se : (E × E × E) × E × Array E) : Prop :=
  C.Is st.1.1 se.1.1 ∧ C.Is st.1.2.1 se.1.2.1 ∧ C.Is st.1.2.2 se.1.2.2 ∧ C.Is st.2.1 se.2.1 ∧ C.IsA st.2.2 se.2.2

/-- **A round's challenge and sum.** -/
theorem Sim.roundTail (vars round : Nat) {co : Nat × Nat × Nat} {coe : E × E × E} (hco : C.Is co.1 coe.1 ∧
    C.Is co.2.1 coe.2.1 ∧ C.Is co.2.2 coe.2.2) {pt : Array Nat} {pte : Array E} (hpt : C.IsA pt pte) :
    C.Sim (do
        let x ← sampleR C.ix
        let sum ← Pi2.Contract.lift do
          add C.ix co.1 (← mul C.ix x (← add C.ix co.2.1 (← mul C.ix x co.2.2)))
        Pure.pure (co, sum, pt.set! (vars - 1 - round) x))
      (do
        let x ← sampleWith keccakPerm
        let pointX := pte.set! (vars - 1 - round) x
        match coe with
        | (c0, c1, c2) => Pure.pure (ForInStep.yield (coe, c0 + x * (c1 + x * c2), pointX)))
      fun a' s ↦ ∃ b', s = .yield b' ∧ C.RoundRel a' b' := by
  obtain ⟨c0, c1, c2⟩ := coe
  refine Sim.bind C (Sim.sample C) (fun _ ↦ by rmono) fun x xe hx ↦ ?_
  refine Sim.liftL C (Q := fun s ↦ C.Is s (c0 + xe * (c1 + xe * c2))) ?_ (fun _ ↦ RMono.pure _) fun sum hs ↦ ?_
  · apply Holds.bind
    refine (C.mul_is hx hco.2.2).weaken fun m1 hm1 ↦ ?_
    apply Holds.bind
    refine (C.add_is hco.2.1 hm1).weaken fun m2 hm2 ↦ ?_
    apply Holds.bind
    refine (C.mul_is hx hm2).weaken fun m3 hm3 ↦ ?_
    exact C.add_is hco.1 hm3
  · exact Sim.pure C ⟨_, rfl, hco.1, hco.2.1, hco.2.2, hs, Ctx.IsA.set! C hpt _ hx⟩

/-- **The sumcheck's rounds.** -/
theorem Sim.sumcheckRounds (vars : Nat) :
    C.Sim (sumcheckRoundsR C.ix vars) (Spec.Pi2.sumcheckRounds keccakPerm vars) fun r e ↦
      C.Is r.1 e.1 ∧ C.IsA r.2.1 e.2.1 ∧ C.Is r.2.2 e.2.2 := by
  unfold sumcheckRoundsR Spec.Pi2.sumcheckRounds
  refine Sim.bind C (Sim.nextScalars C 3) (fun _ ↦ by rmono) fun first fe hf ↦ ?_
  refine Sim.liftL C (Q := fun t ↦ C.Is t.1 (fe.getD 0 0) ∧ C.Is t.2.1 (fe.getD 1 0) ∧ C.Is t.2.2.1 (fe.getD 2 0) ∧
      C.Is t.2.2.2.1 (fe.getD 1 0 + fe.getD 2 0) ∧ C.Is t.2.2.2.2 0) ?_ (fun _ ↦ by rmono) fun t ht ↦ ?_
  · apply Holds.bind
    refine (C.getElem?_is hf 0).weaken fun f0 h0 ↦ ?_
    apply Holds.bind
    refine (C.getElem?_is hf 1).weaken fun f1 h1 ↦ ?_
    apply Holds.bind
    refine (C.getElem?_is hf 2).weaken fun f2 h2 ↦ ?_
    apply Holds.bind
    refine (C.add_is h1 h2).weaken fun th hth ↦ ?_
    apply Holds.bind
    exact (C.cnst_is 0).weaken fun z hz ↦ Holds.pure ⟨h0, h1, h2, hth, hz⟩
  obtain ⟨f0, f1, f2, theta, z0⟩ := t
  obtain ⟨h0, h1, h2, hth, hz⟩ := ht
  dsimp only
  refine Sim.bind C (Sim.forIn C (R := C.RoundRel) _ (fun st r ↦ RMono.roundR C.ix vars st r) (fun round _ st se h ↦ ?_)
    _ _ ⟨h0, h1, h2, hth, by simpa [IsA] using forall₂_replicate hz vars⟩) (fun _ ↦ RMono.pure _)
    fun st se h ↦ Sim.pure C ⟨hth, h.2.2.2.2, h.2.2.2.1⟩
  unfold roundR
  dsimp only
  by_cases hr : round > 0
  · simp only [hr, ↓reduceIte]
    refine Sim.bind C (Sim.nextScalar C) (fun _ ↦ by rmono) fun c0 c0e h0 ↦ ?_
    refine Sim.bind C (Sim.nextScalar C) (fun _ ↦ by rmono) fun c2 c2e h2 ↦ ?_
    refine Sim.liftL C (C.add_is h.2.2.2.1 h2) (fun _ ↦ by rmono) fun c1 hc1 ↦ ?_
    exact Sim.roundTail C vars round (co := (c0, c1, c2)) (coe := (c0e, se.2.1 + c2e, c2e)) ⟨h0, hc1, h2⟩ h.2.2.2.2
  · simp only [hr, ↓reduceIte]
    exact Sim.roundTail C vars round ⟨h.1, h.2.1, h.2.2.1⟩ h.2.2.2.2

end Ctx

end Pi2.Contract

end
