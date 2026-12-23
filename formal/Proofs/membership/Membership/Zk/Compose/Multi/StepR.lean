-- New here: one step of the deployed prover's hybrid over the requests, from the deployed prover's step.
module

public import Membership.Zk.Compose.Multi.HybR

/-!
# Several proofs: one step from the deployed prover to `hybW1`'s, in the random-permutation model

* `pr_split`, `pr_le_off`: two continuations of one prefix, in the model: they split along an event on which one is
  `true` and the other `false`; they agree off an event, so they are within its probability.
* **`stepR`**: hybrids `j` and `j + 1` of `hybR` are within the deployed prover's step (`DeployedClose`, `gapError`)
  and the probability that `hybW1`'s prover refuses at request `j` (`abortR`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
-- The layout is an instance of leanPCS's development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace Membership.Zk.Compose.Multi

open OracleComp OracleSpec LeanVM LeanVM.Parameters LeanVM.Semantics Spec.Membership
open Security.Membership (MultiQuery MultiDistinguisher)
open scoped ENNReal

/-! ## Two continuations of one prefix -/

section Split

variable {α : Type} (X : Rpm.Comp α) (f g : α → Rpm.Comp Bool) (B : α → Bool)

/-- **Two continuations split along an event**: on it the first is `true` and the second `false`, off it they agree. -/
theorem pr_split (h1 : ∀ a, B a = true → f a = pure true ∧ g a = pure false)
    (h2 : ∀ a, B a = false → f a = g a) :
    Rpm.Pr (Rpm.run (X >>= f)) (· = true) =
      Rpm.Pr (Rpm.run (X >>= fun a ↦ pure (B a))) (· = true) + Rpm.Pr (Rpm.run (X >>= g)) (· = true) := by
  have e : ENNReal.ofReal (Rpm.Pr (Rpm.run (X >>= f)) (· = true)) =
      ENNReal.ofReal (Rpm.Pr (Rpm.run (X >>= fun a ↦ pure (B a))) (· = true)) +
        ENNReal.ofReal (Rpm.Pr (Rpm.run (X >>= g)) (· = true)) := by
    rw [PcsUse.ofReal_Pr_run_eq, PcsUse.ofReal_Pr_run_eq, PcsUse.ofReal_Pr_run_eq, PcsUse.runFrom_bind,
      PcsUse.runFrom_bind, PcsUse.runFrom_bind, prEvent_bind_eq_tsum, prEvent_bind_eq_tsum, prEvent_bind_eq_tsum,
      ← tsum_add]
    refine tsum_congr fun z ↦ ?_
    rw [← mul_add]
    congr 1
    cases hB : B z.1
    · rw [h2 _ hB, PcsUse.runFrom_pure]
      simp
    · rw [(h1 _ hB).1, (h1 _ hB).2]
      simp only [PcsUse.runFrom_pure]
      simp
  rw [← ENNReal.ofReal_add (by exact_mod_cast Rpm.Pr_nonneg _ _) (by exact_mod_cast Rpm.Pr_nonneg _ _)] at e
  have := (ENNReal.ofReal_eq_ofReal_iff (by exact_mod_cast Rpm.Pr_nonneg _ _)
    (by exact_mod_cast add_nonneg (Rpm.Pr_nonneg _ _) (Rpm.Pr_nonneg _ _))).1 e
  exact_mod_cast this

/-- **Two continuations that agree off an event** are within its probability. -/
theorem pr_le_off (h : ∀ a, B a = false → f a = g a) :
    Rpm.Pr (Rpm.run (X >>= f)) (· = true) ≤
      Rpm.Pr (Rpm.run (X >>= g)) (· = true) + Rpm.Pr (Rpm.run (X >>= fun a ↦ pure (B a))) (· = true) := by
  have e : ENNReal.ofReal (Rpm.Pr (Rpm.run (X >>= f)) (· = true)) ≤
      ENNReal.ofReal (Rpm.Pr (Rpm.run (X >>= g)) (· = true)) +
        ENNReal.ofReal (Rpm.Pr (Rpm.run (X >>= fun a ↦ pure (B a))) (· = true)) := by
    rw [PcsUse.ofReal_Pr_run_eq, PcsUse.ofReal_Pr_run_eq, PcsUse.ofReal_Pr_run_eq, PcsUse.runFrom_bind,
      PcsUse.runFrom_bind, PcsUse.runFrom_bind, prEvent_bind_eq_tsum, prEvent_bind_eq_tsum, prEvent_bind_eq_tsum,
      ← tsum_add]
    refine tsum_le_tsum fun z ↦ ?_
    rw [← mul_add]
    gcongr
    cases hB : B z.1
    · rw [h _ hB, PcsUse.runFrom_pure]
      simp
    · rw [PcsUse.runFrom_pure]
      simp only [prEvent_pure, ↓reduceIte]
      exact (prEvent_le_one _).trans le_add_self
  rw [← ENNReal.ofReal_add (by exact_mod_cast Rpm.Pr_nonneg _ _) (by exact_mod_cast Rpm.Pr_nonneg _ _)] at e
  have := (ENNReal.ofReal_le_ofReal_iff
    (by exact_mod_cast add_nonneg (Rpm.Pr_nonneg _ _) (Rpm.Pr_nonneg _ _))).1 e
  exact_mod_cast this

end Split

/-! ## The step -/

/-- The cut's request, if any. -/
def selR : CutR → Option (Statement × Witness)
  | .inl _ => none
  | .inr ⟨(statement, witness, _), _⟩ => some (statement, witness)

/-- The cut's continuation. -/
def decR : CutR → Option Proof → Rpm.Comp Bool
  | .inl b => fun _ ↦ pure b
  | .inr ⟨(_, _, d), _⟩ => d

/-- The cut with `hybW1`'s prover's answer at its request (none if `D` stopped first). -/
noncomputable def withMasked (c : CutR) : Rpm.Comp (CutR × Option (Option Proof)) :=
  match c with
  | .inl _ => pure (c, none)
  | .inr ⟨(statement, witness, _), _⟩ => (c, ·) <$> maskedRpm statement witness

/-- `hybW1`'s prover refused at the cut's request. -/
def refusedR : CutR × Option (Option Proof) → Bool
  | (.inr _, none) => true
  | _ => false

/-- **The probability that `hybW1`'s prover refuses at the request** a cut stops at. -/
noncomputable def abortR (pre : Rpm.Comp CutR) : Rat :=
  Rpm.Pr (Rpm.run (pre >>= withMasked >>= fun a ↦ pure (refusedR a))) (· = true)

/-- `D` stopped first with `true`. -/
def finTrue : CutR → Bool
  | .inl b => b
  | .inr _ => false

/-- The rest of a cut, `false` if `D` stopped first. -/
noncomputable def finishF (answer : Statement → Witness → Rpm.Comp (Option Proof)) : CutR → Rpm.Comp Bool
  | .inl _ => pure false
  | .inr ⟨(statement, witness, d), _⟩ => answer statement witness >>= d

theorem finish_split (answer : Statement → Witness → Rpm.Comp (Option Proof)) (pre : Rpm.Comp CutR) :
    Rpm.Pr (Rpm.run (pre >>= finish answer)) (· = true) =
      Rpm.Pr (Rpm.run (pre >>= fun c ↦ pure (finTrue c))) (· = true) +
        Rpm.Pr (Rpm.run (pre >>= finishF answer)) (· = true) :=
  pr_split pre _ _ finTrue
    (fun c hc ↦ by rcases c with b | ⟨⟨st, w, d⟩, hs⟩ <;> simp_all [finTrue, finish, finishF])
    (fun c hc ↦ by rcases c with b | ⟨⟨st, w, d⟩, hs⟩ <;> simp_all [finTrue, finish, finishF])

theorem deployedGame_eq (pre : Rpm.Comp CutR) :
    deployedGame pre selR decR = pre >>= finishF Security.Membership.honestProof := by
  unfold deployedGame
  refine bind_congr fun c ↦ ?_
  rcases c with b | ⟨⟨st, w, d⟩, hs⟩ <;> rfl

/-- `hybW1`'s prover, a refusal read as no proof, against `false` on a refusal: within the refusal's probability. -/
theorem masked_close (pre : Rpm.Comp CutR) :
    Rpm.Pr (Rpm.run (pre >>= finishF maskedNone)) (· = true) ≤
        Rpm.Pr (Rpm.run (maskedGame pre selR decR)) (· = true) + abortR pre ∧
      Rpm.Pr (Rpm.run (maskedGame pre selR decR)) (· = true) ≤
        Rpm.Pr (Rpm.run (pre >>= finishF maskedNone)) (· = true) + abortR pre := by
  let f : CutR × Option (Option Proof) → Rpm.Comp Bool := fun a ↦ match a.1 with
    | .inl _ => pure false
    | .inr ⟨(_, _, d), _⟩ => d (a.2.getD none)
  let g : CutR × Option (Option Proof) → Rpm.Comp Bool := fun a ↦ match a.1 with
    | .inl _ => pure false
    | .inr ⟨(_, _, d), _⟩ => orFalse d a.2
  have ef : pre >>= finishF maskedNone = pre >>= withMasked >>= f := by
    rw [bind_assoc]
    refine bind_congr fun c ↦ ?_
    rcases c with b | ⟨⟨st, w, d⟩, hs⟩
    · rfl
    · simp only [finishF, withMasked, maskedNone]
      rw [bind_map_left, bind_map_left]
  have eg : maskedGame pre selR decR = pre >>= withMasked >>= g := by
    unfold maskedGame
    rw [bind_assoc]
    refine bind_congr fun c ↦ ?_
    rcases c with b | ⟨⟨st, w, d⟩, hs⟩
    · rfl
    · simp only [withMasked, selR, decR]
      rw [bind_map_left]
  have hfg : ∀ a, refusedR a = false → f a = g a := by
    rintro ⟨c, o⟩ ha
    rcases c with b | ⟨⟨st, w, d⟩, hs⟩
    · rfl
    · rcases o with _ | p
      · simp [refusedR] at ha
      · rfl
  rw [ef, eg]
  exact ⟨pr_le_off _ f g refusedR hfg, pr_le_off _ g f refusedR fun a ha ↦ (hfg a ha).symm⟩

/-- **One step of `hybR`**: hybrids `j` and `j + 1` are within the deployed prover's step at the cut's calls and the
refusal's probability at the cut. -/
theorem stepR (hd : DeployedClose) (j : Nat) (D : MultiDistinguisher) (N : Nat)
    (hN : (cutR j D 0).QueryCostWithin Rpm.permutationCallCost N
      (fun c rest ↦ ∀ proof, (decR c proof).QueryCostAtMost Rpm.permutationCallCost rest))
    (hb : ∀ c st w, selR c = some (st, w) → st.resolvedClaim.bytes.length ≤ 2 ^ 80) :
    Rpm.Pr (Rpm.run (hybR j D 0)) (· = true) ≤
        Rpm.Pr (Rpm.run (hybR (j + 1) D 0)) (· = true) + (gapError N + abortR (cutR j D 0)) ∧
      Rpm.Pr (Rpm.run (hybR (j + 1) D 0)) (· = true) ≤
        Rpm.Pr (Rpm.run (hybR j D 0)) (· = true) + (gapError N + abortR (cutR j D 0)) := by
  obtain ⟨d1, d2⟩ := hd (cutR j D 0) selR decR N hN hb
  obtain ⟨m1, m2⟩ := masked_close (cutR j D 0)
  have s1 := finish_split Security.Membership.honestProof (cutR j D 0)
  have s2 := finish_split maskedNone (cutR j D 0)
  rw [← hybR_cut_dep j D 0 (Nat.zero_le _)] at s1
  rw [← hybR_cut_mask j D 0 (Nat.zero_le _)] at s2
  rw [deployedGame_eq] at d1 d2
  constructor <;> linarith

/-- info: 'Membership.Zk.Compose.Multi.stepR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stepR

end Membership.Zk.Compose.Multi

end
