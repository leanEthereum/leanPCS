module

public import Chain.Complete.Needs.Staged
public import Chain.Complete.End
public import Chain.Complete.Needs.Calls
public import Pi2.Sound.CommitFacts

/-!
# The honest run's stops, split

The bounds of three events for any run before π2's prover with `PreFacts` give `Needs` (`needs_of`).
-/

open LeanPCS

@[expose] public section

open Security

namespace Chain.Complete

open Spec Spec.Pi2
open Security.Middle
open LeanPCS.Security.Recursion (Setup)
open PcsUse.Honest (mergeE AlwaysE AlwaysOk AlwaysR CostE)

/-! ## The three events -/

/-- An opening of π2's refused. -/
def OpenEv (o : NOut) : Prop := o.stop = some .wProve ∨ o.stop = some .sProve ∨ o.stop = some .qProve

/-- The chain's degenerate events. The frame fails, and π2's verifier refuses the
prover's own stream or the frame check's `α` is degenerate. -/
def ChainEv (o : NOut) : Prop :=
  o.out.result = .frameFailure ∧
    (o.stop = some .verify ∨ (o.stop = none ∧ ∃ h, o.out.head = some h ∧ h.alpha ∈ Pi2.Complete.alphaBad o.out.circuit))

/-- The stops that never happen with the frame failing. The setups have no commitment,
the stock prover or M fails, the claim is not π2's, a commitment is not made, or nothing is made with no stop
named. -/
def NeverEv (o : NOut) : Prop :=
  o.out.result = .frameFailure ∧
    (o.stop = some .setup ∨ o.stop = some .middle ∨ o.stop = some .scope ∨ o.stop = some .commit ∨
      (o.stop = none ∧ o.out.made = false))

/-- The staged experiment's outcomes. -/
abbrev gameN (T : Target) (pre : ExceptT NOut Rpm.Comp B0) : Rpm.Comp NOut := mergeE <$> (expN T pre).run

/-! ## The run before π2's prover -/

/-- What the run holds before π2's prover, recorded. A stop is not the chain's, or the
claim is π2's with its facts and the first setup's commitment has its facts at a prefix of the record. -/
def PreR (T : Target) (r : Except NOut B0) (R : LeanPcs.PermutationTranscript) : Prop :=
  (∀ e, r = .error e → ¬ ChainEv e) ∧
    ∀ b, r = .ok b → PreOk b ∧ ClaimFacts b.claim ∧
      ∃ Rc, Rc <+: R ∧ Pi2.Sound.CommitFacts T.shape T.words b.setup.fixed Rc

/-- What a run before π2's prover gives the bounds, at `Q < 2^200` calls of the adversary. Its stops are the setups',
M's and the claim's form's, never one of `NeverEv`, its values have `PreOk`, its record has `PreR`, and it makes at
most `2^31 + Q + 2^34` calls. -/
structure PreFacts (T : Target) (pre : ExceptT NOut Rpm.Comp B0) (Q : ℕ) : Prop where
  stop : AlwaysE pre fun o ↦ o.stop = some .setup ∨ o.stop = some .middle ∨ o.stop = some .scope
  never : AlwaysE pre fun o ↦ ¬ NeverEv o
  ok : AlwaysOk pre PreOk
  record : AlwaysR pre (PreR T)
  cost : CostE pre (commitMax + commitMax + (Q + (2 ^ 34 + 0)))
  small : Q < 2 ^ 200

/-- π2's openings refused, at a target. At most leanPCS's completeness bound each. -/
def OpenNeeds (T : Target) : Prop :=
  ∀ pre Q, PreFacts T pre Q →
    Rpm.Pr (Rpm.run (gameN T pre)) OpenEv ≤ 3 * Security.LeanPcs.completenessBound (Q + 2 ^ 35)

/-- The chain's degenerate events, at a target. At most `(Q + 2^35) / 2^160 + (Q + 2^35)² / 2^317`. -/
def ChainNeeds (T : Target) : Prop :=
  ∀ pre Q, PreFacts T pre Q →
    Rpm.Pr (Rpm.run (gameN T pre)) ChainEv ≤ ((Q : ℚ) + 2 ^ 35) / 2 ^ 160 + ((Q : ℚ) + 2 ^ 35) ^ 2 / 2 ^ 317

/-- The stops that never happen, at a target, have probability zero. -/
def NeverNeeds (T : Target) : Prop :=
  ∀ pre Q, PreFacts T pre Q → Rpm.Pr (Rpm.run (gameN T pre)) NeverEv = 0

/-- The honest run's stops split in the three events. -/
theorem stopped_split (o : NOut) (h : Stopped o.out) : OpenEv o ∨ ChainEv o ∨ NeverEv o := by
  obtain ⟨hf, hm⟩ := h
  rcases hs : o.stop with _ | s
  · rcases hm with hm | hm
    · exact Or.inr (Or.inr ⟨hf, Or.inr (Or.inr (Or.inr (Or.inr ⟨hs, hm⟩)))⟩)
    · exact Or.inr (Or.inl ⟨hf, Or.inr ⟨hs, hm⟩⟩)
  · cases s
    · exact Or.inr (Or.inr ⟨hf, Or.inl hs⟩)
    · exact Or.inr (Or.inr ⟨hf, Or.inr (Or.inl hs)⟩)
    · exact Or.inr (Or.inr ⟨hf, Or.inr (Or.inr (Or.inl hs))⟩)
    · exact Or.inr (Or.inr ⟨hf, Or.inr (Or.inr (Or.inr (Or.inl hs)))⟩)
    · exact Or.inr (Or.inl ⟨hf, Or.inl hs⟩)
    · exact Or.inl (Or.inl hs)
    · exact Or.inl (Or.inr (Or.inl hs))
    · exact Or.inl (Or.inr (Or.inr hs))

/-- `Needs` at `proposedBound`, from the three events' bounds and the facts of `pre0`. -/
theorem needs_of {d : Deployment} {T : Target} {base : StockProver} (ho : OpenNeeds T) (hc : ChainNeeds T)
    (hn : NeverNeeds T) (hpre : ∀ a Q, Budget a Q → Q < 2 ^ 200 → PreFacts T (pre0 d T base a) Q) :
    Needs d T base proposedBound := by
  intro a Q hQ hQs
  have hb := hpre a Q hQ hQs
  rw [expT_eq_expN, PcsUse.Pr_run_map]
  have e : ∀ P : NOut → Prop, Rpm.Pr (Rpm.run (gameN T (pre0 d T base a))) P =
      Rpm.Pr (Rpm.run (expN T (pre0 d T base a)).run) fun a ↦ P (mergeE a) := fun P ↦ PcsUse.Pr_run_map _ _ _
  refine (PcsUse.Pr_run_mono _ fun a h ↦ stopped_split (mergeE a) h).trans ?_
  have s1 := PcsUse.Pr_run_or_le (expN T (pre0 d T base a)).run (fun a ↦ OpenEv (mergeE a))
    (fun a ↦ ChainEv (mergeE a) ∨ NeverEv (mergeE a))
  have s2 := PcsUse.Pr_run_or_le (expN T (pre0 d T base a)).run (fun a ↦ ChainEv (mergeE a))
    (fun a ↦ NeverEv (mergeE a))
  beta_reduce at s1 s2
  have h0 := hn _ Q hb
  have h1 := ho _ Q hb
  have h2 := hc _ Q hb
  rw [e] at h0 h1 h2
  unfold proposedBound
  generalize (((Q : ℚ) + 2 ^ 35) / 2 ^ 160 + ((Q : ℚ) + 2 ^ 35) ^ 2 / 2 ^ 317) = A at h2 ⊢
  generalize 3 * Security.LeanPcs.completenessBound (Q + 2 ^ 35) = B at h1 ⊢
  generalize Rpm.Pr (Rpm.run (expN T (pre0 d T base a)).run) (fun a ↦ OpenEv (mergeE a)) = x at h1 s1
  generalize Rpm.Pr (Rpm.run (expN T (pre0 d T base a)).run) (fun a ↦ ChainEv (mergeE a)) = y at h2 s2
  generalize Rpm.Pr (Rpm.run (expN T (pre0 d T base a)).run) (fun a ↦ NeverEv (mergeE a)) = z at h0 s2
  linarith

end Chain.Complete

end
