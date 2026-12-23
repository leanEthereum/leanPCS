module

public import Pi2.Sound.PcsSplit

/-!
# The openings' bound

The recursion's experiment is a frame game (`PcsUse.frameExperiment`) of the setups and the adversary
(`setupAdv`) and π2's contract at the setups (`piopAt`), read off by `gOut` (`experiment_frame`): the setups' log is
the record of their calls (`always_recorded_setup`). So `PcsUse.frame_extracted` bounds an accepted frame with an
opening not extracted (`Pr_openingsBroken_le`).
-/

@[expose] public section

namespace Pi2.Sound

open Spec LeanVM.Parameters LeanVM.Semantics Spec.Pi2
open Security.Recursion (Setup Adversary StreamCells deployments instanceAt)
open Security.Frame (recorded)
open PcsUse (Always)

/-- **A bind is fixed by its continuation on the values its computation reaches.** -/
theorem bind_eq_of_always {α β : Type} {P : α → Prop} {f g : α → Rpm.Comp β} :
    ∀ {c : Rpm.Comp α}, Always c P → (∀ a, P a → f a = g a) → c >>= f = c >>= g
  | .pure a, h, hfg => hfg a h
  | .query q k, h, hfg => by
    show Rpm.Free.query q (fun r ↦ k r >>= f) = Rpm.Free.query q (fun r ↦ k r >>= g)
    congr 1
    funext r
    exact bind_eq_of_always (c := k r) (h r) hfg

/-- An honest commitment's log is its record. -/
theorem always_recorded_honestCommitment (shape : LeanPcs.Shape) (words : Vector K (2 ^ shape.n)) :
    Always (recorded (Security.Frame.honestCommitment shape words)) fun p ↦ p.1.2 = p.2 := by
  unfold Security.Frame.honestCommitment
  rw [PcsUse.recorded_recorded]
  exact PcsUse.always_map ((always_true _).mono fun _ _ ↦ rfl)

/-- **The setups' log is the record of their calls.** -/
theorem always_recorded_setup (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program) :
    Always (recorded (Security.Recursion.setup d program)) fun p ↦ ∀ st, p.1 = some st → st.log = p.2 := by
  unfold Security.Recursion.setup
  refine PcsUse.always_recorded_bind (always_recorded_honestCommitment _ _) fun p hp ↦ ?_
  obtain ⟨⟨pi1, l1⟩, l1'⟩ := p
  change l1 = l1' at hp
  subst hp
  rcases pi1 with _ | pi1
  · rw [PcsUse.recorded_pure]
    intro st h
    cases h
  · dsimp only
    generalize Security.Recursion.circuitAt d pi1 = C
    refine PcsUse.always_recorded_bind (always_recorded_honestCommitment C.setupShape (Spec.Pi2.setupWords C))
      fun q hq ↦ ?_
    obtain ⟨⟨pi2, l2⟩, l2'⟩ := q
    change l2 = l2' at hq
    subst hq
    rw [PcsUse.recorded_pure]
    intro st h
    rcases pi2 with _ | pi2
    · cases h
    · cases h
      exact (congrArg (l1 ++ ·) (List.append_nil l2)).symm

/-- The setups, then the adversary given them (the default frame where a setup has no commitment). -/
def setupAdv (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program) (adversary : Adversary) :
    Rpm.Comp (Option Setup × Security.Frame.Attempt) :=
  Security.Recursion.setup d program >>= fun s ↦ match s with
    | none => pure (none, default)
    | some st => (fun a ↦ (some st, a)) <$> adversary st

/-- π2's contract at the setups (none: it reverts). -/
def piopAt (d : Spec.Recursion.Deployment) (a : Option Setup × Security.Frame.Attempt) : Bytes →
    Rpm.Comp (Option Bytes) :=
  match a.1 with
  | some st => Security.Recursion.piop d st
  | none => fun _ ↦ pure none

/-- The experiment's outcome of the frame game's. -/
def gOut (z : (Option Setup × Security.Frame.Attempt) × Rpm.Log × Bool) : Security.Recursion.Outcome :=
  match z.1.1 with
  | none => ⟨default, [], false⟩
  | some _ => ⟨z.1.2, z.2.1, z.2.2⟩

theorem frameAccepts_none (pso : List Bytes → Rpm.Comp Bytes) (data : Bytes) (openings : List (Bytes × Bytes)) :
    Security.Frame.frameAccepts (fun _ ↦ pure none) pso data openings = pure false := by
  unfold Security.Frame.frameAccepts
  split
  · rfl
  · rfl

/-- **The recursion's experiment is a frame game.** -/
theorem experiment_frame (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program) (adversary : Adversary) :
    Security.Recursion.experiment d program adversary =
      gOut <$> PcsUse.frameExperiment (setupAdv d program adversary) (piopAt d)
        Security.Frame.concretePcsStatement Prod.snd := by
  unfold Security.Recursion.experiment PcsUse.frameExperiment setupAdv
  rw [PcsUse.recorded_bind]
  conv_lhs => rw [← PcsUse.fst_recorded (Security.Recursion.setup d program), bind_map_left]
  simp only [map_bind, bind_assoc, bind_map_left]
  refine bind_eq_of_always (always_recorded_setup d program) fun p hp ↦ ?_
  obtain ⟨s, l⟩ := p
  rcases s with _ | st
  · simp only [PcsUse.recorded_pure, pure_bind, piopAt, frameAccepts_none, map_pure]
    rfl
  · simp only [PcsUse.recorded_map, bind_map_left]
    rw [hp st rfl]
    refine bind_congr fun q ↦ ?_
    simp only [piopAt, Security.Recursion.accepts, map_eq_bind_pure_comp, bind_assoc]
    rfl

end Pi2.Sound

end
