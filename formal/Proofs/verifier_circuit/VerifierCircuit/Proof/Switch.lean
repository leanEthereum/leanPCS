module

public import Spec.VerifierCircuit.Switch
import Batteries.Control.Lemmas

/-! # Switched steps at constant selectors

A constant selector unfolds each switched function to the present function: `mux`, `assertEqIf`, `switched` and
`grindCheckIf` at the constant one are their argument, the present assertion, the step and the present grind, and at
the constant zero they record nothing. The one-hot of an interval of one value records nothing, selects its value and
masks with the constant one. `readIf_step`, `switched_run` and `Mux.sponge_run` give the runs of `readIf`, `switched`
and the selection of two sponges.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

theorem constant_one_ne_zero : Val.constant 0 ≠ Val.constant 1 := by
  simp [Val.constant]
  decide

@[simp] theorem mux_one (on off : Val) : mux (.constant 1) on off = pure on := by
  simp [mux]

@[simp] theorem mux_zero (on off : Val) : mux (.constant 0) on off = pure off := by
  simp [mux, constant_one_ne_zero]

@[simp] theorem assertEqIf_one (a b : Val) : assertEqIf (.constant 1) a b = a.assertEq b := by
  simp [assertEqIf]

@[simp] theorem assertEqIf_zero (a b : Val) : assertEqIf (.constant 0) a b = pure () := by
  simp [assertEqIf, constant_one_ne_zero]

@[simp] theorem switched_one {α : Type} [Mux α] (keep : α) (step : Walk α) :
    Transcript.switched (.constant 1) keep step = step := by
  simp [Transcript.switched]

@[simp] theorem switched_zero {α : Type} [Mux α] (keep : α) (step : Walk α) :
    Transcript.switched (.constant 0) keep step = pure keep := by
  simp [Transcript.switched, constant_one_ne_zero]

/-- The one-hot of an interval of one value records nothing. -/
theorem OneHot.new_point (v : Nat) : OneHot.new v v v = pure ⟨v, v, [.constant 1]⟩ := by
  simp [OneHot.new, LeanVM.log2Ceil, LeanVM.bitLength, booleans, groupsOfThree, eqKernel, guard]

/-- At a selector that is not a constant, `switched` runs the step under `readIf`, then selects the sponge and the
output. -/
theorem switched_of_ne {α : Type} [Mux α] {sel : Val} (one : sel ≠ .constant 1) (zero : sel ≠ .constant 0)
    (keep : α) (step : Walk α) :
    Transcript.switched sel keep step = (do
      let sponge := (← get).sponge
      let output ← Transcript.readIf sel step
      let t ← get
      set { t with sponge := ← Mux.mux t.sponge sel sponge }
      Mux.mux output sel keep) := by
  simp [Transcript.switched, one, zero]

/-- `readIf` runs the step from the transcript itself where the hint of `sel` is one, and else from the transcript
with an empty proof and `reads` off, with the cursor and `reads` put back after it. Both branches append the unit of
the front words of the step with `sel`. -/
theorem readIf_run {α : Type} (sel : Val) (step : Walk α) (t : Transcript) (s : Builder) :
    ((Transcript.readIf sel step).run t).run s =
      ((if sel.assigned (s.values[·]!) = 1 then (step.run t).run s
        else ((step.run { t with cursor := { proof := [] }, reads := false }).run s).map
          fun ((x, u), b) => ((x, { u with cursor := t.cursor, reads := t.reads }), b)).map
        fun ((x, u), b) => ((x, { u with units := u.units.push (t.front.size, u.front.size, sel) }), b)) := by
  unfold Transcript.readIf
  simp only [Val.value, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set,
    MonadStateOf.set, modify, modifyGet, MonadStateOf.modifyGet, pure, StateT.pure, Option.bind, liftM, monadLift,
    MonadLift.monadLift, StateT.lift]
  split
  · simp only [bind, StateT.bind, StateT.modifyGet, pure, StateT.pure, Option.bind]
    cases step t s <;> rfl
  · simp only [bind, StateT.bind, StateT.modifyGet, StateT.set, pure, StateT.pure, Option.bind]
    cases step { t with cursor := { proof := [] }, reads := false } s <;> rfl

/-- Each run of `readIf` is a run of its step from a transcript with the same sponge and front words, with the same
output and end builder. The end transcript has the sponge and the front words of the step. -/
theorem readIf_step {α : Type} {sel : Val} {step : Walk α} {tr u : Transcript} {s t : Builder} {x : α}
    (run : ((Transcript.readIf sel step).run tr).run s = some ((x,u),t)) :
    ∃ tr' u', (step.run tr').run s = some ((x,u'),t) ∧ tr'.sponge = tr.sponge ∧ tr'.front = tr.front ∧
      u.sponge = u'.sponge ∧ u.front = u'.front := by
  rw [readIf_run] at run
  obtain ⟨⟨⟨y,v⟩,b⟩,hr,e⟩ := Option.map_eq_some_iff.mp run
  simp only [Prod.mk.injEq] at e
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := e
  split at hr
  · exact ⟨tr,v,hr,rfl,rfl,rfl,rfl⟩
  · obtain ⟨⟨⟨z,w⟩,c⟩,hz,e⟩ := Option.map_eq_some_iff.mp hr
    simp only [Prod.mk.injEq] at e
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := e
    exact ⟨_,w,hz,rfl,rfl,rfl,rfl⟩

/-- A run of `switched` at a selector that is not a constant is a run of `readIf`, then the selection of the sponge,
then the selection of the output. -/
theorem switched_run {α : Type} [Mux α] {sel : Val} {keep : α} {step : Walk α} {tr u : Transcript} {s t : Builder}
    {x : α} (one : sel ≠ .constant 1) (zero : sel ≠ .constant 0)
    (run : ((Transcript.switched sel keep step).run tr).run s = some ((x,u),t)) :
    ∃ y v c sp d, ((Transcript.readIf sel step).run tr).run s = some ((y,v),c) ∧
      (Mux.mux v.sponge sel tr.sponge).run c = some (sp,d) ∧ (Mux.mux y sel keep).run d = some (x,t) ∧
      u = { v with sponge := sp } := by
  rw [switched_of_ne one zero] at run
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at run
  obtain ⟨⟨⟨y,v⟩,c⟩,hr,run⟩ := Option.bind_eq_some_iff.mp run
  simp only [StateT.run_monadLift,StateT.run_set,StateT.run_bind,StateT.run_pure,pure_bind,bind_assoc] at run
  obtain ⟨⟨sp,d⟩,hs,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨z,e⟩,ho,run⟩ := Option.bind_eq_some_iff.mp run
  cases run
  exact ⟨y,v,c,sp,d,hr,hs,ho,rfl⟩

/-- The selection of two sponges keeps the tags of the pending values and whether a challenge is held. -/
theorem Mux.sponge_run {on keep sp : Sponge} {sel : Val} {s t : Builder}
    (run : (Mux.mux on sel keep).run s = some (sp,t)) :
    on.pending.map Prod.snd = keep.pending.map Prod.snd ∧ (keep.pending = [] → sp.pending = []) ∧
      (keep.ground = none → sp.ground = none) := by
  simp only [Mux.mux,StateT.run_bind] at run
  obtain ⟨⟨_,s1⟩,g1,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨_,s2⟩,-,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨ps,s3⟩,hp,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨_,s4⟩,-,run⟩ := Option.bind_eq_some_iff.mp run
  have tags : on.pending.map Prod.snd = keep.pending.map Prod.snd := by
    unfold guard at g1
    split at g1
    · assumption
    · exact absurd g1 (by simp [StateT.run_failure])
  have last : sp.pending = ps ∧ (keep.ground = none → sp.ground = none) := by
    split at run
    · obtain ⟨⟨_,_⟩,_,run⟩ := Option.bind_eq_some_iff.mp run
      cases run; exact ⟨rfl,fun h => by simp_all⟩
    · cases run; exact ⟨rfl,fun _ => rfl⟩
  refine ⟨tags,fun empty => ?_,last.2⟩
  rw [empty,List.zip_nil_right] at hp
  cases hp; exact last.1

end VerifierCircuit.Proof
