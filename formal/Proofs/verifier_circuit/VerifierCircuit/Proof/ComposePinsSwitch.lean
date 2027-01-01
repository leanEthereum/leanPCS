module

public import VerifierCircuit.Proof.ComposePinsFrontSteps
public import VerifierCircuit.Proof.Switch
import LeanPcs.Field
import Batteries.Control.Lemmas

/-! # Pins of switched steps

`mux`, each instance of `Mux.mux`, `readIf` and `switched` perform no join when the step and the selection of its
output perform none. Away from the constant one, `assertEqIf` joins only a new product with word 0, so it keeps each
alone word alone for any list of old words. `readIf` and `switched` keep the frame `Guarded` of their step. The front
frame `Steps` of `assertEqIf` and `switched` follows.
-/

@[expose] public section

namespace VerifierCircuit.Proof.Pins

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- A selection performs no join. -/
theorem mux_quiet (sel on off : Val) : Quietly (mux sel on off) := by unfold mux; repeat quiet_step

macro_rules | `(tactic| quiet_step) => `(tactic| with_reducible apply mux_quiet)

/-- The selection of a value performs no join. -/
theorem Mux.val_quiet (on sel keep : Val) : Quietly (Mux.mux on sel keep) := mux_quiet sel on keep

/-- The selection of two lists performs no join when the selection of two elements performs none. -/
theorem Mux.list_quiet {α : Type} [Mux α] {sel : Val} (each : ∀ a b : α, Quietly (Mux.mux a sel b))
    (on keep : List α) : Quietly (Mux.mux on sel keep) := by
  show Quietly (do guard (on.length = keep.length); (on.zip keep).mapM fun (a, b) => Mux.mux a sel b)
  repeat first | apply each | quiet_step

/-- The selection of two vectors of words performs no join. -/
theorem Mux.vector_quiet {n : Nat} (on : Vector Word n) (sel : Val) (keep : Vector Word n) :
    Quietly (Mux.mux on sel keep) := by
  simp only [Mux.mux]; repeat quiet_step

/-- The selection of two pairs performs no join when the selection of each side performs none. -/
theorem Mux.prod_quiet {α β : Type} [Mux α] [Mux β] {sel : Val} (left : ∀ a b : α, Quietly (Mux.mux a sel b))
    (right : ∀ a b : β, Quietly (Mux.mux a sel b)) (on keep : α × β) : Quietly (Mux.mux on sel keep) :=
  Quietly.bind (left _ _) fun _ => Quietly.bind (right _ _) fun _ => Quietly.pure _

macro_rules | `(tactic| quiet_step) => `(tactic| with_reducible first
  | apply Mux.unit_quiet | apply Mux.val_quiet | apply Mux.vector_quiet)

/-- The selection of two sponges performs no join. -/
theorem Mux.sponge_quiet (on : Sponge) (sel : Val) (keep : Sponge) : Quietly (Mux.mux on sel keep) := by
  simp only [Mux.mux]; repeat quiet_step

macro_rules | `(tactic| quiet_step) => `(tactic| with_reducible apply Mux.sponge_quiet)

/-- `readIf` performs no join when its step performs none. -/
theorem readIf_quiet {α : Type} (sel : Val) {step : Walk α} (h : WalkQuietly step) :
    WalkQuietly (Transcript.readIf sel step) := by
  unfold Transcript.readIf; repeat first | exact h | quiet_step

/-- `switched` performs no join when its step and the selection of its output perform none. -/
theorem switched_quiet {α : Type} [Mux α] (sel : Val) (keep : α) {step : Walk α} (h : WalkQuietly step)
    (each : ∀ a, Quietly (Mux.mux a sel keep)) : WalkQuietly (Transcript.switched sel keep step) := by
  unfold Transcript.switched; repeat first | exact h | apply readIf_quiet | apply each | quiet_step

/-- A product of a selector that is not the constant 0 or 1 and a value with cells is a new alone value. -/
theorem selector_product {s t : Builder} {sel d m : Val} (run : (sel.mul d).run s = some (m,t)) (st : PinState s)
    (one : sel ≠ .constant 1) (zero : sel ≠ .constant 0) {y : Ext} (hy : d.cells = some y) :
    AloneVal t m ∧ NewVal s.parent.size m := by
  cases hs : sel.cells with
  | some x => obtain ⟨al,nw,-⟩ := mul_cells run st hs hy; exact ⟨al,nw⟩
  | none =>
    rcases mul_none_left run hs with ⟨h,-⟩ | ⟨y',-,hm⟩
    · rw [hy] at h; cases h
    obtain ⟨c,k⟩ := sel
    cases hs
    rcases scale_cells hm st with ⟨rfl,-⟩ | ⟨rfl,-⟩ | ⟨-,al,nw⟩
    · exact absurd rfl zero
    · exact absurd rfl one
    · exact ⟨al,nw⟩

/-- The guard of `assertEqIf` fails on a difference with no cells. -/
private theorem difference_cells {s t u : Builder} {d : Val} {v : E} (value : d.value.run s = some (v,t))
    (check : (guard (d ≠ .constant v) : Build Unit).run t = some ((),u)) : ∃ y, d.cells = some y := by
  obtain ⟨c,k⟩ := d
  cases c with
  | some y => exact ⟨y,rfl⟩
  | none =>
    simp only [Val.value,Val.assigned] at value
    cases value
    simp only [Val.constant,Option.elim,zero_add,ne_eq,guard] at check
    exact absurd check (by simp [StateT.run_failure])

/-- Away from the constant one, `assertEqIf` joins only a new product with word 0. -/
theorem assertEqIf_guarded {old : List Word} {sel : Val} (one : sel ≠ .constant 1) (a b : Val) :
    Guarded old (assertEqIf sel a b) := by
  intro s x t run st
  by_cases zero : sel = .constant 0
  · subst zero; rw [assertEqIf_zero] at run; cases run; exact Reach.refl st
  simp only [assertEqIf,one,zero,↓reduceIte,StateT.run_bind] at run
  obtain ⟨⟨d,s1⟩,hd,run⟩ := Option.bind_eq_some_iff.mp run
  have q1 := Val.add_quiet a b hd st.size
  split at run
  · simp only [StateT.run_bind] at run
    obtain ⟨⟨v,s2⟩,hv,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨_,s3⟩,hg,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨m,s4⟩,hm,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨y,hy⟩ := difference_cells hv hg
    have q2 := Val.value_quiet d hv (q1.values st.size)
    have q13 := (q1.trans q2).trans (Quietly.guard _ hg ((q1.trans q2).values st.size))
    have st3 := q13.state st
    obtain ⟨al,nw⟩ := selector_product hm st3 one zero hy
    have q4 := Val.mul_quiet sel d hm st3.size
    exact assertEq_reach run (Reach.of_quiet (q13.trans q4) st) (.inl (al.fresh (q4.state st3)))
      (nw.touched q13.size) (touched_none rfl)
  · cases run; exact Reach.of_quiet q1 st

end VerifierCircuit.Proof.Pins
