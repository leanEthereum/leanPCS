module

public import VerifierCircuit.Proof.FinishUForms
public import VerifierCircuit.Proof.FinishFrontCoverage
public import VerifierCircuit.Proof.WalkSwitchLeaves
import Batteries.Control.Lemmas

/-! # The transcript of the empty proof

The empty proof has no byte. A read then takes no byte and leaves none, and a switched step puts back the cursor and
the reads flag of its start. So each transcript step of the walk keeps a transcript that reads and has no proof byte
left (`emptyCursorRules`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The transcript reads and has no proof byte left. -/
def EmptyCursor (_ : Builder) (t : Transcript) : Prop := t.reads = true ∧ t.cursor.proof = []

/-- A read from a cursor with no byte leaves no byte. -/
theorem cursor_read_empty {c : Cursor} (proof : c.proof = []) (side : Side) (n : ℕ) :
    (c.read side n).2.proof = [] := by
  unfold Cursor.read
  split
  · rename_i token rest h
    rw [proof] at h
    cases side <;> simp only [Side.take, takeBytes, takeBytesBack, List.take_nil, List.length_nil,
      List.drop_nil, Nat.le_zero] at h <;> split at h <;> simp_all
  · exact proof

/-- The ports family that keeps `EmptyCursor`. A module that uses it makes it a local instance. -/
@[instance_reducible] def emptyCursorActions : PortActions Walk := preserving EmptyCursor

section

attribute [local instance] emptyCursorActions

private theorem word_clean : PortsKept Transcript.word := by
  constructor; rintro s b t u v h run
  cases run
  exact ⟨h.1, cursor_read_empty h.2 _ _⟩

theorem next_cursor : PortsKept Transcript.next :=
  PortActions.bind word_clean fun _ => PortActions.bind word_clean fun _ => PortActions.bind word_clean fun _ =>
    PortActions.pure _

private theorem observe_clean (v : Val) : PortsKept (Transcript.observe v) := by
  constructor; intro s b t u x h run
  simp only [Transcript.observe, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
    StateT.run_monadLift, pure_bind, bind_assoc] at run
  obtain ⟨⟨p, c⟩, -, e⟩ := Option.bind_eq_some_iff.mp run
  cases e
  exact h

theorem scalar_cursor : PortsKept Transcript.nextScalar :=
  PortActions.bind next_cursor fun v => PortActions.bind (observe_clean v) fun _ => PortActions.pure v

private theorem digest_clean : PortsKept Transcript.nextDigest :=
  PortActions.bind word_clean fun _ => PortActions.bind word_clean fun _ => PortActions.bind word_clean fun _ =>
    PortActions.bind word_clean fun _ => PortActions.bind (observe_clean _) fun _ =>
      PortActions.bind (observe_clean _) fun _ => PortActions.pure _

private theorem sample_clean : PortsKept Transcript.sample := by
  constructor; intro s b t u x h run
  simp only [Transcript.sample, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
    StateT.run_monadLift, pure_bind, bind_assoc] at run
  obtain ⟨⟨⟨_, _⟩, _⟩, _, e⟩ := Option.bind_eq_some_iff.mp run
  cases e
  exact h

theorem grind_cursor (n : ℕ) : PortsKept (Transcript.grindCheck n) := by
  unfold Transcript.grindCheck
  split
  · exact PortActions.pure _
  · apply PortActions.bind next_cursor; intro v
    constructor; intro s b t u x h run
    simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_monadLift, pure_bind,
      bind_assoc] at run
    obtain ⟨⟨⟨j, sp⟩, c⟩, -, done⟩ := Option.bind_eq_some_iff.mp run
    change ((((fun _ : List Val => ()) <$> (liftM (bits j n) : Walk _)).run {t with sponge := sp}).run c) = _ at done
    simp only [StateT.run_map, StateT.run_monadLift, StateT.run_bind, StateT.run_pure] at done
    cases read : (bits j n).run c with
    | none => simp [read] at done
    | some pair =>
      obtain ⟨ys, e⟩ := pair
      simp [read] at done
      obtain ⟨rfl, rfl⟩ := done
      exact h

private theorem readIf_clean {α : Type} (sel : Val) {step : Walk α} (h : PortsKept step) :
    PortsKept (Transcript.readIf sel step) := by
  constructor; intro s b t u x ht run
  rw [readIf_run] at run
  obtain ⟨⟨⟨y, v⟩, c⟩, hr, e⟩ := Option.map_eq_some_iff.mp run
  simp only [Prod.mk.injEq] at e
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
  split at hr
  · exact ⟨(h.run ht hr).1, (h.run ht hr).2⟩
  · obtain ⟨⟨⟨z, w⟩, d⟩, -, e⟩ := Option.map_eq_some_iff.mp hr
    simp only [Prod.mk.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
    exact ⟨ht.1, ht.2⟩

/-- `switched` keeps the empty cursor where its step does. -/
theorem switched_cursor {α : Type} [Mux α] (sel : Val) (keep : α) {step : Walk α}
    (h : WalkPost EmptyCursor EmptyCursor step) :
    WalkPost EmptyCursor EmptyCursor (Transcript.switched sel keep step) := by
  constructor; intro s b t u x ht run
  by_cases one : sel = .constant 1
  · subst one; rw [switched_one] at run; exact h.run ht run
  by_cases zero : sel = .constant 0
  · subst zero; rw [switched_zero] at run; cases run; exact ht
  obtain ⟨y, v, c, sp, d, hr, -, -, rfl⟩ := switched_run one zero run
  have post := (readIf_clean sel h).run ht hr
  exact ⟨post.1, post.2⟩

/-- Each transcript step of the walk keeps a transcript that reads and has no proof byte left. -/
instance emptyCursorRules {inv : BuilderInvariant} : TranscriptRulesU inv (preserving EmptyCursor) where
  liftBuild _ := WalkPost.liftBuild fun h _ => h
  scalar := scalar_cursor
  digest := digest_clean
  sample := sample_clean
  grind := grind_cursor
  fail := ⟨fun _ run => by simp [Option.failure_eq_none] at run⟩
  guardWalk := post_guard EmptyCursor
  switched sel keep := fun _ h _ => switched_cursor sel keep h
  nextScalarOr padding := ⟨fun {s b t u x} ht run => by
    rw [nextScalarOr_of_reads padding ht.1] at run
    exact scalar_cursor.run ht run⟩
  reject := ⟨fun ht run => by cases run; exact ht⟩

end

end VerifierCircuit.Proof
