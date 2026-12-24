-- New here: the honest writer's phases keep everything written read and extend the stream.
module

public import Pi1.Complete.Glue.Defs

/-!
# The writer's phases extend the stream

`Ext p`: from a written channel, the writer program `p` (in `Id`) leaves a written channel whose stream extends the
one it started from. It holds of the writer's operations and is closed under `bind`; so of `frontA` and `backPre`
(`ext_frontA`, `ext_backPre`).
-/

@[expose] public section

namespace Pi1.Complete.Glue

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover

/-- **The program extends a written stream.** -/
def Ext {α : Type} (p : WriterM Id α) : Prop :=
  ∀ c, Written c → Written (p.run c).2 ∧ ∃ B, (p.run c).2.stream.toList = c.stream.toList ++ B

/-- `pure` extends a written stream. -/
theorem ext_pure {α : Type} (a : α) : Ext (pure a : WriterM Id α) := fun c h ↦ ⟨h, [], by simp; rfl⟩

/-- A bind of stream-extending programs extends the stream. -/
theorem ext_bind {α β : Type} {p : WriterM Id α} {f : α → WriterM Id β} (hp : Ext p) (hf : ∀ a, Ext (f a)) :
    Ext (p >>= f) := by
  intro c h
  have e : (p >>= f).run c = (f (p.run c).1).run (p.run c).2 := rfl
  obtain ⟨h1, B1, e1⟩ := hp c h
  obtain ⟨h2, B2, e2⟩ := hf (p.run c).1 _ h1
  rw [e]
  exact ⟨h2, B1 ++ B2, by rw [e2, e1, List.append_assoc]⟩

theorem ext_writeBytes (b : Bytes) : Ext (writeBytes b : WriterM Id Unit) := fun c h ↦
  ⟨h.write b, b, write_stream c b⟩

/-- `send` extends a written stream. -/
theorem ext_send (x : E) : Ext (send x : WriterM Id Unit) := ext_writeBytes _

theorem ext_sendRoot (r : Bytes) : Ext (sendRoot r : WriterM Id Unit) := ext_writeBytes _

theorem ext_sendInteger (v n : Nat) : Ext (sendInteger v n : WriterM Id Unit) := ext_writeBytes _

/-- `sendAll` extends a written stream. -/
theorem ext_sendAll (xs : List E) : Ext (sendAll xs : WriterM Id Unit) := fun c h ↦ by
  have e := sendAll_run xs c
  have e' : (sendAll xs : WriterM Id Unit).run c = ((), c.write (scalarsBytes xs)) := e
  rw [e']
  exact ⟨h.write _, _, write_stream c _⟩

theorem ext_sampleWideW (g : KeccakState → KeccakState) (n : Nat) :
    Ext (sampleWideW (permOf g) n : WriterM Id (List E)) := fun c h ↦ by
  have e := sampleWideW_run (permOf g) n c
  rw [sampleWideWith_eq] at e
  have e' : (sampleWideW (permOf g) n : WriterM Id (List E)).run c =
      ((List.range n).map (challengeAt (Id.run (keccak256RateWith (permOf g) c.absorbing))),
        { c with absorbed := c.cursor, state := (Id.run (keccak256RateWith (permOf g) c.absorbing)).take 32 }) := e
  rw [e']
  exact ⟨h.update _ _, [], by simp⟩

theorem ext_forIn_sendInteger (l : List Nat) :
    Ext (forIn l PUnit.unit fun rows (_ : PUnit) ↦ do
      sendInteger rows 4
      pure (ForInStep.yield PUnit.unit) : WriterM Id PUnit) := by
  induction l with
  | nil => exact ext_pure _
  | cons x l ih =>
    rw [List.forIn_cons]
    refine ext_bind (ext_bind (ext_sendInteger _ _) fun _ ↦ ext_pure _) fun st ↦ ?_
    rcases st with b | b <;> cases b
    · exact ext_pure _
    · exact ih

/-- `frontA` extends a written stream. -/
theorem ext_frontA (g : KeccakState → KeccakState) (trace : Trace) (c1 : LeanPcs.Commitment) :
    Ext (frontA (permOf g) trace c1) := by
  unfold frontA
  exact ext_bind (ext_forIn_sendInteger _) fun _ ↦ ext_bind (ext_sendRoot _) fun _ ↦
    ext_bind (ext_send _) fun _ ↦ ext_sampleWideW g 4

/-- `backPre` extends a written stream. -/
theorem ext_backPre (g : KeccakState → KeccakState) (trace : Trace) (c1w fw : Array K) (c2 : C2Data)
    (alphas : List E) (beta : E) (c2com : LeanPcs.Commitment) :
    Ext (backPre (permOf g) trace c1w fw c2 alphas beta c2com) := by
  unfold backPre
  exact ext_bind (ext_sendRoot _) fun _ ↦ ext_bind (ext_send _) fun _ ↦ ext_bind (ext_sampleWideW g 5) fun _ ↦
    ext_bind (ext_sendAll _) fun _ ↦ ext_bind (ext_sampleWideW g 4) fun _ ↦ ext_pure _

end Pi1.Complete.Glue

end

/-- info: 'Pi1.Complete.Glue.ext_frontA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.ext_frontA

/-- info: 'Pi1.Complete.Glue.ext_backPre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.ext_backPre
