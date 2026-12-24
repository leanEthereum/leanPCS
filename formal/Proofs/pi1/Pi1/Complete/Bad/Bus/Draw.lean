-- New here: the honest bus draw is one call of the permutation, on the block of a 120-byte message.
module

public import Pi1.Complete.Bad.Bus.Coll
public import Pi1.Complete.Glue.Prefix.Run
public import Pi1.Sound.Link.Trace

/-!
# The honest bus draw

At a function `g`, the honest run's bus draw (`busAt`) hashes, by Keccak-256 with its whole rate kept, the seed, the six
row counts, `C1`'s root and its out-of-domain answer (`busMsg`, `32 + 24 + 40 + 24 = 120` bytes): one call of `g`, on
the block of that message (`blockOf`), and the four challenges are read off its output (**`busAt_eq`**). The message's
bytes `56 … 96` are `C1`'s root (`busRoot_busMsg`).
-/

@[expose] public section

namespace Pi1.Complete.Bad

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open Spec Spec.Pi1 Spec.Pi1.Prover Security.Pi1 LeanPcs Pi1.Complete.Glue

/-- **The bus draw's message**: the seed, the row counts, `C1`'s root and out-of-domain answer. -/
def busMsg (seed : Bytes) (trace : Trace) (c1 : LeanPcs.Commitment) : Bytes :=
  seed ++ countsBytes trace.shape.tableRows ++ LeanPcs.digestBytes c1.root ++ scalarBytes c1.oodValue

/-- What the writer's channel hashes at its first draw: the seed and every byte written. -/
theorem absorbing_writes (seed a b c : Bytes) :
    (((KeccakChannel.writer seed).write a).write b |>.write c).absorbing = seed ++ (a ++ b ++ c) := by
  simp [KeccakChannel.absorbing, KeccakChannel.write, KeccakChannel.writer, KeccakChannel.start,
    List.append_assoc]
  omega

/-- The digest bytes of a root are `40` bytes. -/
theorem length_digestBytes (d : Digest320) : (LeanPcs.digestBytes d).length = 40 := by
  simp [LeanPcs.digestBytes, LeanVM.Protocol.KeccakHash.wordBytes]

/-- A scalar's bytes are `24`. -/
theorem length_scalarBytes' (x : E) : (scalarBytes x).length = 24 := by
  simp [scalarBytes, wordBe]

/-- The row counts' bytes: four a count. -/
theorem length_countsBytes (vs : List Nat) : (countsBytes vs).length = 4 * vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [countsBytes, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rw [ih]
    simp [Pi1.Complete.integerBytes]
    ring

/-- **The bus draw's message has `120` bytes**, given a seed of `32` and six row counts. -/
theorem length_busMsg {seed : Bytes} (hs : seed.length = 32) {trace : Trace} (hr : trace.shape.tableRows.length = 6)
    (c1 : LeanPcs.Commitment) : (busMsg seed trace c1).length = 120 := by
  simp only [busMsg, List.length_append, hs, length_countsBytes, hr, length_digestBytes, length_scalarBytes']

/-- **The seed at a function is a digest of `32` bytes.** -/
theorem seedOf_length_id (g : KeccakState → KeccakState) (shape : Spec.Pi1.Shape) (programIv publicInput : Bytes)
    (f : LeanPcs.Commitment) :
    (Id.run (seedOf (m := Id) (fun x ↦ pure (g x)) shape programIv publicInput f)).length = 32 := by
  unfold seedOf seedWith
  simp only [Id.run_bind]
  rw [Pi1.Sound.Link.keccak256With_eq_take]
  simp [keccak256RateWith]

/-- **The bus draw's writer, run**: the row counts, `C1`'s root and out-of-domain answer written, then the draw of
four (as `frontA_run`). -/
theorem busDrawW_run (g : KeccakState → KeccakState) (trace : Trace) (c1 : LeanPcs.Commitment) (c : KeccakChannel) :
    (busDrawW (m := Id) (fun x ↦ pure (g x)) trace c1).run c =
      drawW g (((c.write (countsBytes trace.shape.tableRows)).write (LeanPcs.digestBytes c1.root)).write
        (scalarBytes c1.oodValue)) 4 := by
  unfold busDrawW
  simp only [StateT.run_bind, forIn_sendInteger_run, sendRoot_run, send_run, sampleWideW_run, pure_bind]
  rfl

/-- **The honest bus draw at `g`**: the trace and four challenges, those of the output of `g` on the block of the bus
message. -/
theorem busAt_eq {g : KeccakState → KeccakState} {deployment : Security.Pi1.Deployment}
    {choice : Security.Pi1.CompletenessChoice}
    {trace : Trace} {bus : List E} (h : busAt g deployment choice = some (trace, bus))
    (hr : trace.shape.tableRows.length = 6) :
    ∃ c1 f seed, startAt g deployment choice trace = some (c1, f, seed) ∧ seed.length = 32 ∧
      bus = chalsOfState 4 (g (blockOf (busMsg seed trace c1.commitment))) := by
  have ht := busAt_trace h
  unfold busAt at h
  rw [ht] at h
  simp only [Option.bind_eq_bind, Option.bind_some] at h
  cases hs : startAt g deployment choice trace with
  | none => simp [hs] at h
  | some s =>
    obtain ⟨c1, f, seed⟩ := s
    simp only [hs, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, hb⟩ := h
    have hseed : seed.length = 32 := by
      unfold startAt at hs
      split at hs
      · simp only [Option.some.injEq, Prod.mk.injEq] at hs
        rw [← hs.2.2]
        exact seedOf_length_id g _ _ _ _
      · cases hs
    refine ⟨c1, f, seed, rfl, hseed, ?_⟩
    rw [← hb]
    rw [busDrawW_run]
    simp only [drawW, Id.run, KeccakChannel.sampleWideWith, absorbing_writes]
    have hlen : (seed ++ (countsBytes trace.shape.tableRows ++ LeanPcs.digestBytes c1.commitment.root ++
        scalarBytes c1.commitment.oodValue)).length < rate := by
      have := length_busMsg hseed hr c1.commitment
      simp only [busMsg, List.append_assoc] at this ⊢
      rw [this]; decide
    simp only [keccak256RateWith, keccakStateWith_single _ _ hlen]
    simp only [chalsOfState, busMsg, List.append_assoc]
    rfl

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.busAt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.busAt_eq
