-- New here: the honest bus draw is one call of the permutation, on the block of a 128-byte message.
module

public import Pi1.Complete.Bad.Bus.Coll
public import Pi1.Complete.Glue.Prefix.Run
public import Pi1.Sound.Link.Trace

/-!
# The honest bus draw

At a function `g`, the honest run's bus draw (`busAt`) hashes, by the chain's sponge with its whole rate kept, the
seed, the six row counts, `C1`'s root and its out-of-domain answer (`busMsg`, `40 + 24 + 40 + 24 = 128` bytes): one
call of `g`, on the block of that message (`blockOf`), and the four challenges are read off its output (**`busAt_eq`**).
The message's bytes `64 … 104` are `C1`'s root (`busRoot_busMsg`).
-/

@[expose] public section

namespace Pi1.Complete.Bad

open LeanPcs Spec.Keccak Spec.Field LeanPcs.Protocol
open Spec Spec.Pi1 Spec.Pi1.Prover Pi1.Complete.Glue

/-- **The bus draw's message**: the seed, the row counts, `C1`'s root and out-of-domain answer. -/
def busMsg (seed : Bytes) (trace : Trace) (c1 : Spec.LeanPcs.Commitment) : Bytes :=
  seed ++ countsBytes trace.shape.tableRows ++ Spec.LeanPcs.digestBytes c1.root ++ scalarBytes c1.oodValue

/-- What the writer's channel hashes at its first draw: the seed and every byte written. -/
theorem absorbing_writes (seed a b c : Bytes) :
    (((KeccakChannel.writer seed).write a).write b |>.write c).absorbing = seed ++ (a ++ b ++ c) := by
  simp [KeccakChannel.absorbing, KeccakChannel.write, KeccakChannel.writer, KeccakChannel.start,
    List.append_assoc]
  omega

/-- The row counts' bytes: four a count. -/
theorem length_countsBytes (vs : List Nat) : (countsBytes vs).length = 4 * vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [countsBytes, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rw [ih]
    simp [Pi1.Complete.integerBytes]
    ring

/-- **The bus draw's message has `128` bytes**, given a seed of `40` and six row counts. -/
theorem length_busMsg {seed : Bytes} (hs : seed.length = stateBytes) {trace : Trace}
    (hr : trace.shape.tableRows.length = 6)
    (c1 : Spec.LeanPcs.Commitment) : (busMsg seed trace c1).length = 128 := by
  simp only [busMsg, List.length_append, hs, stateBytes, length_countsBytes, hr, Pi1.Bytes.length_digestBytes,
      Pi1.Bytes.length_scalarBytes]

/-- **The seed at a function is a state of `40` bytes.** -/
theorem seedOf_length_id (g : KeccakState → KeccakState) (shape : Spec.Pi1.Shape) (programIv publicInput : Bytes)
    (f : Spec.LeanPcs.Commitment) :
    (Id.run (seedOf (m := Id) (fun x ↦ pure (g x)) shape programIv publicInput f)).length = stateBytes := by
  unfold seedOf seedWith
  simp only [Id.run_bind]
  show (List.take _ (Spec.rateBytes _)).length = _
  rw [List.length_take, PcsUse.length_rateBytes]
  rfl

/-- **The honest bus draw at `g`**: the trace and four challenges, those of the output of `g` on the block of the bus
message. -/
theorem busAt_eq {g : KeccakState → KeccakState} {deployment : Security.Pi1.Deployment}
    {choice : Security.Pi1.CompletenessChoice}
    {trace : Trace} {bus : List E} (h : busAt g deployment choice = some (trace, bus))
    (hr : trace.shape.tableRows.length = 6) :
    ∃ c1 f seed, startAt g deployment choice trace = some (c1, f, seed) ∧ seed.length = stateBytes ∧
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
    have hseed : seed.length = stateBytes := by
      unfold startAt at hs
      split at hs
      · simp only [Option.some.injEq, Prod.mk.injEq] at hs
        rw [← hs.2.2]
        exact seedOf_length_id g _ _ _ _
      · cases hs
    refine ⟨c1, f, seed, rfl, hseed, ?_⟩
    rw [← hb]
    rw [frontA_run]
    simp only [drawW, Id.run, KeccakChannel.sampleWideWith, absorbing_writes]
    have hlen : (seed ++ (countsBytes trace.shape.tableRows ++ Spec.LeanPcs.digestBytes c1.commitment.root ++
        scalarBytes c1.commitment.oodValue)).length < rate := by
      have := length_busMsg hseed hr c1.commitment
      simp only [busMsg, List.append_assoc] at this ⊢
      rw [this]; decide
    simp only [chainRateWith, spongeStateWith_single _ _ hlen]
    simp only [chalsOfState, busMsg, List.append_assoc]
    rfl

end Pi1.Complete.Bad

end
