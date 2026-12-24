-- New here: what the staged run needs of the transcribed phases, proved.
module

public import Pi1.Complete.Phase.Front
public import Pi1.Complete.TraceShape
public import Pi1.Complete.Openings

/-!
# The phases' facts

**`phaseFacts`**: `PhaseFacts (2^11) (2^12) 2 (2^31)` at the transcribed phases: the trace in scope
(`traceOf_shape`, `traceOf_publicInput`), the claims' order (`back_order`), `C2`'s shape (`front_c2Valid`), the
writer's calls before `C2`'s commitment (`wcost_front`: at most `44` Keccak-256s of at most `3,816` bytes) and
after it (`wcost_back`: at most `29` of at most `12,280` bytes and the verifier's prefix's `2^8`), the seed's two.
So **`openingBounds`**: each opening is refused at most with leanPCS's completeness bound at `2^33` more calls.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Security.Pi1
open PcsUse (Always always_bind always_pure)
open Pi1.Sound.Link (Calls calls_mono calls_bind calls_bind_always keccak256With_calls length_keccak256With)

/-- **The placed trace has a public input of 32 bytes.** -/
theorem traceOf_publicInput {shape : Shape} {program : Spec.KeccakVm.Program} {publicInput : Bytes}
    {witness : Spec.KeccakVm.Witness} {trace : Trace} (h : traceOf shape program publicInput witness = some trace) :
    publicInput.length = 32 := by
  unfold traceOf at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, hg, -⟩ := h
  unfold guard at hg
  split at hg
  · rename_i hp
    exact hp.2.2.2.2.2
  · cases hg

/-- A trace built by `traceOf` satisfies `TraceIn`. -/
theorem traceIn_of_traceOf {shape : Shape} {program : Spec.KeccakVm.Program} {publicInput : Bytes}
    {witness : Spec.KeccakVm.Witness} {trace : Trace} (h : traceOf shape program publicInput witness = some trace) :
    TraceIn shape publicInput trace :=
  let ⟨h1, h2, h3⟩ := traceOf_shape h
  ⟨h1, h2, h3, traceOf_publicInput h⟩

theorem blocks_le (a b : Nat) (h : a ≤ b) : blocks a ≤ b / 136 + 1 := by
  have := blocks_mono h
  unfold blocks LeanPcs.VCalls.blocks at *
  omega

set_option maxRecDepth 10000 in
/-- **The writer's calls before `C2`'s commitment**: at most `2^11`. -/
theorem frontCost_holds (shape : Shape) (hs : shape ∈ shapes) (program : Spec.KeccakVm.Program)
    (publicInput : Bytes) (trace : Trace) (z : Array K) (c1 : LeanPcs.Commitment) (seed : Bytes)
    (ht : TraceIn shape publicInput trace) (hseed : seed.length = 32) :
    Calls ((front Rpm.queryPermutation shape program trace z c1).run (KeccakChannel.writer seed)) (2 ^ 11) ∧
      Always ((front Rpm.queryPermutation shape program trace z c1).run (KeccakChannel.writer seed))
        fun r ↦ r.2.state.length = 32 ∧ r.2.cursor - r.2.absorbed ≤ 2 ^ 12 := by
  have hrows : trace.shape.tableRows.length = 6 := by
    have h := congrArg List.length ht.2.2.1
    simp only [Shape.heights, List.length_map] at h
    rw [h]
    simpa [Shape.heights] using heights_length shape hs
  have hh := heights_sha3_le shape hs
  obtain ⟨h1, h2⟩ := wcost_front shape program trace z c1 hrows (KeccakChannel.writer seed) 0 hseed
    (by simp [pending, KeccakChannel.writer, KeccakChannel.start])
  refine ⟨calls_mono h1 ?_, PcsUse.Always.mono (fun r hr ↦ ⟨hr.1, ?_⟩) h2⟩
  · have hb := blocks_le (32 + 0 + (24 + 64 + (48 * (keccakR1csLogSize + shape.heights.getD KeccakVm.opSha3 0) +
      2160))) 3816 (by unfold keccakR1csLogSize; omega)
    have := Nat.mul_le_mul (show 1 + (keccakR1csLogSize + shape.heights.getD KeccakVm.opSha3 0 + 11) ≤ 44 by
      unfold keccakR1csLogSize; omega) hb
    omega
  · have := hr.2
    unfold pending at this
    unfold keccakR1csLogSize at this
    omega

set_option maxRecDepth 10000 in
/-- **The writer's calls after `C2`'s commitment**: at most `2^12`. -/
theorem backCost_holds (shape : Shape) (hs : shape ∈ shapes) (seed publicInput : Bytes) (trace : Trace)
    (c1w fw : Array K) (c2 : C2Data) (alphas : List E) (beta : E) (c2com : LeanPcs.Commitment) (ch : KeccakChannel)
    (hseed : seed.length = 32) (hst : ch.state.length = 32) (hp : ch.cursor - ch.absorbed ≤ 2 ^ 12) :
    Calls ((back Rpm.queryPermutation shape seed publicInput trace c1w fw c2 alphas beta c2com).run ch) (2 ^ 12) := by
  have hv : Pi1.Sound.Code.batchVars shape ≤ 27 := by
    simp only [Security.Pi1.shapes, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rw [Pi1.Sound.Link.batchVars_reference]
    · rw [Pi1.Sound.Link.batchVars_bench8]; omega
  have h1 := (wcost_back shape hs seed publicInput hseed trace c1w fw c2 alphas beta c2com ch (2 ^ 12) hst hp).1
  refine calls_mono h1 ?_
  have hb := blocks_le (32 + 2 ^ 12 + (192 * Pi1.Sound.Code.batchVars shape + 2968)) 12280 (by omega)
  have := Nat.mul_le_mul (show Pi1.Sound.Code.batchVars shape + 2 ≤ 29 by omega) hb
  omega

/-- **The seed's calls**: two Keccak-256s of at most `131` bytes. -/
theorem seedCost_holds (shape : Shape) (hs : shape ∈ shapes) (programIv publicInput : Bytes) (f : LeanPcs.Commitment)
    (hiv : programIv.length = 32) (hpi : publicInput.length = 32) :
    Calls (seedOf Rpm.queryPermutation shape programIv publicInput f) 2 := by
  unfold seedOf contractIvWith seedWith
  refine calls_bind_always (a := 1) (b := 1) (calls_mono (keccak256With_calls _) ?_) (length_keccak256With _)
    fun iv hiv' ↦ calls_mono (keccak256With_calls _) ?_
  · simp only [List.length_append, hiv, Pi1.Sound.Link.length_commitment_bytes, shapeBytes, List.length_map,
      List.length_cons, List.length_nil, heights_length shape hs]
    decide
  · simp only [List.length_append, hiv', hpi]
    decide

/-- **What the staged run needs of the transcribed phases.** -/
theorem phaseFacts : PhaseFacts (2 ^ 11) (2 ^ 12) 2 (2 ^ 31) where
  traceShape _ _ _ _ _ h := c1Shape_traceOf h
  traceIn _ _ _ _ _ h := traceIn_of_traceOf h
  order shape seed publicInput trace c1w fw c2 alphas beta c2com ch :=
    back_order shape seed publicInput trace c1w fw c2 alphas beta c2com ch
  c2Valid shape hs program publicInput trace z c1 ch ht := front_c2Valid shape hs program publicInput trace z c1 ch ht
  frontCost shape hs program publicInput trace z c1 seed ht hseed :=
    (frontCost_holds shape hs program publicInput trace z c1 seed ht hseed).1
  frontPost shape hs program publicInput trace z c1 seed ht hseed :=
    (frontCost_holds shape hs program publicInput trace z c1 seed ht hseed).2
  backCost shape hs seed publicInput trace c1w fw c2 alphas beta c2com ch hseed hst hp :=
    backCost_holds shape hs seed publicInput trace c1w fw c2 alphas beta c2com ch hseed hst hp
  seedCost shape hs programIv publicInput f hiv hpi := seedCost_holds shape hs programIv publicInput f hiv hpi

/-- **The honest run's calls before an opening**: at most `2^33`. -/
theorem proverCalls_le : proverCalls (2 ^ 11) (2 ^ 12) 2 (2 ^ 31) ≤ 2 ^ 33 := by
  unfold proverCalls
  norm_num

/-- **Each opening is refused at most with leanPCS's completeness bound** at the adversary's calls and the honest
run's. -/
theorem openingBounds : OpeningBounds (proverCalls (2 ^ 11) (2 ^ 12) 2 (2 ^ 31)) :=
  openingBounds_of phaseFacts (by norm_num)

end Pi1.Complete

end

/-- info: 'Pi1.Complete.phaseFacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.phaseFacts

/-- info: 'Pi1.Complete.openingBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.openingBounds
