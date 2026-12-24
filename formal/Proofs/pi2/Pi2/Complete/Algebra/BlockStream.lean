module

public import Pi2.Complete.Algebra.Block
public import Pi2.Complete.Algebra.Verify

/-!
# π2's algebra on the block fold: the honest stream and its reduction

The honest stream with the block fold (`streamBlockOf`, `streamWith_eq_block`): the reads, `W`'s and `Q`'s
commitments, `P`'s four coefficients, the half row at `x`. The verifier on it (`verifyWith_honest_block`): the
prover's chain of states, the reads back, then the deployed tail (`Pi2.Piop.blockTail`) at the honest coefficients,
`x`, the half row and `ρ`.
-/

@[expose] public section

namespace Pi2.Complete.Alg

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier Spec Spec.Pi2 Pi2.Sound Pi2.Piop

variable (g : KeccakState → KeccakState)

/-- The block stage's inputs at `α, γ, t`. -/
def blockInputsOf (inst : Instance) (claim reads : Bytes) (α γ t : E) : BlockInputs :=
  ⟨inst.spec, publicScalars inst.spec claim reads, α, γ, t⟩

/-- `P`'s coefficients' bytes. -/
def coefBytes (x : FoldInputs) (y : BlockInputs) : Bytes := (blockCoefficients x y).flatMap Pi1.scalarBytes

/-- The half row's bytes at `μ`. -/
def halfBytes (x : FoldInputs) (y : BlockInputs) (μ : E) : Bytes := (blockHalf x y μ).toList.flatMap Pi1.scalarBytes

/-- **The honest stream in closed form** (the block fold). -/
def streamBlockOf (inst : Instance) (claim reads : Bytes) (w : Array K) :
    Option (Bytes × LeanPcs.Prover.Committed inst.circuit.witnessShape ×
      LeanPcs.Prover.Committed ⟨(stackVars inst.circuit.logN).2.1, Frame.logInvRate⟩) :=
  let c := inst.circuit
  let seed := kg g (inst.spec.fold.name ++ inst.iv ++ claim)
  match Id.run (LeanPcs.Prover.commit (pg g) c.witnessShape (stackOf c.witnessShape.n (wWordsOf c w))) with
  | none => none
  | some wCom =>
    let st1 := kg g (seed ++ (reads ++ comBytes wCom.commitment))
    let st2 := kg g (st1 ++ [])
    match Id.run (LeanPcs.Prover.commit (pg g) ⟨(stackVars c.logN).2.1, Frame.logInvRate⟩
        (stackOf _ (qWordsOf c w (Pi1.challengeOf st1) (Pi1.challengeOf st2)))) with
    | none => none
    | some qCom =>
      let st3 := kg g (st2 ++ comBytes qCom.commitment)
      let x := foldInputsOf c w (Pi1.challengeOf st3)
      let y := blockInputsOf inst claim reads (Pi1.challengeOf st1) (Pi1.challengeOf st2) (Pi1.challengeOf st3)
      let st4 := kg g (st3 ++ coefBytes x y)
      some (reads ++ comBytes wCom.commitment ++ comBytes qCom.commitment ++ coefBytes x y ++
        halfBytes x y (Pi1.challengeOf st4), wCom, qCom)

set_option linter.unusedSimpArgs false in
/-- **The honest stream at a permutation**, the block fold: `streamBlockOf`. -/
theorem streamWith_eq_block (inst : Instance) (hf : inst.spec.fold = .block) (claim reads : Bytes) (w : Array K) :
    Id.run (streamWith (pg g) inst claim reads w) = streamBlockOf g inst claim reads w := by
  have hf' : (VerifierSpec.of inst.circuit).fold = .block := hf
  unfold streamWith streamBlockOf
  have hr : ∀ (α : Type) (x : ChanM Id α) (c : Chan), OptionT.run (StateT.run x c) = runC x c := fun _ _ _ ↦ rfl
  simp only [hr, runC_bind, runC_send, runC_liftChan, pure_bind, bind_map_left, Id.run, wWordsOf, id_bind,
    id_map, id_pure, Chan.init, runC_failure, Option.map_none, runC_sample, List.nil_append, zero_add,
    slice_same, ← List.length_append, slice_zero_length, slice_append_right, List.append_nil, qWordsOf, hCOf, qCOf,
    gammasAt, kg, comBytes, Instance.spec, hf', foldStage, blockStage]
  rcases hW : LeanPcs.Prover.commit (pg g) inst.circuit.witnessShape (stackOf inst.circuit.witnessShape.n
    (subsetSums inst.circuit.logN (Membership.coefficients inst.circuit.logN 0
      (Membership.padTo w (2 ^ inst.circuit.logN))))) with _ | wCom
  · simp only [runC_failure, id_pure, Option.map_none]
  · simp only [hr, runC_bind, runC_send, runC_liftChan, pure_bind, bind_map_left, Id.run, id_bind,
      id_map, id_pure, runC_failure, Option.map_none, runC_sample, List.nil_append, zero_add,
      slice_same, ← List.length_append, slice_zero_length, slice_append_right, List.append_nil]
    split
    next qCom hQ =>
      simp only [hQ, hr, runC_bind, runC_send, runC_liftChan, pure_bind, bind_map_left, Id.run, id_bind,
        id_map, id_pure, runC_failure, Option.map_none, runC_sample, List.nil_append, zero_add,
        slice_same, ← List.length_append, slice_zero_length, slice_append_right, List.append_nil,
        runC_forIn_send, runC_pure, foldInputsOf, coefBytes, halfBytes, blockInputsOf, wWordsOf, Option.map_some,
        slice_append_right']
      simp only [List.append_assoc]
      rfl
    next hQ =>
      simp only [runC_failure, id_pure, Option.map_none]
      split
      · rfl
      · rename_i q hq
        exact absurd hq (hQ q)

end Pi2.Complete.Alg

/-- info: 'Pi2.Complete.Alg.streamWith_eq_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Complete.Alg.streamWith_eq_block

end
