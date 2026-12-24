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

/-! ## The verifier on the honest stream -/

/-- Scalars' bytes read back in chunks of 24. -/
theorem chunks_scalars (P S : Bytes) : ∀ (L : List E) (n : Nat), n = P.length →
    chunks (P ++ (L.flatMap Pi1.scalarBytes ++ S)) n (List.replicate L.length 24) = L.map Pi1.scalarBytes
  | [], _, _ => rfl
  | a :: L, n, hn => by
    rw [List.length_cons, List.replicate_succ, chunks, List.map_cons, List.flatMap_cons, List.append_assoc]
    congr 1
    · subst hn
      rw [slice_app_right _ _ _ _ rfl (by omega), Nat.add_sub_cancel_left]
      simp [slice, scalarBytes_length]
    · have := chunks_scalars (P ++ Pi1.scalarBytes a) S L (n + 24) (by simp [hn, scalarBytes_length])
      simpa [List.append_assoc] using this

/-- **The honest stream's segments with the block fold**: the reads and `W`'s commitment, nothing, `Q`'s, the
coefficients, the half row. -/
theorem segs_block (R W Q C B : Bytes) (hR : R.length = 120) (hW : W.length = 64) (hQ : Q.length = 64)
    (hC : C.length = 96) (hB : B.length = 384) :
    segs (R ++ W ++ Q ++ C ++ B) 0 0 blockBlocks = [R ++ W, [], Q, C, B] := by
  have hl : (R ++ W ++ Q ++ C ++ B).length = 728 := by simp [hR, hW, hQ, hC, hB]
  simp only [blockBlocks, headBlocks, List.cons_append, List.nil_append, segs, List.sum_cons, List.sum_nil,
    List.sum_replicate, hl]
  norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [slice, List.drop_append, List.take_append, hR, hW, hQ, hC, hB, List.take_of_length_le,
      List.drop_of_length_le]

theorem chainWith_five (st s1 s2 s3 s4 s5 : Bytes) :
    (chainWith (pg g) st [s1, s2, s3, s4, s5] : List Bytes) =
      [kg g (st ++ s1), kg g (kg g (st ++ s1) ++ s2), kg g (kg g (kg g (st ++ s1) ++ s2) ++ s3),
        kg g (kg g (kg g (kg g (st ++ s1) ++ s2) ++ s3) ++ s4),
        kg g (kg g (kg g (kg g (kg g (st ++ s1) ++ s2) ++ s3) ++ s4) ++ s5)] := rfl

set_option maxHeartbeats 1000000 in
/-- **The verifier on the honest stream with the block fold**: the chain of the prover's states, the reads back, the
deployed tail. -/
theorem verifyWith_honest_block (inst : Instance) (hr : inst.spec.reads = [.hash, .hash, .hash])
    (hf : inst.spec.fold = .block) (hl : inst.spec.logRow = 5) (claim reads : Bytes) (hreads : reads.length = 120)
    (wc qc : LeanPcs.Commitment) (c b : List E) (hc : c.length = 4) (hb : b.length = 16) :
    Id.run (inst.verifyWith (pg g) claim
        (reads ++ comBytes wc ++ comBytes qc ++ c.flatMap Pi1.scalarBytes ++ b.flatMap Pi1.scalarBytes)) =
      match publicInputOf claim with
      | none => none
      | some publicInput =>
        let st1 := kg g (kg g (Fold.block.name ++ inst.iv ++ claim) ++ (reads ++ comBytes wc))
        let st2 := kg g (st1 ++ [])
        let st3 := kg g (st2 ++ comBytes qc)
        let st4 := kg g (st3 ++ c.flatMap Pi1.scalarBytes)
        let st5 := kg g (st4 ++ b.flatMap Pi1.scalarBytes)
        blockTail inst.spec (honestHead publicInput reads wc qc (Pi1.challengeOf st1) (Pi1.challengeOf st2)
          (Pi1.challengeOf st3)) c (Pi1.challengeOf st4) b.toArray (Pi1.challengeOf st5) := by
  have hC : (c.flatMap Pi1.scalarBytes).length = 96 := by simp [scalarBytes_length, List.length_flatMap, hc]
  have hB : (b.flatMap Pi1.scalarBytes).length = 384 := by simp [scalarBytes_length, List.length_flatMap, hb]
  rw [verifyWith_eq (pg g) inst .block hr hf hl]
  cases publicInputOf claim with
  | none => rfl
  | some publicInput =>
    simp only [blocksOf]
    rw [segs_block _ _ _ _ _ hreads (comBytes_length _) (comBytes_length _) hC hB]
    have hlen : (reads ++ comBytes wc ++ comBytes qc ++ c.flatMap Pi1.scalarBytes ++
        b.flatMap Pi1.scalarBytes).length = 728 := by simp [hreads, comBytes_length, hC, hB]
    have hsl : streamLen .block = 728 := rfl
    simp only [id_bind, id_map, Id.run, chainWith_five, verifyCore, hsl, hlen, ↓reduceIte, coreOf]
    have hcs := chunks_scalars (reads ++ comBytes wc ++ comBytes qc) (b.flatMap Pi1.scalarBytes) c 248
      (by simp [hreads, comBytes_length])
    have hbs := chunks_scalars (reads ++ comBytes wc ++ comBytes qc ++ c.flatMap Pi1.scalarBytes) [] b 344
      (by simp [hreads, comBytes_length, hC])
    rw [hc] at hcs
    rw [hb] at hbs
    simp only [List.append_nil, List.append_assoc] at hcs hbs
    have hres : results (reads ++ comBytes wc ++ comBytes qc ++ c.flatMap Pi1.scalarBytes ++ b.flatMap Pi1.scalarBytes)
        0 blockBlocks
        [kg g (kg g (Fold.block.name ++ inst.iv ++ claim) ++ (reads ++ comBytes wc)),
          kg g (kg g (kg g (Fold.block.name ++ inst.iv ++ claim) ++ (reads ++ comBytes wc)) ++ []),
          kg g (kg g (kg g (kg g (Fold.block.name ++ inst.iv ++ claim) ++ (reads ++ comBytes wc)) ++ []) ++ comBytes qc),
          kg g (kg g (kg g (kg g (kg g (Fold.block.name ++ inst.iv ++ claim) ++ (reads ++ comBytes wc)) ++ []) ++
            comBytes qc) ++ c.flatMap Pi1.scalarBytes),
          kg g (kg g (kg g (kg g (kg g (kg g (Fold.block.name ++ inst.iv ++ claim) ++ (reads ++ comBytes wc)) ++ []) ++
            comBytes qc) ++ c.flatMap Pi1.scalarBytes) ++ b.flatMap Pi1.scalarBytes)] =
        [(chunks (reads ++ comBytes wc ++ comBytes qc ++ c.flatMap Pi1.scalarBytes ++ b.flatMap Pi1.scalarBytes) 0
            [40, 40, 40, 16, 24, 24],
          Pi1.challengeOf (kg g (kg g (Fold.block.name ++ inst.iv ++ claim) ++ (reads ++ comBytes wc)))),
         ([], Pi1.challengeOf (kg g (kg g (kg g (Fold.block.name ++ inst.iv ++ claim) ++ (reads ++ comBytes wc)) ++ []))),
         (chunks (reads ++ comBytes wc ++ comBytes qc ++ c.flatMap Pi1.scalarBytes ++ b.flatMap Pi1.scalarBytes) 184
            [16, 24, 24],
          Pi1.challengeOf (kg g (kg g (kg g (kg g (Fold.block.name ++ inst.iv ++ claim) ++ (reads ++ comBytes wc)) ++
            []) ++ comBytes qc))),
         (c.map Pi1.scalarBytes, Pi1.challengeOf (kg g (kg g (kg g (kg g (kg g (Fold.block.name ++ inst.iv ++ claim) ++
            (reads ++ comBytes wc)) ++ []) ++ comBytes qc) ++ c.flatMap Pi1.scalarBytes))),
         (b.map Pi1.scalarBytes, Pi1.challengeOf (kg g (kg g (kg g (kg g (kg g (kg g (Fold.block.name ++ inst.iv ++
            claim) ++ (reads ++ comBytes wc)) ++ []) ++ comBytes qc) ++ c.flatMap Pi1.scalarBytes) ++
            b.flatMap Pi1.scalarBytes)))] := by
      simp only [results, blockBlocks, headBlocks, List.cons_append, List.nil_append, List.headD_cons, List.tail_cons,
        List.sum_cons, List.sum_nil, List.sum_replicate, chunks]
      norm_num
      simp only [List.append_assoc] at *
      exact ⟨hcs, hbs⟩
    rw [show blocksOf Fold.block = blockBlocks from rfl]
    erw [hres]
    simp only [List.append_assoc]
    rw [chunks_head _ _ _ _ hreads, chunks_mid _ _ _ _ hreads (comBytes_length _)]
    match c, hc, b, hb with
    | [c0, c1, c2, c3], _, [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], _ =>
      simp only [coreBlock, viewBlock, List.map_cons, List.map_nil, scalarOfBytes_scalarBytes, Option.bind_some,
        honestHead]
      rfl

end Pi2.Complete.Alg

/-- info: 'Pi2.Complete.Alg.streamWith_eq_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Complete.Alg.streamWith_eq_block

/-- info: 'Pi2.Complete.Alg.verifyWith_honest_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Complete.Alg.verifyWith_honest_block

end
