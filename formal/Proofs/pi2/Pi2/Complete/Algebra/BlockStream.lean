module

public import Pi2.Complete.Algebra.Block
public import Pi2.Complete.Algebra.Verify
import Pi1.Complete.Sync
import Base.Facts

/-!
# π2's algebra on the block fold: the verifier on the honest stream

The honest stream with the block fold (`Pi2.Complete.Alg.streamOf`, its tail `foldTail_block`): the reads, `W`'s and
`Q`'s commitments, `P`'s four coefficients, the half row at `x`. The verifier on it (`verifyWith_honest_block`): the
prover's chain of states, the reads back, then the deployed tail (`Pi2.Piop.blockTail`) at the honest coefficients,
`x`, the half row and `ρ`.
-/

@[expose] public section

namespace Pi2.Complete.Alg

open Spec.Field Spec.Keccak Spec Spec.Pi2 Pi2.Sound Pi2.Piop

variable (g : KeccakState → KeccakState)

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
      simp [slice, Pi1.Bytes.length_scalarBytes]
    · have := chunks_scalars (P ++ Pi1.scalarBytes a) S L (n + 24) (by simp [hn, Pi1.Bytes.length_scalarBytes])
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

/-- **The verifier off any five states on the block fold's stream** (the reads, the commitments, `P`'s four
coefficients `c`, the half row `b`): the block fold's tail at the states' challenges. -/
theorem verifyCore_block_honest (spec : VerifierSpec) (publicInput reads : Bytes) (hreads : reads.length = 120)
    (wc qc : Spec.LeanPcs.Commitment) (c b : List E) (hc : c.length = 4) (hb : b.length = 16) (s1 s2 s3 s4 s5 : Bytes) :
    verifyCore .block spec (statementWords publicInput)
        (reads ++ comBytes wc ++ comBytes qc ++ c.flatMap Pi1.scalarBytes ++ b.flatMap Pi1.scalarBytes)
        [s1, s2, s3, s4, s5] =
      blockTail spec (honestHead publicInput reads wc qc (Pi1.challengeOf s1) (Pi1.challengeOf s2)
        (Pi1.challengeOf s3)) c (Pi1.challengeOf s4) b.toArray (Pi1.challengeOf s5) := by
  have hC : (c.flatMap Pi1.scalarBytes).length = 96 := by simp [Pi1.Bytes.length_scalarBytes, List.length_flatMap, hc]
  have hB : (b.flatMap Pi1.scalarBytes).length = 384 := by simp [Pi1.Bytes.length_scalarBytes, List.length_flatMap, hb]
  have hlen : (reads ++ comBytes wc ++ comBytes qc ++ c.flatMap Pi1.scalarBytes ++
      b.flatMap Pi1.scalarBytes).length = 728 := by simp [hreads, comBytes_length, hC, hB]
  have hsl : streamLen .block = 728 := rfl
  simp only [verifyCore, hsl, hlen, ↓reduceIte, coreOf]
  have hcs := chunks_scalars (reads ++ comBytes wc ++ comBytes qc) (b.flatMap Pi1.scalarBytes) c 248
    (by simp [hreads, comBytes_length])
  have hbs := chunks_scalars (reads ++ comBytes wc ++ comBytes qc ++ c.flatMap Pi1.scalarBytes) [] b 344
    (by simp [hreads, comBytes_length, hC])
  rw [hc] at hcs
  rw [hb] at hbs
  simp only [List.append_nil, List.append_assoc] at hcs hbs
  have hres : results (reads ++ comBytes wc ++ comBytes qc ++ c.flatMap Pi1.scalarBytes ++ b.flatMap Pi1.scalarBytes)
      0 blockBlocks [s1, s2, s3, s4, s5] =
      [(chunks (reads ++ comBytes wc ++ comBytes qc ++ c.flatMap Pi1.scalarBytes ++ b.flatMap Pi1.scalarBytes) 0
          [40, 40, 40, 16, 24, 24], Pi1.challengeOf s1),
       ([], Pi1.challengeOf s2),
       (chunks (reads ++ comBytes wc ++ comBytes qc ++ c.flatMap Pi1.scalarBytes ++ b.flatMap Pi1.scalarBytes) 184
          [16, 24, 24], Pi1.challengeOf s3),
       (c.map Pi1.scalarBytes, Pi1.challengeOf s4),
       (b.map Pi1.scalarBytes, Pi1.challengeOf s5)] := by
    simp only [results, blockBlocks, headBlocks, List.cons_append, List.nil_append, List.headD_cons, List.tail_cons,
      List.sum_cons, List.sum_nil, List.sum_replicate, chunks]
    norm_num
    simp only [List.append_assoc] at *
    exact ⟨hcs, hbs⟩
  rw [show blocksOf Fold.block = blockBlocks from rfl]
  rw [hres]
  simp only [List.append_assoc]
  rw [chunks_head _ _ _ _ hreads, chunks_mid _ _ _ _ hreads (comBytes_length _)]
  match c, hc, b, hb with
  | [c0, c1, c2, c3], _, [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], _ =>
    simp only [coreBlock, viewBlock, List.map_cons, List.map_nil, Pi1.Complete.scalarOfBytes_scalarBytes,
      Option.bind_some, honestHead]

/-- **The verifier on the honest stream with the block fold**: the chain of the prover's states, the reads back, the
deployed tail. -/
theorem verifyWith_honest_block (inst : Instance) (hr : inst.spec.reads = [.hash, .hash, .hash])
    (hf : inst.spec.fold = .block) (hl : inst.spec.logRow = 5) (claim reads : Bytes) (hreads : reads.length = 120)
    (wc qc : Spec.LeanPcs.Commitment) (c b : List E) (hc : c.length = 4) (hb : b.length = 16) :
    Id.run (inst.verifyWith (pg g) claim
        (reads ++ comBytes wc ++ comBytes qc ++ c.flatMap Pi1.scalarBytes ++ b.flatMap Pi1.scalarBytes)) =
      match publicInputOf claim with
      | none => none
      | some publicInput =>
        let st1 := kg g (kg g (Fold.block.name ++ inst.iv ++ claim) ++ (reads ++ comBytes wc))
        let r1 := rg g (kg g (Fold.block.name ++ inst.iv ++ claim) ++ (reads ++ comBytes wc))
        let st3 := kg g (st1 ++ comBytes qc)
        let st4 := kg g (st3 ++ c.flatMap Pi1.scalarBytes)
        let st5 := kg g (st4 ++ b.flatMap Pi1.scalarBytes)
        blockTail inst.spec (honestHead publicInput reads wc qc (Pi1.challengeOf st1) (Pi1.challengeAt r1 1)
          (Pi1.challengeOf st3)) c (Pi1.challengeOf st4) b.toArray (Pi1.challengeOf st5) := by
  have hC : (c.flatMap Pi1.scalarBytes).length = 96 := by simp [Pi1.Bytes.length_scalarBytes, List.length_flatMap, hc]
  have hB : (b.flatMap Pi1.scalarBytes).length = 384 := by simp [Pi1.Bytes.length_scalarBytes, List.length_flatMap, hb]
  rw [verifyWith_eq (pg g) inst .block hr hf hl]
  cases publicInputOf claim with
  | none => rfl
  | some publicInput =>
    simp only [blocksOf]
    rw [segs_block _ _ _ _ _ hreads (comBytes_length _) (comBytes_length _) hC hB]
    simp only [Base.id_bind, id_map, Id.run, chainWith_five]
    exact verifyCore_block_honest inst.spec publicInput reads hreads wc qc c b hc hb _ _ _ _ _

end Pi2.Complete.Alg

end
