module

public import Pi2.Complete.Algebra.Block
public import Pi2.Complete.Algebra.Verify
import Pi2.Bytes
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

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec Spec.Pi2 Pi2.Sound Pi2.Piop
open LeanVM.Semantics (KeccakState)

variable (g : KeccakState → KeccakState)

/-! ## The verifier on the honest stream -/

/-- Scalars' bytes read back in chunks of 24. -/
theorem chunks_scalars (P S : Bytes) : ∀ (L : List E) (n : Nat), n = P.length →
    chunks (P ++ (L.flatMap Spec.Chain.scalarBytes ++ S)) n (List.replicate L.length 24) = L.map Spec.Chain.scalarBytes
  | [], _, _ => rfl
  | a :: L, n, hn => by
    rw [List.length_cons, List.replicate_succ, chunks, List.map_cons, List.flatMap_cons, List.append_assoc]
    congr 1
    · subst hn
      rw [slice_app_right _ _ _ _ rfl (by omega), Nat.add_sub_cancel_left]
      simp [slice, Pi2.Bytes.length_scalarBytes]
    · have := chunks_scalars (P ++ Spec.Chain.scalarBytes a) S L (n + 24) (by simp [hn, Pi2.Bytes.length_scalarBytes])
      simpa [List.append_assoc] using this

/-- **The honest stream's segments with the block fold**: the reads and `W`'s commitment, `Q`'s, the coefficients,
the half row. -/
theorem segs_block (R W Q C B : Bytes) (hR : R.length = 120) (hW : W.length = 40) (hQ : Q.length = 40)
    (hC : C.length = 96) (hB : B.length = 384) :
    segs (R ++ W ++ Q ++ C ++ B) 0 0 blockBlocks = [R ++ W, Q, C, B] := by
  have hl : (R ++ W ++ Q ++ C ++ B).length = 680 := by simp [hR, hW, hQ, hC, hB]
  simp only [blockBlocks, headBlocks, List.cons_append, List.nil_append, segs, List.sum_cons, List.sum_nil,
    List.sum_replicate, hl]
  norm_num
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [slice, List.drop_append, List.take_append, hR, hW, hQ, hC, hB, List.take_of_length_le,
      List.drop_of_length_le]

theorem chainWith_four (st s1 s2 s3 s4 : Bytes) :
    (chainWith (pg g) st [s1, s2, s3, s4] : List Bytes) =
      [rg g (st ++ s1), rg g ((rg g (st ++ s1)).take Spec.Chain.stateBytes ++ s2),
        rg g ((rg g ((rg g (st ++ s1)).take Spec.Chain.stateBytes ++ s2)).take Spec.Chain.stateBytes ++ s3),
        rg g ((rg g ((rg g ((rg g (st ++ s1)).take Spec.Chain.stateBytes ++ s2)).take Spec.Chain.stateBytes ++ s3)).take
          Spec.Chain.stateBytes ++ s4)] := rfl

/-- **The verifier off any four rates on the block fold's stream** (the reads, the commitments, `P`'s four
coefficients `c`, the half row `b`): the block fold's tail at the rates' challenges (`α, γ` the first's). -/
theorem verifyCore_block_honest (spec : VerifierSpec) (publicInput reads : Bytes) (hreads : reads.length = 120)
    (wc qc : Spec.LeanPcs.Commitment) (c b : List E) (hc : c.length = 4) (hb : b.length = 16) (s1 s3 s4 s5 : Bytes) :
    verifyCore .block spec (statementWords publicInput)
        (reads ++ comBytes wc ++ comBytes qc ++ c.flatMap Spec.Chain.scalarBytes ++ b.flatMap Spec.Chain.scalarBytes)
        [s1, s3, s4, s5] =
      blockTail spec (honestHead publicInput reads wc qc (chalOf s1) (Spec.Chain.challengeAt s1 1)
        (chalOf s3)) c (chalOf s4) b.toArray (chalOf s5) := by
  have hC : (c.flatMap Spec.Chain.scalarBytes).length = 96 := by
    simp [Pi2.Bytes.length_scalarBytes, List.length_flatMap, hc]
  have hB : (b.flatMap Spec.Chain.scalarBytes).length = 384 := by
    simp [Pi2.Bytes.length_scalarBytes, List.length_flatMap, hb]
  have hlen : (reads ++ comBytes wc ++ comBytes qc ++ c.flatMap Spec.Chain.scalarBytes ++
      b.flatMap Spec.Chain.scalarBytes).length = 680 := by simp [hreads, comBytes_length, hC, hB]
  have hsl : streamLen .block = 680 := rfl
  simp only [verifyCore, hsl, hlen, ↓reduceIte, coreOf]
  have hcs := chunks_scalars (reads ++ comBytes wc ++ comBytes qc) (b.flatMap Spec.Chain.scalarBytes) c 200
    (by simp [hreads, comBytes_length])
  have hbs := chunks_scalars (reads ++ comBytes wc ++ comBytes qc ++ c.flatMap Spec.Chain.scalarBytes) [] b 296
    (by simp [hreads, comBytes_length, hC])
  rw [hc] at hcs
  rw [hb] at hbs
  simp only [List.append_nil, List.append_assoc] at hcs hbs
  have hres : results
      (reads ++ comBytes wc ++ comBytes qc ++ c.flatMap Spec.Chain.scalarBytes ++ b.flatMap Spec.Chain.scalarBytes)
      0 blockBlocks [s1, s3, s4, s5] =
      [(chunks
          (reads ++ comBytes wc ++ comBytes qc ++ c.flatMap Spec.Chain.scalarBytes ++ b.flatMap Spec.Chain.scalarBytes)
          0 [40, 40, 40, 16, 24], s1),
       (chunks
          (reads ++ comBytes wc ++ comBytes qc ++ c.flatMap Spec.Chain.scalarBytes ++ b.flatMap Spec.Chain.scalarBytes)
          160 [16, 24], s3),
       (c.map Spec.Chain.scalarBytes, s4),
       (b.map Spec.Chain.scalarBytes, s5)] := by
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
    simp only [coreBlock, viewBlock, List.map_cons, List.map_nil, Pi2.Bytes.scalarOfBytes_scalarBytes,
      Option.bind_some, honestHead]

/-- **The verifier on the honest stream with the block fold**: the chain of the prover's states, the reads back, the
deployed tail. -/
theorem verifyWith_honest_block (inst : Instance) (hr : inst.spec.reads = [.hash, .hash, .hash])
    (hf : inst.spec.fold = .block) (hl : inst.spec.logRow = 5) (claim reads : Bytes) (hreads : reads.length = 120)
    (wc qc : Spec.LeanPcs.Commitment) (c b : List E) (hc : c.length = 4) (hb : b.length = 16) :
    Id.run (inst.verifyWith (pg g) claim
        (reads ++ comBytes wc ++ comBytes qc ++ c.flatMap Spec.Chain.scalarBytes ++ b.flatMap Spec.Chain.scalarBytes)) =
      match publicInputOf claim with
      | none => none
      | some publicInput =>
        let st1 := kg g (kg g (Fold.block.name ++ inst.iv ++ claim) ++ (reads ++ comBytes wc))
        let r1 := rg g (kg g (Fold.block.name ++ inst.iv ++ claim) ++ (reads ++ comBytes wc))
        let st3 := kg g (st1 ++ comBytes qc)
        let st4 := kg g (st3 ++ c.flatMap Spec.Chain.scalarBytes)
        let st5 := kg g (st4 ++ b.flatMap Spec.Chain.scalarBytes)
        blockTail inst.spec
          (honestHead publicInput reads wc qc (Spec.Chain.challengeOf st1) (Spec.Chain.challengeAt r1 1)
            (Spec.Chain.challengeOf st3)) c (Spec.Chain.challengeOf st4) b.toArray (Spec.Chain.challengeOf st5) := by
  have hC : (c.flatMap Spec.Chain.scalarBytes).length = 96 := by
    simp [Pi2.Bytes.length_scalarBytes, List.length_flatMap, hc]
  have hB : (b.flatMap Spec.Chain.scalarBytes).length = 384 := by
    simp [Pi2.Bytes.length_scalarBytes, List.length_flatMap, hb]
  rw [verifyWith_eq (pg g) inst .block hr hf hl]
  cases publicInputOf claim with
  | none => rfl
  | some publicInput =>
    simp only [blocksOf]
    rw [segs_block _ _ _ _ _ hreads (comBytes_length _) (comBytes_length _) hC hB]
    simp only [Base.id_bind, id_map, Id.run, chainWith_four]
    exact verifyCore_block_honest inst.spec publicInput reads hreads wc qc c b hc hb _ _ _ _

end Pi2.Complete.Alg

end
