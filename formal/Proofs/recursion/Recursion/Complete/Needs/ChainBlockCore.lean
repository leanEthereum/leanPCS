module

public import Recursion.Complete.Needs.ChainCore
public import Pi2.Complete.Algebra.BlockFacts

/-!
# π2's verifier off its chain on the block fold's honest stream

`Pi2.Sound.verifyCore .block` on the honest stream (the reads, `W`'s and `Q`'s commitments, `P`'s coefficients and
the half row) and any five states is the block fold's tail at the states' challenges (`verifyCore_block_honest`); on
the honest coefficients and half row (`blockStreamOf`) it refuses only at a degenerate `α`, `t` or `x`
(`verifyCore_block_refused`: `Pi2.Complete.alphaBad`, `Pi2.Complete.Alg.tBadBlock`, `Pi2.Complete.Alg.xBadBlock`).
-/

@[expose] public section

namespace Recursion.Complete

/-- The algebra's commitment bytes. -/
local notation "cB" => Pi2.Complete.Alg.comBytes

open Polynomial Spec Spec.Pi2 LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier
open Pi2.Sound (verifyCore results chunks blocksOf blockBlocks headBlocks streamLen coreOf coreBlock viewBlock)
open Pi2.Complete.Alg (honestHead scalarBytes_length comBytes_length chunks_head chunks_mid chunks_scalars
  scalarOfBytes_scalarBytes coefBytes halfBytes blockInputsOf foldInputsOf tBadBlock xBadBlock blockHead)

/-- **The block fold's honest stream** at `α, γ, t, x`: the reads, the commitments, `P`'s coefficients and the half
row at `x`. -/
def blockStreamOf (inst : Instance) (claim reads : Bytes) (w : Array K) (wc qc : LeanPcs.Commitment) (α γ t μ : E) :
    Bytes :=
  reads ++ cB wc ++ cB qc ++ coefBytes (foldInputsOf inst.circuit w t) (blockInputsOf inst claim reads α γ t) ++
    halfBytes (foldInputsOf inst.circuit w t) (blockInputsOf inst claim reads α γ t) μ

set_option maxHeartbeats 1000000 in
/-- **The verifier off any five states on the block fold's stream**: the block fold's tail at their challenges. -/
theorem verifyCore_block_honest (spec : VerifierSpec) (publicInput reads : Bytes) (hreads : reads.length = 120)
    (wc qc : LeanPcs.Commitment) (c b : List E) (hc : c.length = 4) (hb : b.length = 16) (s1 s2 s3 s4 s5 : Bytes) :
    verifyCore .block spec (statementWords publicInput)
        (reads ++ cB wc ++ cB qc ++ c.flatMap Pi1.scalarBytes ++ b.flatMap Pi1.scalarBytes)
        [s1, s2, s3, s4, s5] =
      Pi2.Piop.blockTail spec (honestHead publicInput reads wc qc (Pi1.challengeOf s1) (Pi1.challengeOf s2)
        (Pi1.challengeOf s3)) c (Pi1.challengeOf s4) b.toArray (Pi1.challengeOf s5) := by
  have hC : (c.flatMap Pi1.scalarBytes).length = 96 := by simp [scalarBytes_length, List.length_flatMap, hc]
  have hB : (b.flatMap Pi1.scalarBytes).length = 384 := by simp [scalarBytes_length, List.length_flatMap, hb]
  have hlen : (reads ++ cB wc ++ cB qc ++ c.flatMap Pi1.scalarBytes ++
      b.flatMap Pi1.scalarBytes).length = 728 := by simp [hreads, comBytes_length, hC, hB]
  have hsl : streamLen .block = 728 := rfl
  simp only [verifyCore, hsl, hlen, ↓reduceIte, coreOf]
  have hcs := chunks_scalars (reads ++ cB wc ++ cB qc) (b.flatMap Pi1.scalarBytes) c 248
    (by simp [hreads, comBytes_length])
  have hbs := chunks_scalars (reads ++ cB wc ++ cB qc ++ c.flatMap Pi1.scalarBytes) [] b 344
    (by simp [hreads, comBytes_length, hC])
  rw [hc] at hcs
  rw [hb] at hbs
  simp only [List.append_nil, List.append_assoc] at hcs hbs
  have hres : results (reads ++ cB wc ++ cB qc ++ c.flatMap Pi1.scalarBytes ++ b.flatMap Pi1.scalarBytes)
      0 blockBlocks [s1, s2, s3, s4, s5] =
      [(chunks (reads ++ cB wc ++ cB qc ++ c.flatMap Pi1.scalarBytes ++ b.flatMap Pi1.scalarBytes) 0
          [40, 40, 40, 16, 24, 24], Pi1.challengeOf s1),
       ([], Pi1.challengeOf s2),
       (chunks (reads ++ cB wc ++ cB qc ++ c.flatMap Pi1.scalarBytes ++ b.flatMap Pi1.scalarBytes) 184
          [16, 24, 24], Pi1.challengeOf s3),
       (c.map Pi1.scalarBytes, Pi1.challengeOf s4),
       (b.map Pi1.scalarBytes, Pi1.challengeOf s5)] := by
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

/-- **The block fold's honest stream refused off its chain's states**: `α` (the first state's challenge) is
degenerate, or `t` (the third's) at the witness, or `x` (the fourth's) at the witness, `α`, `γ`, `t`. -/
theorem verifyCore_block_refused (inst : Instance) (hF : Pi2.Sound.Facts inst)
    (hr : inst.spec.reads = [.hash, .hash, .hash]) (hl : inst.spec.logRow = 5)
    (hd : (VerifierSpec.of inst.circuit).blockDiagonal = true) (claim reads publicInput : Bytes)
    (hp : publicInputOf claim = some publicInput) (hreads : reads.length = 120) (w : Array K)
    (hw0 : Pi2.Complete.wPoly inst.circuit.logN w ≠ 0) (wc qc : LeanPcs.Commitment) (s1 s2 s3 s4 s5 : Bytes)
    (h : verifyCore .block inst.spec (statementWords publicInput)
      (blockStreamOf inst claim reads w wc qc (Pi1.challengeOf s1) (Pi1.challengeOf s2) (Pi1.challengeOf s3)
        (Pi1.challengeOf s4)) [s1, s2, s3, s4, s5] = none) :
    Pi1.challengeOf s1 ∈ Pi2.Complete.alphaBad inst.circuit ∨
      Pi1.challengeOf s3 ∈ tBadBlock inst.circuit w (Pi1.challengeOf s1) ∨
      Pi1.challengeOf s4 ∈
        xBadBlock inst.circuit w (Pi1.challengeOf s1) (Pi1.challengeOf s2) (Pi1.challengeOf s3) := by
  have S := hF.shape
  have h16 : minLogStack ≤ inst.circuit.logN := hF.logN_ge
  have h24 : inst.circuit.logN ≤ 24 := hF.logN_le
  have hrow5 : inst.circuit.logRow = 5 := hl
  have hm16 : 16 ≤ inst.circuit.logN := h16
  have hrm : inst.circuit.logRow ≤ inst.circuit.logN := by omega
  have h36 : inst.circuit.logN ≤ extBasis := by unfold extBasis; omega
  set α := Pi1.challengeOf s1
  set γ := Pi1.challengeOf s2
  set t := Pi1.challengeOf s3
  set μ := Pi1.challengeOf s4
  set x := foldInputsOf inst.circuit w t
  set y := blockInputsOf inst claim reads α γ t
  set head := honestHead publicInput reads wc qc α γ t with hhead_def
  by_contra hno
  simp only [not_or] at hno
  obtain ⟨hα, ht, hxb⟩ := hno
  have hc4 := Pi2.Complete.Alg.blockCoefficients_length x y
  have hb16 : (blockHalf x y μ).toList.length = 16 := by
    rw [Pi2.Complete.Alg.blockHalf_length]; simp [x, foldInputsOf, hrow5]
  have ev := verifyCore_block_honest inst.spec publicInput reads hreads wc qc (blockCoefficients x y)
    (blockHalf x y μ).toList hc4 hb16 s1 s2 s3 s4 s5
  have hs : blockStreamOf inst claim reads w wc qc α γ t μ = reads ++ cB wc ++ cB qc ++
      (blockCoefficients x y).flatMap Pi1.scalarBytes ++ (blockHalf x y μ).toList.flatMap Pi1.scalarBytes := rfl
  rw [hs, ev, Array.toArray_toList] at h
  -- the cubic
  have hscal := Pi2.Complete.Alg.scalarsOf_honest inst.spec hr publicInput reads hreads wc qc α γ t
  have hys : y.scalars.toList = head.scalars := by
    show (publicScalars inst.spec claim reads).toList = head.scalars
    rw [← hscal]
    unfold publicScalars Pi2.Complete.scalarsOf
    rw [hp]
    simp
  have hbh : blockHalf x y μ = Pi2.Piop.bArray (at! (foldValues x).toArray) (2 ^ (inst.circuit.logRow - 1))
      (at! (digits t inst.circuit.logN) (inst.circuit.logRow - 1) + μ) := Pi2.Complete.Alg.blockHalf_eq x y μ
  have hhead : blockHead y = Pi2.Sound.tailHeadOf head.scalars head.alpha head.gamma head.t := by
    unfold blockHead Pi2.Sound.tailHeadOf
    rw [hys]
    rfl
  have hspec : y.spec = VerifierSpec.of inst.circuit := rfl
  have hrole : ∀ gr ∈ (VerifierSpec.of inst.circuit).groups, gr.role = 0 :=
    Pi2.Sound.groupsOf_role _ (by omega)
  have hr1 : 1 ≤ (VerifierSpec.of inst.circuit).logRow := by show 1 ≤ inst.circuit.logRow; omega
  have hP : Pi2.Piop.cubicOf (blockCoefficients x y) = Pi2.Piop.blockPoly (VerifierSpec.of inst.circuit)
      (Pi2.Sound.tailHeadOf head.scalars head.alpha head.gamma head.t) (at! (foldValues x).toArray) (sigmaAt x) :=
    Pi2.Complete.Alg.blockCoefficients_cubic x y (Pi2.Piop.blockPoly_natDegree _ _ _) fun ν ↦ by
      rw [Pi2.Complete.Alg.blockCubicAt_eq x y rfl ν, hspec, hhead,
        (Pi2.Piop.blockPoly_spec _ _ _ hd hrole hr1).2]
  have ht1 : head.t ∉ Pi2.Complete.Alg.tBad inst.circuit head.alpha := fun h' ↦ ht (Finset.mem_union_left _ h')
  have hW : (Pi2.Complete.wPoly inst.circuit.logN w).eval head.t ≠ 0 := by
    intro h0
    refine ht (Finset.mem_union_right _ ?_)
    simp only [h24, ↓reduceIte]
    rw [Multiset.mem_toFinset, mem_roots hw0]
    exact h0
  have hμ1 : μ ≠ 1 := fun h' ↦ hxb (by rw [h']; exact Finset.mem_insert_self _ _)
  set L := Pi2.Piop.lineCellPoly (VerifierSpec.of inst.circuit) head (at! (foldValues x).toArray) 0 with hL
  have hL0 : L ≠ 0 := by
    intro h0
    have : L.eval 0 = (Pi2.Complete.wPoly inst.circuit.logN w).eval head.t :=
      Pi2.Complete.Alg.lineCell0_eval_zero hrm h16 h36 (by omega) w head
    rw [h0, Polynomial.eval_zero] at this
    exact hW this.symm
  have hu : L.eval μ ≠ 0 := by
    intro h0
    refine hxb (Finset.mem_insert_of_mem ?_)
    rw [Multiset.mem_toFinset]
    exact (mem_roots hL0).mpr h0
  obtain ⟨red, hred⟩ := Pi2.Complete.Alg.blockTail_exists_honest S (by omega) h16 h24 hd w head
    (blockCoefficients x y) μ (Pi1.challengeOf s5) hP hα ht1 hμ1 hu
  rw [hbh] at h
  exact absurd (hred.symm.trans h) (by simp)

end Recursion.Complete

end

/-- info: 'Recursion.Complete.verifyCore_block_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.verifyCore_block_refused
