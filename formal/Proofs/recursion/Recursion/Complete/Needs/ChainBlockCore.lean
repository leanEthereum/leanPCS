module

public import Recursion.Complete.Needs.ChainCore
public import Pi2.Complete.Algebra.BlockFacts
import Pi1.Complete.Sync

/-!
# π2's verifier off its chain on the block fold's honest stream

`Pi2.Sound.verifyCore .block` on the block fold's honest stream and any five states is the block fold's tail at the
states' challenges (`Pi2.Complete.Alg.verifyCore_block_honest`); on the honest coefficients and half row
(`blockStreamOf`) it refuses only at a degenerate `α`, `t` or `x`
(`verifyCore_block_refused`: `Pi2.Complete.alphaBad`, `Pi2.Complete.Alg.tBadBlock`, `Pi2.Complete.Alg.xBadBlock`).
-/

@[expose] public section

namespace Recursion.Complete

/-- The algebra's commitment bytes. -/
local notation "cB" => Pi2.Complete.Alg.comBytes

open Polynomial Spec Spec.Pi2 LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier
open Pi2.Sound (verifyCore results chunks blocksOf blockBlocks headBlocks streamLen coreOf coreBlock viewBlock)
open Pi2.Complete.Alg (honestHead verifyCore_block_honest
  coefBytes halfBytes blockInputsOf foldInputsOf tBadBlock xBadBlock blockHead)

/-- **The block fold's honest stream** at `α, γ, t, x`: the reads, the commitments, `P`'s coefficients and the half
row at `x`. -/
def blockStreamOf (inst : Instance) (claim reads : Bytes) (w : Array K) (wc qc : LeanPcs.Commitment) (α γ t μ : E) :
    Bytes :=
  reads ++ cB wc ++ cB qc ++ coefBytes (foldInputsOf inst.circuit w t) (blockInputsOf inst claim reads α γ t) ++
    halfBytes (foldInputsOf inst.circuit w t) (blockInputsOf inst claim reads α γ t) μ

/-- **The block fold's nondegeneracy off a degenerate `t` and `x`**: at a witness of nonzero polynomial, on rows of 32,
`t ∉ tBadBlock` and `x ∉ xBadBlock` give `t ∉ tBad`, `x ≠ 1` and the line cell's polynomial nonzero at `x` (what
`Pi2.Complete.Alg.blockTail_exists_honest` takes). -/
theorem blockNondegenerate {c : Circuit} (h16 : minLogStack ≤ c.logN) (h24 : c.logN ≤ 24) (hrow : c.logRow = 5)
    {w : Array K} (hw0 : Pi2.Complete.wPoly c.logN w ≠ 0) (head : Head) {μ : E}
    (ht : head.t ∉ tBadBlock c w head.alpha) (hx : μ ∉ xBadBlock c w head.alpha head.gamma head.t) :
    head.t ∉ Pi2.Complete.Alg.tBad c head.alpha ∧ μ ≠ 1 ∧
      (Pi2.Piop.lineCellPoly (VerifierSpec.of c) head (at! (foldValues (foldInputsOf c w head.t)).toArray) 0).eval μ
        ≠ 0 := by
  have hm16 : 16 ≤ c.logN := h16
  have hW : (Pi2.Complete.wPoly c.logN w).eval head.t ≠ 0 := by
    intro h0
    refine ht (Finset.mem_union_right _ ?_)
    simp only [h24, ↓reduceIte]
    rw [Multiset.mem_toFinset, mem_roots hw0]
    exact h0
  set L := Pi2.Piop.lineCellPoly (VerifierSpec.of c) head (at! (foldValues (foldInputsOf c w head.t)).toArray) 0
  have hL0 : L ≠ 0 := by
    intro h0
    have : L.eval 0 = (Pi2.Complete.wPoly c.logN w).eval head.t :=
      Pi2.Complete.Alg.lineCell0_eval_zero (by omega) h16 (by unfold extBasis; omega) (by omega) w head
    rw [h0, Polynomial.eval_zero] at this
    exact hW this.symm
  refine ⟨fun h' ↦ ht (Finset.mem_union_left _ h'), fun h' ↦ hx (by rw [h']; exact Finset.mem_insert_self _ _),
    fun h0 ↦ hx (Finset.mem_insert_of_mem ?_)⟩
  rw [Multiset.mem_toFinset]
  exact (mem_roots hL0).mpr h0

/-- **The honest coefficients are the block fold's cubic**: on a diagonal block layout of rows of 32, `P`'s honest
coefficients at the witness and `α, γ, t` are the coefficients of the block polynomial at the honest head (the reads'
scalars, `α, γ, t`). -/
theorem blockCubic_honest (inst : Instance) (hF : Pi2.Sound.Facts inst)
    (hr : inst.spec.reads = [.hash, .hash, .hash]) (hl : inst.spec.logRow = 5)
    (hd : (VerifierSpec.of inst.circuit).blockDiagonal = true) {claim reads publicInput : Bytes}
    (hp : publicInputOf claim = some publicInput) (hreads : reads.length = 120) (w : Array K)
    (wc qc : LeanPcs.Commitment) (α γ t : E) :
    Pi2.Piop.cubicOf (blockCoefficients (foldInputsOf inst.circuit w t) (blockInputsOf inst claim reads α γ t)) =
      Pi2.Piop.blockPoly (VerifierSpec.of inst.circuit)
        (Pi2.Sound.tailHeadOf (honestHead publicInput reads wc qc α γ t).scalars α γ t)
        (at! (foldValues (foldInputsOf inst.circuit w t)).toArray) (sigmaAt (foldInputsOf inst.circuit w t)) := by
  have hrow5 : inst.circuit.logRow = 5 := hl
  have hm16 : 16 ≤ inst.circuit.logN := hF.logN_ge
  set x := foldInputsOf inst.circuit w t
  set y := blockInputsOf inst claim reads α γ t
  set head := honestHead publicInput reads wc qc α γ t
  have hys : y.scalars.toList = head.scalars := by
    show (publicScalars inst.spec claim reads).toList = head.scalars
    rw [← Pi2.Complete.Alg.scalarsOf_honest inst.spec hr publicInput reads hreads wc qc α γ t]
    unfold publicScalars Pi2.Complete.scalarsOf
    rw [hp]
    simp
  have hhead : blockHead y = Pi2.Sound.tailHeadOf head.scalars α γ t := by
    unfold blockHead Pi2.Sound.tailHeadOf
    rw [hys]
    rfl
  have hrole : ∀ gr ∈ (VerifierSpec.of inst.circuit).groups, gr.role = 0 :=
    Pi2.Sound.groupsOf_role _ (by omega)
  have hr1 : 1 ≤ (VerifierSpec.of inst.circuit).logRow := by show 1 ≤ inst.circuit.logRow; omega
  exact Pi2.Complete.Alg.blockCoefficients_cubic x y (Pi2.Piop.blockPoly_natDegree _ _ _) fun ν ↦ by
    rw [Pi2.Complete.Alg.blockCubicAt_eq x y rfl ν, show y.spec = VerifierSpec.of inst.circuit from rfl, hhead,
      (Pi2.Piop.blockPoly_spec _ _ _ hd hrole hr1).2]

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
  set α := Pi1.challengeOf s1
  set γ := Pi1.challengeOf s2
  set t := Pi1.challengeOf s3
  set μ := Pi1.challengeOf s4
  set x := foldInputsOf inst.circuit w t
  set y := blockInputsOf inst claim reads α γ t
  set head := honestHead publicInput reads wc qc α γ t
  by_contra hno
  simp only [not_or] at hno
  obtain ⟨hα, ht, hxb⟩ := hno
  -- the verifier off the states is the block fold's tail at the honest coefficients and half row
  have hb16 : (blockHalf x y μ).toList.length = 16 := by
    rw [Pi2.Complete.Alg.blockHalf_length]; simp [x, foldInputsOf, hrow5]
  have hs : blockStreamOf inst claim reads w wc qc α γ t μ = reads ++ cB wc ++ cB qc ++
      (blockCoefficients x y).flatMap Pi1.scalarBytes ++ (blockHalf x y μ).toList.flatMap Pi1.scalarBytes := rfl
  rw [hs, verifyCore_block_honest inst.spec publicInput reads hreads wc qc _ _
    (Pi2.Complete.Alg.blockCoefficients_length x y) hb16 s1 s2 s3 s4 s5, Array.toArray_toList,
    Pi2.Complete.Alg.blockHalf_eq x y μ] at h
  -- off the degenerate draws, that tail reduces
  obtain ⟨ht1, hμ1, hu⟩ := blockNondegenerate h16 h24 hrow5 hw0 head ht hxb
  obtain ⟨red, hred⟩ := Pi2.Complete.Alg.blockTail_exists_honest S (by omega) h16 h24 hd w head
    (blockCoefficients x y) μ (Pi1.challengeOf s5) (blockCubic_honest inst hF hr hl hd hp hreads w wc qc α γ t) hα
    ht1 hμ1 hu
  exact absurd (hred.symm.trans h) (by simp)

end Recursion.Complete

end

/-- info: 'Recursion.Complete.verifyCore_block_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.verifyCore_block_refused
