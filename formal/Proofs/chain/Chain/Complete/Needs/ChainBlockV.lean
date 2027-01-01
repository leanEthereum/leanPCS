module

public import Chain.Complete.Needs.ChainV
public import Chain.Complete.Needs.ChainBlockHit
public import Chain.Complete.Needs.ChainBlockCore
public import Chain.Complete.Needs.ChainHit
public import Chain.Complete.Needs.ChainRuns
import Pi2.Bytes

/-!
# The prover's verifier refusing its own block-fold stream

**`HitVB`**: in a transcript, `W`'s honest commitment of a witness whose polynomial is not zero (`WFacts`), the
prover's chain (its label's run, then `α`'s, `γ`'s, `t`'s and `x`'s) and the verifier's (its label's run and its chain
over the honest block stream's segments), the verifier's reduction off its states refused. **`hitVB_hit`**: off
capacity collisions and changed answers, the verifier's states are the prover's, so its reduction refused at a
degenerate `α`, `t` or `x` (`verifyCore_block_refused`): a hit `HitA`, `HitTB` or `HitXB`.
-/

open LeanPCS

@[expose] public section

namespace Chain.Complete

open Spec Spec.Pi2 Spec.Field LeanPcs.Field
open PcsUse (FreshBad answersOf)
open LeanPcs (PermutationTranscript)
open LeanPCS.Spec.LeanPcs (Digest320)
open PcsUse.TranscriptChain (ChainRun stateOf chalOf length_stateOf)
open Pi2.Complete.Alg (comBytes comBytes_length coefBytes foldInputsOf blockInputsOf)

/-- **The prover's verifier refusing its own block-fold stream, in a transcript.** -/
def HitVB (T : LeanPcs.PermutationTranscript) (inst : Instance) (claim : Bytes) : Prop :=
  ∃ (lab publicInput reads : Bytes) (wc qc : Spec.LeanPcs.Commitment) (w : Array K) (d0 : Digest320) (r1 : Bytes)
    (d3 d4 d0' : Digest320) (sts : List Bytes), publicInputOf claim = some publicInput ∧ reads.length = 120 ∧
    WFacts T inst.circuit wc w ∧ Pi2.Complete.wPoly inst.circuit.logN w ≠ 0 ∧
    ChainRun T lab d0 ∧ RChain T (stateOf d0 ++ (reads ++ comBytes wc)) r1 ∧
    ChainRun T (r1.take Spec.Chain.stateBytes ++ comBytes qc) d3 ∧
    ChainRun T (stateOf d3 ++ coefBytes (foldInputsOf inst.circuit w (chalOf d3))
      (blockInputsOf inst claim reads (Pi2.Sound.chalOf r1) (Spec.Chain.challengeAt r1 1) (chalOf d3))) d4 ∧
    ChainRun T lab d0' ∧
    KChain T (stateOf d0') (Pi2.Sound.segs (blockStreamOf inst claim reads w wc qc (Pi2.Sound.chalOf r1)
      (Spec.Chain.challengeAt r1 1) (chalOf d3) (chalOf d4)) 0 0 (Pi2.Sound.blocksOf .block)) sts ∧
    Pi2.Sound.verifyCore .block inst.spec (statementWords publicInput)
      (blockStreamOf inst claim reads w wc qc (Pi2.Sound.chalOf r1) (Spec.Chain.challengeAt r1 1) (chalOf d3)
        (chalOf d4))
      sts = none

theorem HitVB.mono {T T' : LeanPcs.PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') {inst : Instance} {claim : Bytes}
    (hV : HitVB T inst claim) : HitVB T' inst claim :=
  let ⟨lab, P, reads, wc, qc, w, d0, r1, d3, d4, d0', sts, hp, hreads, hw, hw0, h0, h1, h3, h4, h0', hch, hv⟩ := hV
  ⟨lab, P, reads, wc, qc, w, d0, r1, d3, d4, d0', sts, hp, hreads, hw.mono h, hw0, h0.mono h, h1.mono h,
    h3.mono h, h4.mono h, h0'.mono h, hch.mono h, hv⟩

/-- The coefficients of `P` take `96` bytes. -/
theorem coefBytes_length (x : FoldInputs) (y : BlockInputs) : (coefBytes x y).length = 96 := by
  simp [coefBytes, Pi2.Bytes.length_scalarBytes, List.length_flatMap,
    Pi2.Complete.Alg.blockCoefficients_length]

/-- The half row takes `384` bytes. -/
theorem halfBytes_length {c : Circuit} (hl : c.logRow = 5) (w : Array K) (t : E) (y : BlockInputs)
    (μ : E) : (Pi2.Complete.Alg.halfBytes (foldInputsOf c w t) y μ).length = 384 := by
  have h16 := Pi2.Complete.Alg.blockHalf_length (foldInputsOf c w t) y μ
  have hx : (foldInputsOf c w t).logRow = 5 := hl
  rw [hx] at h16
  unfold Pi2.Complete.Alg.halfBytes
  rw [List.length_flatMap]
  simp only [Pi2.Bytes.length_scalarBytes, List.map_const', List.sum_replicate, h16, smul_eq_mul]
  norm_num

/-- **Off collisions and changed answers, the prover's verifier refuses its block-fold stream only at a degenerate
`α`, `t` or `x`.** -/
theorem hitVB_hit {Bad : PcsUse.BadSet} {T : LeanPcs.PermutationTranscript} {inst : Instance} {claim : Bytes}
    (hF : Pi2.Sound.Facts inst) (hr : inst.spec.reads = [.hash, .hash, .hash]) (hl : inst.spec.logRow = 5)
    (hd : (VerifierSpec.of inst.circuit).blockDiagonal = true) (hc : ¬ PcsUse.CapBad T) (hf : ¬ FreshBad Bad T)
    (h : HitVB T inst claim) : HitA T inst.circuit ∨ HitTB T inst.circuit ∨ HitXB T inst.circuit := by
  obtain ⟨lab, P, reads, wc, qc, w, d0, r1, d3, d4, d0', sts, hp, hreads, hw, hw0, h0, h1, h3, h4, h0', hch, hv⟩ := h
  have ans : ∀ {y : Bytes} {e : Digest320}, ChainRun T y e → answersOf T (y ++ [LeanPcs.chainTag]) = some e :=
    fun ⟨t, htr, he⟩ ↦ he ▸ PcsUse.answersOf_of_run hc hf htr
  have uniq : ∀ {y : Bytes} {a b : Digest320}, ChainRun T y a → ChainRun T y b → a = b :=
    fun ha hb ↦ Option.some.inj ((ans ha).symm.trans (ans hb))
  have hl5 : inst.circuit.logRow = 5 := hl
  have e0 := uniq h0' h0
  subst e0
  have hsegs : Pi2.Sound.segs (blockStreamOf inst claim reads w wc qc (Pi2.Sound.chalOf r1)
      (Spec.Chain.challengeAt r1 1) (chalOf d3) (chalOf d4)) 0 0 (Pi2.Sound.blocksOf .block) =
      [reads ++ comBytes wc, comBytes qc,
        coefBytes (foldInputsOf inst.circuit w (chalOf d3))
          (blockInputsOf inst claim reads (Pi2.Sound.chalOf r1) (Spec.Chain.challengeAt r1 1) (chalOf d3)),
        Pi2.Complete.Alg.halfBytes (foldInputsOf inst.circuit w (chalOf d3))
          (blockInputsOf inst claim reads (Pi2.Sound.chalOf r1) (Spec.Chain.challengeAt r1 1) (chalOf d3))
          (chalOf d4)] :=
    Pi2.Complete.Alg.segs_block _ _ _ _ _ hreads (comBytes_length _) (comBytes_length _) (coefBytes_length _ _)
      (halfBytes_length hl5 _ _ _ _)
  rw [hsegs] at hch
  obtain ⟨s1, r1', k1, rfl, s3, r3', k3, rfl, s4, r4', k4, rfl, s5, r5', k5, rfl, rfl⟩ := hch
  have u1 := RChain.uniq hc k1 h1
  subst u1
  obtain ⟨e1, c1, he1⟩ := k1.chainRun
  obtain ⟨e3, c3, he3⟩ := k3.chainRun
  have u3 := uniq c3 h3
  subst u3
  obtain ⟨e4, c4, he4⟩ := k4.chainRun
  rw [he3] at c4
  have u4 := uniq c4 h4
  subst u4
  have hc1 : Pi2.Sound.chalOf s1 = chalOf e1 := by rw [Pi2.Sound.chalOf, he1, challengeOf_stateOf]
  have hc3 : Pi2.Sound.chalOf s3 = chalOf e3 := by rw [Pi2.Sound.chalOf, he3, challengeOf_stateOf]
  have hc4 : Pi2.Sound.chalOf s4 = chalOf e4 := by rw [Pi2.Sound.chalOf, he4, challengeOf_stateOf]
  rw [← hc3, ← hc4] at hv
  rcases verifyCore_block_refused inst hF hr hl hd claim reads P hp hreads w hw0 wc qc _ _ _ _ hv with
    ha | ht | hx
  · rw [hc1] at ha
    exact Or.inl ⟨lab, d0', reads ++ comBytes wc, e1, h0', c1, by simp [hreads, comBytes_length], ha⟩
  · rw [hc1, hc3] at ht
    rw [he1] at c3
    exact Or.inr (Or.inl ⟨stateOf d0', reads, wc, w, e1, comBytes qc, e3, length_stateOf _, hreads, hw, c1, c3,
      comBytes_length _, ht⟩)
  · rw [hc1, hc3, hc4, Pi2.Complete.Alg.xBadBlock_gamma _ _ _ _ 0] at hx
    rw [he1] at c3
    exact Or.inr (Or.inr ⟨stateOf d0', reads, wc, w, e1, comBytes qc, e3, _, e4, length_stateOf _, hreads, hw, c1,
      c3, comBytes_length _, c4, coefBytes_length _ _, hx⟩)

end Chain.Complete

end
