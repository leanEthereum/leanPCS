module

public import Chain.Complete.Needs.ChainHit
public import Chain.Complete.Needs.ChainFrame
public import Chain.Complete.Needs.ChainRuns
import Pi2.Bytes

/-!
# The prover's verifier refusing its own stream at a target

**`HitV`**: in a transcript, the prover's chain (its label's run, then the rate of `α, γ` and that of `t`) and the
verifier's (its label's run and its chain of rates over the honest stream's segments), the verifier's reduction off its
rates refused. Off capacity collisions and fresh answers in `rBad`, the prover's verifier refuses its stream only at a
degenerate `α` or `t` (`hitV_hit`).
-/

@[expose] public section

namespace Chain.Complete

section

open Spec Spec.Pi2 LeanVM.Parameters LeanPcs.Field
open PcsUse (FreshBad answersOf)
open LeanVM (PermutationTranscript)
open Spec.LeanPcs (Digest320)
open PcsUse.TranscriptChain (ChainRun stateOf chalOf length_stateOf)
open Pi2.Complete.Alg (comBytes comBytes_length)

/-- **A state's challenge is its answer's.** -/
theorem challengeOf_stateOf (d : Digest320) : Spec.Chain.challengeOf (stateOf d) = chalOf d := by
  rw [Spec.Chain.challengeOf, List.take_of_length_le (by simp [length_stateOf, Spec.Chain.stateBytes]),
    Base.Evm.scalarOfBytes_eq_elementOfBytes (by simp [length_stateOf, Spec.Chain.stateBytes])]
  rfl

/-- The honest stream of the prover's commitments, witness and `t`. -/
def honestStream (c : Circuit) (reads : Bytes) (wc qc : Spec.LeanPcs.Commitment) (w : Array K) (t : E) : Bytes :=
  reads ++ comBytes wc ++ comBytes qc ++ Pi2.Complete.Alg.tailBytes (Pi2.Complete.Alg.foldInputsOf c w t)

/-- **The prover's verifier refusing its own stream, in a transcript.** -/
def HitV (T : LeanVM.PermutationTranscript) (c : Circuit) : Prop :=
  ∃ (lab publicInput reads : Bytes) (wc qc : Spec.LeanPcs.Commitment) (w : Array K) (d0 : Digest320) (r1 : Bytes)
    (d3 d0' : Digest320) (sts : List Bytes), reads.length = 120 ∧
    ChainRun T lab d0 ∧ RChain T (stateOf d0 ++ (reads ++ comBytes wc)) r1 ∧
    ChainRun T (r1.take Spec.Chain.stateBytes ++ comBytes qc) d3 ∧ ChainRun T lab d0' ∧
    KChain T (stateOf d0') (Pi2.Sound.segs (honestStream c reads wc qc w (chalOf d3)) 0 0
      (Pi2.Sound.blocksOf .values)) sts ∧
    Pi2.Sound.verifyCore .values (VerifierSpec.of c) (statementWords publicInput)
      (honestStream c reads wc qc w (chalOf d3)) sts = none

/-- D8t's tail takes `216` bytes. -/
theorem tailBytes_length {c : Circuit} (hl3 : c.logRow = 3) (w : Array K) (t : E) :
    (Pi2.Complete.Alg.tailBytes (Pi2.Complete.Alg.foldInputsOf c w t)).length = 216 := by
  simp [Pi2.Complete.Alg.tailBytes, Pi2.Bytes.length_scalarBytes, List.length_flatMap, foldValues,
    Pi2.Complete.Alg.foldInputsOf, hl3, Function.comp_def, List.map_const']

end

open Spec Spec.Pi2 LeanVM.Parameters LeanPcs.Field
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open PcsUse (FreshBad answersOf)
open LeanVM (PermutationTranscript)
open Spec.LeanPcs (Digest320)
open PcsUse.TranscriptChain (ChainRun stateOf chalOf length_stateOf)
open Pi2.Complete.Alg (comBytes comBytes_length)

/-- Off collisions and fresh bad answers, the prover's verifier refuses its stream only at a degenerate `α` or
`t`. -/
theorem hitV_hit {T : Target} {R : LeanVM.PermutationTranscript}
    {c : Circuit} (S : Pi2.Piop.Shape c) (h16 : minLogStack ≤ c.logN) (h24 : c.logN ≤ 24) (hl3 : c.logRow = 3)
    (hc : ¬ PcsUse.CapBad R) (hf : ¬ FreshBad (rBad T) R) (h : HitV R c) : HitA R c ∨ HitT R c := by
  obtain ⟨lab, P, reads, wc, qc, w, d0, r1, d3, d0', sts, hreads, h0, h1, h3, h0', hch, hv⟩ := h
  have ans : ∀ {y : Bytes} {e : Digest320}, ChainRun R y e → answersOf R (y ++ [LeanPcs.chainTag]) = some e :=
    fun ⟨t, htr, he⟩ ↦ he ▸ PcsUse.answersOf_of_run hc hf htr
  have uniq : ∀ {y : Bytes} {a b : Digest320}, ChainRun R y a → ChainRun R y b → a = b :=
    fun ha hb ↦ Option.some.inj ((ans ha).symm.trans (ans hb))
  have e0 := uniq h0' h0
  subst e0
  have hsegs : Pi2.Sound.segs (honestStream c reads wc qc w (chalOf d3)) 0 0 (Pi2.Sound.blocksOf .values) =
      [reads ++ comBytes wc, comBytes qc,
        Pi2.Complete.Alg.tailBytes (Pi2.Complete.Alg.foldInputsOf c w (chalOf d3))] :=
    Pi2.Complete.Alg.segs_honest _ _ _ _ hreads (comBytes_length _) (comBytes_length _) (tailBytes_length hl3 _ _)
  rw [hsegs] at hch
  obtain ⟨s1, r1', k1, rfl, s3, r3', k3, rfl, s4, r4', k4, rfl, rfl⟩ := hch
  have u1 := RChain.uniq hc k1 h1
  subst u1
  obtain ⟨e1, c1, he1⟩ := k1.chainRun
  obtain ⟨e3, c3, he3⟩ := k3.chainRun
  have u3 := uniq c3 h3
  subst u3
  have hc3 : Pi2.Sound.chalOf s3 = chalOf e3 := by rw [Pi2.Sound.chalOf, he3, challengeOf_stateOf]
  have hc1 : Pi2.Sound.chalOf s1 = chalOf e1 := by rw [Pi2.Sound.chalOf, he1, challengeOf_stateOf]
  rw [← hc3] at hv
  rcases verifyCore_refused S h16 h24 hl3 P reads hreads wc qc w _ _ _ hv with ha | ht
  · rw [hc1] at ha
    exact Or.inl ⟨lab, d0', reads ++ comBytes wc, e1, h0', c1, by simp [hreads, comBytes_length], ha⟩
  · rw [hc1, hc3] at ht
    rw [he1] at c3
    exact Or.inr ⟨_, e1, comBytes qc, e3, c1, c3, comBytes_length _, ht⟩

end Chain.Complete

end
