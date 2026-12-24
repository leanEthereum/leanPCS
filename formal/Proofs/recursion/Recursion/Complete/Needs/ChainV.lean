module

public import Recursion.Complete.Needs.ChainFrame

/-!
# The prover's verifier refusing its own stream

**`HitV`**: in a transcript, the prover's chain (its label's run, then `α`'s, `γ`'s and `t`'s) and the verifier's
(its label's run and its chain over the honest stream's segments), the verifier's reduction off its states refused.
**`hitV_hit`**: off capacity collisions and fresh bad answers, the verifier's states are the prover's, so its
reduction refused at a degenerate `α` or `t` (`verifyCore_refused`): a hit `HitA` or `HitT`.
-/

@[expose] public section

namespace Recursion.Complete

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier
open PcsUse (FreshBad answersOf)
open LeanVM (PermutationTranscript)
open LeanPcs (Digest320)
open Membership.Soundness (KRun stateOf chalOf length_stateOf)

/-- **A state's challenge is its answer's.** -/
theorem challengeOf_stateOf (d : Digest320) : Pi1.challengeOf (stateOf d) = chalOf d := by
  rw [Pi1.challengeOf, List.take_of_length_le (by simp [length_stateOf]),
    Base.Evm.scalarOfBytes_eq_elementOfBytes (by simp [length_stateOf])]
  rfl

/-- The honest stream of the prover's commitments, witness and `t`. -/
def honestStream (c : Circuit) (reads : Bytes) (wc qc : LeanPcs.Commitment) (w : Array K) (t : E) : Bytes :=
  reads ++ comBytes wc ++ comBytes qc ++ Pi2.Complete.Alg.tailBytes (Pi2.Complete.Alg.foldInputsOf c w t)

/-- **The prover's verifier refusing its own stream, in a transcript.** -/
def HitV (T : PermutationTranscript) (c : Circuit) : Prop :=
  ∃ (lab publicInput reads : Bytes) (wc qc : LeanPcs.Commitment) (w : Array K) (d0 d1 d2 d3 d0' : Digest320)
    (sts : List Bytes), reads.length = 120 ∧
    KRun T lab d0 ∧ KRun T (stateOf d0 ++ (reads ++ comBytes wc)) d1 ∧ KRun T (stateOf d1 ++ []) d2 ∧
    KRun T (stateOf d2 ++ comBytes qc) d3 ∧ KRun T lab d0' ∧
    KChain T (stateOf d0') (Pi2.Sound.segs (honestStream c reads wc qc w (chalOf d3)) 0 0
      (Pi2.Sound.blocksOf .values)) sts ∧
    Pi2.Sound.verifyCore .values (VerifierSpec.of c) (statementWords publicInput)
      (honestStream c reads wc qc w (chalOf d3)) sts = none

theorem tailBytes_length {c : Circuit} (hl3 : c.logRow = 3) (w : Array K) (t : E) :
    (Pi2.Complete.Alg.tailBytes (Pi2.Complete.Alg.foldInputsOf c w t)).length = 216 := by
  simp [Pi2.Complete.Alg.tailBytes, Pi2.Complete.Alg.scalarBytes_length, List.length_flatMap, foldValues,
    Pi2.Complete.Alg.foldInputsOf, hl3, Function.comp_def, List.map_const']

theorem comBytes_length (c : LeanPcs.Commitment) : (comBytes c).length = 64 :=
  Pi2.Complete.Alg.comBytes_length c

/-- **Off collisions and fresh bad answers, the prover's verifier refuses its stream only at a degenerate `α` or
`t`.** -/
theorem hitV_hit {d : Spec.Recursion.Deployment} {program : Spec.KeccakVm.Program} {T : PermutationTranscript}
    {c : Circuit} (S : Pi2.Piop.Shape c) (h16 : minLogStack ≤ c.logN) (h24 : c.logN ≤ 24) (hl3 : c.logRow = 3)
    (hc : ¬ PcsUse.CapBad T) (hf : ¬ FreshBad (rBad d program) T) (h : HitV T c) : HitA T c ∨ HitT T c := by
  obtain ⟨lab, P, reads, wc, qc, w, d0, d1, d2, d3, d0', sts, hreads, h0, h1, h2, h3, h0', hch, hv⟩ := h
  have ans : ∀ {y : Bytes} {e : Digest320}, KRun T y e → answersOf T (y ++ [LeanPcs.keccakTag]) = some e :=
    fun ⟨t, htr, he⟩ ↦ he ▸ PcsUse.answersOf_of_run hc hf htr
  have uniq : ∀ {y : Bytes} {a b : Digest320}, KRun T y a → KRun T y b → a = b :=
    fun ha hb ↦ Option.some.inj ((ans ha).symm.trans (ans hb))
  have e0 := uniq h0' h0
  subst e0
  have hsegs : Pi2.Sound.segs (honestStream c reads wc qc w (chalOf d3)) 0 0 (Pi2.Sound.blocksOf .values) =
      [reads ++ comBytes wc, [], comBytes qc,
        Pi2.Complete.Alg.tailBytes (Pi2.Complete.Alg.foldInputsOf c w (chalOf d3))] :=
    Pi2.Complete.Alg.segs_honest _ _ _ _ hreads (comBytes_length _) (comBytes_length _) (tailBytes_length hl3 _ _)
  rw [hsegs] at hch
  obtain ⟨e1, r1, k1, rfl, e2, r2, k2, rfl, e3, r3, k3, rfl, e4, r4, k4, rfl, rfl⟩ := hch
  have u1 := uniq k1 h1
  subst u1
  have u2 := uniq k2 h2
  subst u2
  have u3 := uniq k3 h3
  subst u3
  have hv' : Pi2.Sound.verifyCore .values (VerifierSpec.of c) (statementWords P)
      (reads ++ Pi2.Complete.Alg.comBytes wc ++ Pi2.Complete.Alg.comBytes qc ++
        Pi2.Complete.Alg.tailBytes (Pi2.Complete.Alg.foldInputsOf c w (Pi1.challengeOf (stateOf e3))))
      [stateOf e1, stateOf e2, stateOf e3, stateOf e4] = none := by
    rw [challengeOf_stateOf]
    exact hv
  rcases verifyCore_refused S h16 h24 hl3 P reads hreads wc qc w _ _ _ _ hv' with ha | ht
  · rw [challengeOf_stateOf] at ha
    exact Or.inl ⟨lab, d0', reads ++ comBytes wc, e1, h0', k1, by simp [hreads, comBytes_length], ha⟩
  · rw [challengeOf_stateOf, challengeOf_stateOf] at ht
    rw [List.append_nil] at k2
    exact Or.inr ⟨e1, e2, comBytes qc, e3, k2, k3, comBytes_length _, ht⟩

end Recursion.Complete

/-- info: 'Recursion.Complete.hitV_hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.hitV_hit

end
