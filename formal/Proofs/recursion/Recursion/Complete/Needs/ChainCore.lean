module

public import Recursion.Complete.Needs.ChainHit
import Pi1.Complete.Sync

/-!
# π2's verifier off its chain, on the honest stream

`Pi2.Sound.verifyCore` is the verifier read off its chain's states. On the honest stream (the reads, `W`'s and `Q`'s
commitments, the fold values and `σ(t)`) and any four states, it refuses exactly when D8t's one check `valuesAll` is
zero at the states' challenges (`verifyCore_honest`); with `σ(t)` the setup's at the third state's `t` and the circuit
shaped, that is `α ∈ alphaBad` or `t ∈ tBad` (`verifyCore_refused`).
-/

@[expose] public section

namespace Recursion.Complete

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier
open Pi2.Sound (verifyCore valuesBlocks headBlocks results coreOf coreValues viewValues chunks streamLen blocksOf
  tailOf)
open Pi2.Complete.Alg (honestHead tailBytes comBytes_length chunks_head chunks_mid
  chunks_tail segs_honest)
open Pi2.Piop (valuesAll valuesReduced)

/-- **The verifier off any four states on the honest stream**: refused exactly when `valuesAll` is zero there. -/
theorem verifyCore_honest (spec : VerifierSpec) (publicInput reads : Bytes) (hreads : reads.length = 120)
    (wc qc : LeanPcs.Commitment) (x : FoldInputs) (hx : (foldValues x).length = 8) (s1 s2 s3 s4 : Bytes) :
    verifyCore .values spec (statementWords publicInput)
        (reads ++ Pi2.Complete.Alg.comBytes wc ++ Pi2.Complete.Alg.comBytes qc ++ tailBytes x)
        [s1, s2, s3, s4] =
      let head := honestHead publicInput reads wc qc (Pi1.challengeOf s1) (Pi1.challengeOf s2) (Pi1.challengeOf s3)
      if valuesAll spec head (foldValues x).toArray (sigmaAt x) = 0 then none
      else some (valuesReduced spec head (foldValues x).toArray (sigmaAt x) (Pi1.challengeOf s4)) := by
  have hT : (tailBytes x).length = 216 := by
    simp [tailBytes, Pi1.Bytes.length_scalarBytes, List.length_flatMap, hx]
  obtain ⟨σ, hσ⟩ : ∃ σ, sigmaAt x = σ := ⟨_, rfl⟩
  match hfs : foldValues x, hx with
  | [f0, f1, f2, f3, f4, f5, f6, f7], _ =>
    have hTx : tailBytes x = [f0, f1, f2, f3, f4, f5, f6, f7].flatMap Pi1.scalarBytes ++ Pi1.scalarBytes σ := by
      rw [tailBytes, hfs, hσ]
    have hlen :
        (reads ++ Pi2.Complete.Alg.comBytes wc ++ Pi2.Complete.Alg.comBytes qc ++ tailBytes x).length = 464 := by
      simp [hreads, comBytes_length, hT]
    simp only [verifyCore, streamLen, hlen, blocksOf, tailOf, valuesBlocks, headBlocks, List.cons_append,
      List.nil_append, results, List.sum_cons, List.sum_nil, List.sum_replicate, coreOf, List.headD_cons,
      List.tail_cons, List.map_cons, List.map_nil]
    norm_num
    rw [chunks_head _ _ _ _ hreads, chunks_mid _ _ _ _ hreads (comBytes_length _), hTx,
      chunks_tail _ _ _ hreads (comBytes_length _) (comBytes_length _), hσ]
    simp only [coreValues, viewValues, List.map_cons, List.map_nil, Pi1.Complete.scalarOfBytes_scalarBytes, Option.bind_some,
      honestHead, chunks]
    rfl

/-- **The honest stream refused off its chain's states**: with `σ(t)` the setup's at the prover's `t`, the third
state's, `α` (the first's) is degenerate or `t` is. -/
theorem verifyCore_refused {c : Circuit} (S : Pi2.Piop.Shape c) (h16 : minLogStack ≤ c.logN) (h24 : c.logN ≤ 24)
    (hl3 : c.logRow = 3) (publicInput reads : Bytes) (hreads : reads.length = 120)
    (wc qc : LeanPcs.Commitment) (w : Array K) (s1 s2 s3 s4 : Bytes)
    (h : verifyCore .values (VerifierSpec.of c) (statementWords publicInput)
        (reads ++ Pi2.Complete.Alg.comBytes wc ++ Pi2.Complete.Alg.comBytes qc ++
          tailBytes (Pi2.Complete.Alg.foldInputsOf c w (Pi1.challengeOf s3))) [s1, s2, s3, s4] = none) :
    Pi1.challengeOf s1 ∈ Pi2.Complete.alphaBad c ∨
      Pi1.challengeOf s3 ∈ Pi2.Complete.Alg.tBad c (Pi1.challengeOf s1) := by
  have hx : (foldValues (Pi2.Complete.Alg.foldInputsOf c w (Pi1.challengeOf s3))).length = 8 := by
    simp [foldValues, Pi2.Complete.Alg.foldInputsOf, hl3]
  rw [verifyCore_honest _ _ _ hreads _ _ _ hx] at h
  by_contra hno
  rw [not_or] at hno
  obtain ⟨hα, ht⟩ := hno
  have hne := Pi2.Complete.Alg.valuesAll_ne S h16 h24
    (honestHead publicInput reads wc qc (Pi1.challengeOf s1) (Pi1.challengeOf s2) (Pi1.challengeOf s3))
    (foldValues (Pi2.Complete.Alg.foldInputsOf c w (Pi1.challengeOf s3))).toArray hα ht
  have et : (honestHead publicInput reads wc qc (Pi1.challengeOf s1) (Pi1.challengeOf s2)
      (Pi1.challengeOf s3)).t = Pi1.challengeOf s3 := rfl
  rw [et, ← Pi2.Complete.Alg.sigmaAt_honest c w] at hne
  dsimp only at h
  split at h
  · exact hne ‹_›
  · cases h

end Recursion.Complete

/-- info: 'Recursion.Complete.verifyCore_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.verifyCore_honest

/-- info: 'Recursion.Complete.verifyCore_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.verifyCore_refused

end
