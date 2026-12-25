module

public import Recursion.Complete.Needs.ChainHit

/-!
# π2's verifier off its chain, on the honest stream

`Pi2.Sound.verifyCore` is the verifier read off its chain's states. On the honest stream (the reads, `W`'s and `Q`'s
commitments, the fold values and `σ(t)`) and any four states, it refuses exactly when D8t's one check `valuesAll` is
zero at the states' challenges (`Pi2.Complete.Alg.verifyCore_values_honest`); with `σ(t)` the setup's at the third
state's `t` and the circuit shaped, that is `α ∈ alphaBad` or `t ∈ tBad` (`verifyCore_refused`).
-/

@[expose] public section

namespace Recursion.Complete

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier
open Pi2.Sound (verifyCore)
open Pi2.Complete.Alg (honestHead tailBytes)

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
  rw [Pi2.Complete.Alg.verifyCore_values_honest _ _ _ hreads _ _ _ hx] at h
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

end
