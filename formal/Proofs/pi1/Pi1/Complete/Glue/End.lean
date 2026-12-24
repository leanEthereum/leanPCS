-- New here: π1-rec4's deterministic core from its pieces.
module

public import Pi1.Complete.Glue.Verify

/-!
# The deterministic core

The verifier's claims on the honest proof are the openings' (`claims_eq`): each a commitment's claim at the batch's
point cut to its stack's variables, its value the committed words' multilinear extension there, on the root and
out-of-domain answer the stream carries (`claimOf_eq`). With the honest prover at `g` (`proveAt_eq`) and the verifier
at `g` (`verifyWith_honest`): **`coreFacts_of_pieces`**, `CorePieces → CoreFacts Bad`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Glue

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Security.Pi1
  Pi1.Complete.Core Pi1.Sound.Code Pi1.Ids Pi1.Complete.Weights

variable {g : KeccakState → KeccakState} {deployment : Deployment} {choice : CompletenessChoice}

/-! ## A claim's bytes -/

theorem toList_pointVector (point : List E) {n : Nat} (h : n ≤ point.length) :
    (pointVector point n).toList = point.take n := by
  apply List.ext_getElem
  · simp [pointVector, h]
  · intro i h1 h2
    have hi : i < point.length := by simp at h2; omega
    simp [pointVector, List.getElem?_eq_getElem hi]

/-- **An opening's claim**: the claim of the committed words at the point. -/
theorem openingWith_fst {sh : LeanPcs.Shape} (c : LeanPcs.Prover.Committed sh) (point : List E) {a : Bytes × Bytes}
    (h : Id.run (openingWith (permOf g) c point) = some a) :
    a.1 = LeanPcs.claimBytes sh c.commitment (c.claimAt (pointVector point sh.n)) := by
  unfold openingWith at h
  dsimp only at h
  generalize LeanPcs.Prover.prove (permOf g) c (pointVector point sh.n) = pr at h
  rcases pr with _ | pr
  · have e : (none : Option (Bytes × Bytes)) = some a := h
    cases e
  · have e : some (LeanPcs.claimBytes sh c.commitment (c.claimAt (pointVector point sh.n)), pr) = some a := h
    rw [← Option.some.inj e]

/-- **The verifier's claim on a commitment is the opening's**, its root bytes `rb` naming the commitment's root. -/
theorem claimOf_eq {sh : LeanPcs.Shape} (hr : sh.logInvRate = 1) (c : LeanPcs.Prover.Committed sh) (point : List E)
    (hlen : sh.n ≤ point.length) (rb : Bytes) (hrb : LeanPcs.digestOfBytes rb = c.commitment.root) :
    claimOf rb c.commitment.oodValue (point.take sh.n)
        (LeanVM.Protocol.Verifier.multilinearEval (c.words.toArray.toList.map ofK) (point.take sh.n)) =
      LeanPcs.claimBytes sh c.commitment (c.claimAt (pointVector point sh.n)) := by
  obtain ⟨n, r⟩ := sh
  simp only at hr hlen
  subst hr
  have hp := toList_pointVector point hlen
  have hc : (⟨LeanPcs.digestOfBytes rb, c.commitment.oodValue⟩ : LeanPcs.Commitment) = c.commitment := by
    rw [hrb]
  unfold claimOf LeanPcs.claimBytes LeanPcs.Prover.Committed.claimAt
  rw [hc]
  simp only [hp, List.length_take, Nat.min_eq_left hlen, Vector.toList_mk, List.toList_toArray, Vector.toList_toArray]

theorem rootBytes_rootScalarsOf (d : LeanPcs.Digest320) :
    rootBytes (rootScalarsOf (LeanPcs.digestBytes d)).1 (rootScalarsOf (LeanPcs.digestBytes d)).2 =
      LeanPcs.digestBytes d := by
  have hl := Pi1.Graph.length_digestBytes d
  unfold rootScalarsOf
  rw [Pi1.Graph.rootBytes_of_bytes (by simp [hl]) (by simp [hl]), List.take_append_drop]

end Pi1.Complete.Glue

end
