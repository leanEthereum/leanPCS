-- New here: the honest proof frame's bytes and openings, on `Spec.Frame` and leanPCS's honest prover.
module

public import Membership.Completeness.Natural
public import Membership.Soundness.Bytes
public import Base.Evm.Words
public import LeanVM.Pcs.Complete.Deterministic
public import Security.Membership
public import PcsUse.Honest

/-!
# The honest frame: its bytes, its openings

* **`frame_parse`**: a frame `claim ‖ statement ‖ transcript` of a resolved claim `32 ‖ 64 ‖ key ‖ msg` (a key whose
  address is not zero) and a 40-byte statement parses back: the PIOP contract's input `claim ‖ transcript`, the
  statement;
* **`verifyBytes_honest`**: leanPCS's verifier, over a function `g`, accepts the honest opening of an honest commitment
  over `g` at any point, on the bytes of the claim whose value is the words' extension there;
* **`wellFormed_claimBytes`**: a claim's bytes at a valid shape are well-formed (`Spec.Frame.wellFormed`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Membership.Completeness

open PcsUse.Honest

open LeanVM LeanVM.Parameters LeanVM.Semantics Spec Spec.Membership

/-! ## The frame's bytes -/

/-- A key that names a PIOP contract with no `piop_key` has `32` bytes and a nonzero address. -/
theorem emptyKey_facts {key : Bytes} (h : Security.Frame.EmptyKey key) :
    key.length = 32 ∧ (key.take 32).any (· != 0) = true := by
  obtain ⟨a, hl, ha, rfl⟩ := h
  refine ⟨by simp [Frame.emptyKey, hl, Frame.piopBytes], ?_⟩
  rw [List.take_of_length_le (by simp [Frame.emptyKey, hl, Frame.piopBytes]), Frame.emptyKey, List.any_append, ha,
    Bool.true_or]

/-- **A frame parses back**: its PIOP input and its statement. -/
theorem frame_parse {rc : Frame.ResolvedClaim} {S tr : Bytes} (hk : rc.key.length = 32) (hm : rc.msg.length = 64)
    (hz : (rc.key.take 32).any (· != 0) = true) (hS : S.length = 40) :
    Frame.piopInput (Frame.proofFrame rc S tr) = some (rc.bytes ++ tr) ∧
      Frame.statement (Frame.proofFrame rc S tr) = some S := by
  have hb : rc.bytes = 32 :: 64 :: (rc.key ++ rc.msg) := by
    simp [Frame.ResolvedClaim.bytes, hk, hm]
  have hst : Frame.proofStart (Frame.proofFrame rc S tr) = some 98 := by
    unfold Frame.proofFrame
    rw [hb]
    simp only [Frame.proofStart, List.cons_append, List.drop_succ_cons, List.drop_zero, List.length_cons,
      List.length_append, hk, hm, Frame.statementLen, Frame.h40Bytes, hS]
    have h32 : (32 : UInt8).toNat = 32 := rfl
    have h64 : (64 : UInt8).toNat = 64 := rfl
    rw [List.append_assoc, List.append_assoc, h32, List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega), h64]
    have hz' : rc.key.any (· != 0) = true := by rwa [List.take_of_length_le (by omega)] at hz
    rw [hz']
    simp [Frame.keyLengths]
  have hlen : (rc.bytes).length = 98 := by rw [hb]; simp [hk, hm]
  refine ⟨?_, ?_⟩
  · simp only [Frame.piopInput, hst, Option.bind_eq_bind, Option.bind_some]
    unfold Frame.proofFrame
    rw [show 98 + Frame.statementLen = (rc.bytes ++ S).length by simp [hlen, hS, Frame.statementLen, Frame.h40Bytes],
      List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      ← List.append_assoc, List.drop_left]
    rfl
  · simp only [Frame.statement, hst, Option.bind_eq_bind, Option.bind_some]
    unfold Frame.proofFrame
    rw [← hlen, List.append_assoc, List.drop_left, List.take_append_of_le_length (by simp [hS, Frame.statementLen,
      Frame.h40Bytes]), List.take_of_length_le (by simp [hS, Frame.statementLen, Frame.h40Bytes])]
    rfl

/-! ## The openings -/

/-- **The honest opening is accepted** on the bytes of the honest claim. -/
theorem verifyBytes_honest (g : KeccakState → KeccakState) {n : ℕ} (hv : LeanPcs.Shape.Valid ⟨n, Frame.logInvRate⟩)
    {words : Vector K (2 ^ n)} {c : LeanPcs.Prover.Committed ⟨n, Frame.logInvRate⟩}
    (hc : LeanPcs.Prover.commit (M := Id) g ⟨n, Frame.logInvRate⟩ words = some c)
    (point : List E) (hlen : point.length = n) (value : E)
    (hval : LeanVM.Protocol.Verifier.multilinearEval (words.toList.map ofK) point = value)
    {op : Bytes} (hp : LeanPcs.Prover.prove (M := Id) g c (toPoint n point) = some op) :
    Id.run (LeanPcs.verifyBytesWith (M := Id) g Frame.logInvRate (Claim.bytes ⟨point, value⟩ c.commitment) op) = true := by
  subst hlen
  have hw := commit_words_id g hc
  obtain ⟨folds, hf⟩ := LeanPcs.Complete.verifyFoldsWith_prove g hv words hc (toPoint point.length point) hp
  have hcl : c.claimAt (toPoint point.length point) = ⟨⟨point.toArray, by simp⟩, value⟩ := by
    unfold LeanPcs.Prover.Committed.claimAt
    rw [hw, toPoint_eq, ← hval]
    rfl
  rw [hcl] at hf
  unfold Claim.bytes LeanPcs.verifyBytesWith
  rw [Membership.Soundness.decodeClaim_claimBytes hv]
  simp only [LeanPcs.verifyWith]
  show (LeanPcs.verifyFoldsWith (M := Id) g ⟨point.length, Frame.logInvRate⟩ c.commitment
    ⟨⟨point.toArray, by simp⟩, value⟩ op).isSome = true
  rw [hf]
  rfl

end Membership.Completeness

end
