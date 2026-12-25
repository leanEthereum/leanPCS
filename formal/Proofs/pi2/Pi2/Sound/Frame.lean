module

public import Pi2.Sound.View

/-!
# The frame's bytes, as π2's verifier reads them

Where the PIOP's input names π2's resolved claim (`publicInputOf` of its first `66` bytes), the frame's transcript is
the input past the claim and the frame's public input is the claim's message (`frame_parts`); and at an instance
reading three claim hashes, `W`'s commitment the transcript names is its root's `40` bytes after the hashes and its
answer after them (`witnessCommitment_eq`).
-/

@[expose] public section

namespace Pi2.Sound

open Spec Spec.Field Spec.LeanIsa Spec.Pi2

/-- A claim giving a public input has the expected lengths, and `P` is its message. -/
theorem publicInputOf_spec {claim P : Bytes} (h : publicInputOf claim = some P) :
    claim.length = claimBytesLen ∧ (claim.headD 0).toNat = keyBytes ∧ (claim.getD 1 0).toNat = msgBytes ∧
      P = claim.drop (2 + keyBytes) := by
  unfold publicInputOf at h
  rcases claim with _ | ⟨k, _ | ⟨m, rest⟩⟩
  · cases h
  · cases h
  · dsimp only at h
    split_ifs at h with hc
    cases h
    exact ⟨hc.1, hc.2.1, hc.2.2.1, rfl⟩

/-- **The frame's parts where the PIOP's input names π2's claim**: the transcript is the input past the claim, the
public input the claim's message, of `32` bytes. -/
theorem frame_parts {data input P : Bytes} (hin : Spec.Frame.piopInput data = some input)
    (hp : publicInputOf (input.take claimBytesLen) = some P) :
    Spec.Frame.transcript data = some (input.drop claimBytesLen) ∧
      Security.Recursion.publicInputOf data = P ∧ P.length = 32 := by
  obtain ⟨hlen, hk, hm, hP⟩ := publicInputOf_spec hp
  unfold Spec.Frame.piopInput at hin
  rcases hs : Spec.Frame.proofStart data with _ | e
  · rw [hs] at hin; cases hin
  rw [hs] at hin
  have hin' : data.take e ++ data.drop (e + Spec.Frame.statementLen) = input := by simpa using hin
  subst hin'
  obtain ⟨k, m, rest, hD⟩ : ∃ k m rest, data = k :: m :: rest := by
    unfold Spec.Frame.proofStart at hs
    rcases data with _ | ⟨k, _ | ⟨m, rest⟩⟩
    · cases hs
    · cases hs
    · exact ⟨k, m, rest, rfl⟩
  have hs' := hs
  rw [hD] at hs'
  unfold Spec.Frame.proofStart at hs'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs'
  split_ifs at hs' with hc
  cases hs'
  have hl := hc.1.2
  simp only [List.length_cons, Spec.Frame.statementLen, Spec.Frame.h40Bytes] at hl
  -- the claim's first two bytes are the frame's
  have hcl : ((k :: m :: rest).take (2 + k.toNat + m.toNat) ++ (k :: m :: rest).drop
      (2 + k.toNat + m.toNat + Spec.Frame.statementLen)).take claimBytesLen =
        k :: m :: ((rest.take (k.toNat + m.toNat) ++ rest.drop (k.toNat + m.toNat + Spec.Frame.statementLen)).take
          (claimBytesLen - 2)) := by
    rw [show 2 + k.toNat + m.toNat = (k.toNat + m.toNat) + 1 + 1 by omega,
      show (k.toNat + m.toNat) + 1 + 1 + Spec.Frame.statementLen =
        (k.toNat + m.toNat + Spec.Frame.statementLen) + 1 + 1 by omega]
    rfl
  rw [hD, hcl] at hk hm
  simp only [List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, keyBytes, msgBytes] at hk hm
  have he : 2 + k.toNat + m.toNat = 66 := by omega
  rw [he] at hs hP ⊢
  have hlen' : 106 ≤ data.length := by rw [hD]; simp only [List.length_cons]; omega
  have ht : (data.take 66).length = 66 := by simp; omega
  have hst : Spec.Frame.statementLen = 40 := rfl
  rw [hst] at hP ⊢
  have hcb : claimBytesLen = 66 := rfl
  have hkb : keyBytes = 32 := rfl
  rw [hcb, hkb, List.take_left' ht, List.drop_take] at hP
  have hrc : Spec.Frame.resolvedClaim data = some ⟨(data.drop 2).take 32, (data.drop 34).take 32⟩ := by
    simp only [Spec.Frame.resolvedClaim, hs, Option.bind_eq_bind, Option.bind_some]
    rw [hD]
    simp [hk]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Spec.Frame.transcript, hs, Option.bind_eq_bind, Option.bind_some]
    rw [hcb, List.drop_left' ht, hst]
    rfl
  · simp only [Security.Recursion.publicInputOf, hrc, Option.map_some, Option.getD_some, hP]
  · rw [hP, List.length_take, List.length_drop]
    omega

/-- `W`'s commitment from the first reads: its root's two parts and its answer, after the three hashes. -/
def commitOfChunks : List Bytes → Option Spec.LeanPcs.Commitment
  | [_, _, _, h, t, o] => some ⟨Spec.LeanPcs.digestOfBytes (h ++ t), Pi1.scalarOfBytes o⟩
  | _ => none

/-- **`W`'s commitment a transcript names**, at an instance reading three claim hashes: the root's `40` bytes after
the hashes, its answer after them. -/
theorem witnessCommitment_eq (inst : Instance) (hr : inst.spec.reads = [.hash, .hash, .hash]) (s : Bytes)
    (hs : 184 ≤ s.length) :
    inst.witnessCommitment s =
      some ⟨Spec.LeanPcs.digestOfBytes (slice s 120 136 ++ slice s 136 160), Pi1.scalarOfBytes (slice s 160 184)⟩ := by
  have hread : (do
      let _ ← readPublic (m := Id) inst.spec.reads []
      let (_, root) ← nextRoot
      return (⟨Spec.LeanPcs.digestOfBytes root, ← nextScalar⟩ : Spec.LeanPcs.Commitment) : ChanM Id
        Spec.LeanPcs.Commitment) =
      (do let bs ← takes [40, 40, 40, 16, 24, 24]; Pi2.Piop.liftOpt (commitOfChunks bs)) := by
    rw [hr]
    simp only [readPublic, List.foldlM_cons, List.foldlM_nil, nextRoot, nextScalar, takes, List.mapM_cons,
      List.mapM_nil, bind_assoc, pure_bind, commitOfChunks, Pi2.Piop.liftOpt]
  unfold Instance.witnessCommitment
  simp only
  rw [hread]
  show (Option.map Prod.fst <$> runC _ (Chan.init [] s) : Id _) = _
  rw [runC_bind, runC_takes _ _ (Nat.zero_le _)]
  simp only [Chan.init, List.sum_cons, List.sum_nil,
    show 0 + (40 + (40 + (40 + (16 + (24 + (24 + 0)))))) ≤ s.length by omega, ↓reduceIte, pure_bind]
  simp [chunks, commitOfChunks, runC_liftOpt]
  rfl

end Pi2.Sound

end
