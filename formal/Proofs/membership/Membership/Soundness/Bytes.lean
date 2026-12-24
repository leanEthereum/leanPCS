module

public import Base.Keccak.Bytes
public import LeanVM.Pcs.OpenPruned

/-!
# A claim's bytes decode to the claim

`LeanPcs.decodeClaim` reads a claim's bytes (`LeanPcs.claimBytes`) back: at a valid shape, the bytes of a claim on a
commitment decode to that shape, commitment and claim (`decodeClaim_claimBytes`). So the frame's claims, the bytes
the PIOP contract returns, are the claims it computed, as leanPCS's verifier reads them.
-/

@[expose] public section

namespace Membership.Soundness

open Spec LeanVM.Parameters

/-- The `k`-th element of elements' bytes. -/
theorem element_flatMap (xs : List E) (k : Nat) (hk : k < xs.length) :
    LeanPcs.elementOfBytes (((xs.flatMap LeanPcs.elementBytes).drop (24 * k)).take 24) = xs[k] := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    rw [List.flatMap_cons]
    rcases k with _ | k
    · rw [Nat.mul_zero, List.drop_zero, List.take_append_of_le_length (by rw [LeanPcs.length_elementBytes]),
        List.take_of_length_le (by rw [LeanPcs.length_elementBytes])]
      exact Base.Keccak.elementOfBytes_elementBytes x
    · rw [show 24 * (k + 1) = (LeanPcs.elementBytes x).length + 24 * k by rw [LeanPcs.length_elementBytes]; ring,
        ← List.drop_drop, List.drop_left]
      exact ih k (by simpa using hk)

/-- **A claim's bytes decode to the claim**, at a valid shape. -/
theorem decodeClaim_claimBytes {shape : LeanPcs.Shape} (hv : shape.Valid) (c : LeanPcs.Commitment)
    (cl : LeanPcs.PcsClaim shape.n) :
    LeanPcs.decodeClaim shape.logInvRate (LeanPcs.claimBytes shape c cl) = some ⟨shape, c, cl⟩ := by
  obtain ⟨n, r⟩ := shape
  have hn : n.toUInt8.toNat = n := by
    have : n ≤ 32 := hv.2.1
    interval_cases n <;> rfl
  have hvalid := hv
  dsimp only at cl ⊢
  set xs : List E := c.oodValue :: (cl.point.toList ++ [cl.value]) with hxs
  have hrest : c.bytes ++ cl.point.toList.flatMap LeanPcs.elementBytes ++ LeanPcs.elementBytes cl.value =
      LeanPcs.digestBytes c.root ++ xs.flatMap LeanPcs.elementBytes := by
    simp [hxs, LeanPcs.Commitment.bytes, List.flatMap_append]
  have hlen40 : (LeanPcs.digestBytes c.root).length = 40 := LeanPcs.digestBytes_length c.root
  have htake : LeanVM.Protocol.Compile.takeBytes 40 (LeanPcs.digestBytes c.root ++ xs.flatMap LeanPcs.elementBytes) =
      some (LeanPcs.digestBytes c.root, xs.flatMap LeanPcs.elementBytes) := by
    unfold LeanVM.Protocol.Compile.takeBytes
    simp [hlen40, List.take_left', List.drop_left']
  have hel : ∀ k (hk : k < xs.length), LeanPcs.elementOfBytes
      (((xs.flatMap LeanPcs.elementBytes).drop (24 * k)).take 24) = xs[k] := element_flatMap xs
  have hxlen : xs.length = n + 2 := by simp [hxs]
  have hb : LeanPcs.claimBytes ⟨n, r⟩ c cl = LeanPcs.version.toUInt8 :: n.toUInt8 ::
      (LeanPcs.digestBytes c.root ++ xs.flatMap LeanPcs.elementBytes) := by
    rw [← hrest]
    simp [LeanPcs.claimBytes]
  rw [hb]
  unfold LeanPcs.decodeClaim
  simp only [htake]
  dsimp only [bind, Option.bind]
  generalize hm : n.toUInt8.toNat = m
  have hmn : m = n := hm ▸ hn
  subst hmn
  have hc : (⟨LeanPcs.digestOfBytes (LeanPcs.digestBytes c.root),
      LeanPcs.elementOfBytes (((xs.flatMap LeanPcs.elementBytes).drop (24 * 0)).take 24)⟩ : LeanPcs.Commitment) =
      c := by
    rw [LeanPcs.digestOfBytes_digestBytes, hel 0 (by omega)]
    rfl
  have hcl : (⟨Vector.ofFn fun j : Fin m ↦
        LeanPcs.elementOfBytes (((xs.flatMap LeanPcs.elementBytes).drop (24 * (j + 1))).take 24),
      LeanPcs.elementOfBytes (((xs.flatMap LeanPcs.elementBytes).drop (24 * (m + 1))).take 24)⟩ :
        LeanPcs.PcsClaim m) = cl := by
    obtain ⟨point, value⟩ := cl
    congr 1
    · refine Vector.ext fun j hj ↦ ?_
      rw [Vector.getElem_ofFn, hel (j + 1) (by omega)]
      simp [hxs, hj]
    · rw [hel (m + 1) (by omega)]
      simp [hxs]
  rw [hc, hcl, ← hb]
  simp [guard, hvalid]

end Membership.Soundness

/-- info: 'Membership.Soundness.decodeClaim_claimBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.decodeClaim_claimBytes

end
