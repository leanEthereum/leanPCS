module

public import PcsUse.Multi
public import LeanVM.Pcs.OpenPruned
import LeanVM.Facts.Lanes

/-!
# A claim's bytes decode to the claim

`decodeClaim_claimBytes`: leanPCS's verifier on bytes (`LeanPcs.verifyBytesWith`) decodes a
claim's bytes (`LeanPcs.claimBytes`, `Spec.Frame.claimBytes`) to the claim, at a valid shape, so
on a claim's bytes it is the verifier on the claim (`verifyBytesWith_claimBytes`), and a claim's
bytes are extracted (`ClaimExtracted`) exactly when the claim holds of the extracted words
(`claimExtracted_claimBytes_iff`). `elementOfBytes_elementBytes`: an element is read back off its
24 bytes.
-/

@[expose] public section

namespace PcsUse

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanPcs

/-- The `k`-th lane of words' bytes, more bytes after them. -/
theorem littleEndianLane_flatMap_wordBytes : ∀ (ws : List UInt64) (rest : Bytes) (k : ℕ)
    (hk : k < ws.length), littleEndianLane (ws.flatMap wordBytes ++ rest) k = ws[k]
  | w :: ws, rest, 0, _ => by
    rw [List.flatMap_cons, List.append_assoc, littleEndianLane_wordBytes_append]
    rfl
  | w :: ws, rest, k + 1, hk => by
    rw [littleEndianLane_eq_drop, List.flatMap_cons, List.append_assoc,
      show 8 * (k + 1) = (wordBytes w).length + 8 * k by rw [wordBytes_length]; ring,
      ← List.drop_drop, List.drop_left, ← littleEndianLane_eq_drop,
      littleEndianLane_flatMap_wordBytes ws rest k (by simpa using hk)]
    rfl

/-- **An element is read back off its 24 bytes.** -/
theorem elementOfBytes_elementBytes (x : E) : elementOfBytes (elementBytes x) = x := by
  have hb : (elementBytes x).reverse = [x.c0.lane, x.c1.lane, x.c2.lane].flatMap wordBytes ++ [] := by
    simp [elementBytes, E.toBytes, K.toBytes, E.limb]
  unfold elementOfBytes
  rw [hb]
  dsimp only
  rw [littleEndianLane_flatMap_wordBytes _ _ 0 (by simp),
    littleEndianLane_flatMap_wordBytes _ _ 1 (by simp),
    littleEndianLane_flatMap_wordBytes _ _ 2 (by simp)]
  rfl

/-- An element has 24 bytes. -/
theorem length_elementBytes (x : E) : (elementBytes x).length = 24 := by
  simp [elementBytes, E.toBytes, K.toBytes, wordBytes_length]

/-- The `j`-th 24 bytes of elements' bytes, more bytes after them. -/
theorem take_drop_flatMap_elementBytes : ∀ (l : List E) (tail : Bytes) (j : ℕ) (hj : j < l.length),
    ((l.flatMap elementBytes ++ tail).drop (24 * j)).take 24 = elementBytes l[j]
  | x :: l, tail, 0, _ => by
    rw [List.flatMap_cons, List.append_assoc, Nat.mul_zero, List.drop_zero,
      List.take_left' (length_elementBytes x)]
    rfl
  | x :: l, tail, j + 1, hj => by
    rw [List.flatMap_cons, List.append_assoc,
      show 24 * (j + 1) = (elementBytes x).length + 24 * j by rw [length_elementBytes]; ring,
      ← List.drop_drop, List.drop_left, take_drop_flatMap_elementBytes l tail j (by simpa using hj)]
    rfl

/-- **A claim's bytes decode to the claim**, at a valid shape. -/
theorem decodeClaim_claimBytes {shape : LeanPcs.Shape} (hv : shape.Valid) (c : Commitment)
    (claim : PcsClaim shape.n) :
    decodeClaim shape.logInvRate (claimBytes shape c claim) = some ⟨shape, c, claim⟩ := by
  obtain ⟨n, r⟩ := shape
  have hn : n.toUInt8.toNat = n := by
    have := hv.n_lt
    simp only at this
    simpa [Nat.toUInt8, UInt8.toNat_ofNat] using Nat.mod_eq_of_lt this
  have hbytes : claimBytes ⟨n, r⟩ c claim = version.toUInt8 :: n.toUInt8 ::
      (digestBytes c.root ++ (elementBytes c.oodValue ++
        (claim.point.toList.flatMap elementBytes ++ elementBytes claim.value))) := by
    simp [claimBytes, Commitment.bytes, List.append_assoc]
  have htake : takeBytes 40 (digestBytes c.root ++ (elementBytes c.oodValue ++
      (claim.point.toList.flatMap elementBytes ++ elementBytes claim.value))) =
      some (digestBytes c.root, elementBytes c.oodValue ++
        (claim.point.toList.flatMap elementBytes ++ elementBytes claim.value)) := by
    unfold takeBytes
    rw [ite_eq_left (by simp [LeanPcs.digestBytes_length]),
      List.take_left' (LeanPcs.digestBytes_length _), List.drop_left' (LeanPcs.digestBytes_length _)]
  have hlen : (claim.point.toList.flatMap elementBytes).length = 24 * n := by
    rw [List.length_flatMap]
    simp [length_elementBytes, mul_comm]
  have e0 : elementOfBytes (((elementBytes c.oodValue ++ (claim.point.toList.flatMap elementBytes ++
      elementBytes claim.value)).drop (24 * 0)).take 24) = c.oodValue := by
    rw [Nat.mul_zero, List.drop_zero, List.take_left' (length_elementBytes _),
      elementOfBytes_elementBytes]
  have ej : ∀ j : Fin n, elementOfBytes (((elementBytes c.oodValue ++
      (claim.point.toList.flatMap elementBytes ++ elementBytes claim.value)).drop
        (24 * (j + 1))).take 24) = claim.point[j] := fun j ↦ by
    rw [show 24 * ((j : ℕ) + 1) = (elementBytes c.oodValue).length + 24 * j by
        rw [length_elementBytes]; ring, ← List.drop_drop, List.drop_left,
      take_drop_flatMap_elementBytes _ _ j (by simp), elementOfBytes_elementBytes]
    simp
  have ev : elementOfBytes (((elementBytes c.oodValue ++
      (claim.point.toList.flatMap elementBytes ++ elementBytes claim.value)).drop
        (24 * (n + 1))).take 24) = claim.value := by
    rw [show 24 * (n + 1) = (elementBytes c.oodValue).length +
        (claim.point.toList.flatMap elementBytes).length by rw [length_elementBytes, hlen]; ring,
      ← List.drop_drop, List.drop_left, List.drop_left,
      List.take_of_length_le (le_of_eq (length_elementBytes _)), elementOfBytes_elementBytes]
  unfold decodeClaim
  rw [hbytes]
  simp only [htake, Option.pure_def, Option.bind_eq_bind, Option.bind]
  rw [hn]
  simp only [e0, ej, ev, digestOfBytes_digestBytes]
  rw [← hbytes]
  simp [hv, guard]

/-- **leanPCS's verifier on a claim's bytes is the verifier on the claim**, at a valid shape. -/
theorem verifyBytesWith_claimBytes {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    {shape : LeanPcs.Shape} (hv : shape.Valid) (c : Commitment) (claim : PcsClaim shape.n)
    (proof : Bytes) :
    verifyBytesWith π shape.logInvRate (claimBytes shape c claim) proof =
      verifyWith π shape c claim proof :=
  verifyBytesWith_of_decode π (decodeClaim_claimBytes hv c claim)

/-- **A claim's bytes are extracted exactly when the claim holds of the extracted words**, at a
valid shape of leanPCS's rate. -/
theorem claimExtracted_claimBytes_iff (extractor : CommitmentExtractor) (log : Rpm.Log)
    {shape : LeanPcs.Shape} (hv : shape.Valid) (hr : shape.logInvRate = Spec.Frame.logInvRate)
    (c : Commitment) (claim : PcsClaim shape.n) :
    ClaimExtracted extractor log (claimBytes shape c claim) ↔
      ∃ words, extractor shape c log = some words ∧ claim.Holds words := by
  have hd := decodeClaim_claimBytes hv c claim
  rw [hr] at hd
  refine ⟨fun h ↦ h _ hd, fun h d hd' ↦ ?_⟩
  rw [Option.mem_def, hd] at hd'
  cases hd'
  exact h

end PcsUse

/-- info: 'PcsUse.decodeClaim_claimBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsUse.decodeClaim_claimBytes

end
