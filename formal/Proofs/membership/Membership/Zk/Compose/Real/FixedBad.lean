-- New here: the deployed prover's fixed degenerate answers: a Keccak-256 challenge in `K` or a SHAKE256-320 one in a
-- fixed set.
module

public import Membership.Soundness.ChainBad

/-!
# The fixed degenerate answers

`fixedBad S`: the answers whose Keccak-256 challenge (`PcsUse.Chain.chalOf`, an out-of-domain coordinate) lies in
`K`, or whose SHAKE256-320 challenge (`PcsUse.ShakeChain.chalOf`, the chain's) lies in `S`: at most
`(2^64 + |S|) · 2^128` digests (`card_fixedBad_le`).
-/

@[expose] public section

namespace Membership.Zk.Compose

open Spec Spec.Field
open PcsUse (Evals BadSet)
open Spec.LeanPcs (Digest320 inK)

-- The digests' finite type is a large computation: never unfold it.
attribute [local irreducible] LeanPcs.Protocol.Compile.instFintypeDigest instFintypeVector

/-- **The answers whose challenge lies in a fixed set**: a Keccak-256 challenge in `K`, or a SHAKE256-320 challenge in
`S`. -/
def fixedBad (S : Finset E) : BadSet := fun _ _ d ↦
  inK (PcsUse.Chain.chalOf d) = true ∨ PcsUse.ShakeChain.chalOf d ∈ S

open Classical in
/-- **The answers of Keccak-256 challenges in a set**: `2^128` a challenge. -/
theorem card_kChalOf_mem_le (S : E → Prop) :
    (Finset.univ.filter fun d : Digest320 ↦ S (PcsUse.Chain.chalOf d)).card ≤
      (Finset.univ.filter S).card * 2 ^ 128 := by
  calc _ ≤ ((Finset.univ.filter S).biUnion fun e ↦
          Finset.univ.filter fun d : Digest320 ↦ PcsUse.Chain.chalOf d = e).card :=
        Finset.card_le_card fun d hd ↦ Finset.mem_biUnion.mpr ⟨PcsUse.Chain.chalOf d,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    _ ≤ ∑ e ∈ Finset.univ.filter S, (Finset.univ.filter fun d : Digest320 ↦ PcsUse.Chain.chalOf d = e).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ Finset.univ.filter S, 2 ^ 128 := Finset.sum_le_sum fun e _ ↦ PcsUse.Chain.card_chalOf_eq_le e
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

open Classical in
/-- **At most `(2^64 + |S|) · 2^128` of them.** -/
theorem card_fixedBad_le (S : Finset E) (H : Evals) (m : Bytes) :
    Fintype.card {d // fixedBad S H m d} ≤ (2 ^ 64 + S.card) * 2 ^ 128 := by
  have e : Finset.univ.filter (fixedBad S H m) = Finset.univ.filter fun d : Digest320 ↦
      inK (PcsUse.Chain.chalOf d) = true ∨ PcsUse.ShakeChain.chalOf d ∈ S :=
    Finset.filter_congr fun _ _ ↦ Iff.rfl
  rw [Fintype.card_subtype, e]
  refine (PcsUse.Chain.card_filter_or (fun d : Digest320 ↦ inK (PcsUse.Chain.chalOf d) = true)
    (fun d ↦ PcsUse.ShakeChain.chalOf d ∈ S)).trans ?_
  have h1 := card_kChalOf_mem_le fun e ↦ inK e = true
  have h2 := Membership.Soundness.card_chalOf_mem_le fun e ↦ e ∈ S
  have hK : (Finset.univ.filter fun e : E ↦ inK e = true).card ≤ 2 ^ 64 := by
    convert LeanPcs.Zk.card_filter_inK_le
  have hS : (Finset.univ.filter fun e : E ↦ e ∈ S).card ≤ S.card :=
    Finset.card_le_card fun e he ↦ (Finset.mem_filter.mp he).2
  rw [add_mul]
  refine add_le_add ?_ ?_
  · have := h1.trans (Nat.mul_le_mul_right (2 ^ 128) (le_trans (le_of_eq (by congr)) hK))
    convert this using 2
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · have := h2.trans (Nat.mul_le_mul_right (2 ^ 128) (le_trans (le_of_eq (by congr)) hS))
    convert this using 2
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]

end Membership.Zk.Compose

end
