-- New here: the deployed prover's fixed degenerate answers: a SHAKE256-320 challenge of the chain in a fixed set.
module

public import Membership.Soundness.ChainBad

/-!
# The fixed degenerate answers

`fixedBad S`: the answers whose SHAKE256-320 challenge (`PcsUse.TranscriptChain.chalOf`, the chain's) lies in `S`: at
most `|S| · 2^128` digests (`card_fixedBad_le`).
-/

@[expose] public section

namespace Membership.Zk.Compose

open Spec Spec.Field
open PcsUse (Evals BadSet)
open Spec.LeanPcs (Digest320)

/-- **The answers whose chain challenge lies in a fixed set** `S`. -/
def fixedBad (S : Finset E) : BadSet := fun _ _ d ↦ PcsUse.TranscriptChain.chalOf d ∈ S

open Classical in
/-- **At most `|S| · 2^128` of them.** -/
theorem card_fixedBad_le (S : Finset E) (H : Evals) (m : Bytes) :
    Fintype.card {d // fixedBad S H m d} ≤ S.card * 2 ^ 128 := by
  rw [Fintype.card_subtype]
  have h := PcsUse.TranscriptChain.card_chalOf_mem_le (fun e ↦ e ∈ S)
  have h2 : (Finset.univ.filter fun e : E ↦ e ∈ S).card ≤ S.card :=
    Finset.card_le_card fun e he ↦ (Finset.mem_filter.mp he).2
  convert h.trans (Nat.mul_le_mul_right _ (by convert h2)) using 3
  exact Iff.rfl

end Membership.Zk.Compose

end
