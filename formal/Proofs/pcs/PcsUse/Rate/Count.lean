-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Moved here from `Pi1/Sound/Rate` (π1's, now
-- every chain's wide draws).
module

public import PcsUse.Rate.Defs
public import PcsUse.ChainBytes
public import PcsUse.TranscriptChain

/-!
# Counting rate blocks by their challenges

A wide draw of `count ≤ 5` challenges reads them from disjoint 24-byte windows of the rate, bytes `16 + 24 k` to
`40 + 24 k` (`chalAtRate`), each read as a scalar of `E` injectively (`PcsUse.ChainBytes.scalarBytes_scalarOfBytes`). So
a rate block is its challenges and its other `136 − 24 count` bytes, and **`card_chals_le`**
(`PcsUse.TranscriptChain.card_chalsAt_le`): the rate blocks whose challenges fall in a set of `c` tuples are at most
`c · 2^(1088 − 192 count)`. With `freshRate_le`, a wide draw falls in a set of `c` tuples of `E^count` with probability
at most `Q · c · 2^(1088 − 192 count) / 2^1088 + Q²/2^508`, `Q · c / 2^(192 count)` up to the collision term.
-/

@[expose] public section

/- The enumerations of the byte vectors must never be unfolded by unification. -/
attribute [local irreducible] instFintypeVector

namespace PcsUse.Rate

open LeanPcs LeanVM.Parameters LeanPcs.Protocol LeanPcs.Protocol.Compile LeanVM.Protocol.Compile LeanPcs.Protocol.Rpm
  LeanVM.Protocol

/-- The challenges of a wide draw of `count`, read off a rate block. -/
def chalsOf (count : ℕ) (a : RateAns) : List E := (List.range count).map (chalAtRate a)

/-- A rate block is its 136 bytes. -/
theorem rateOf_injective : Function.Injective rateOf := by
  intro a a' h
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
  exact Prod.ext (Vector.toList_inj.mp h1) (Vector.toList_inj.mp h2)

open Classical in
/-- **The rate blocks whose `count ≤ 5` challenges fall in a set of `c` tuples are at most
`c · 2^(1088 − 192 count)`.** -/
theorem card_chals_le {count : ℕ} (hc : count ≤ 5) (S : Finset (List E)) :
    (Finset.univ.filter fun a : RateAns ↦ chalsOf count a ∈ S).card ≤ S.card * 2 ^ (1088 - 192 * count) := by
  have h := PcsUse.TranscriptChain.card_chalsAt_le (rd := Spec.Chain.scalarOfBytes) (fun L L' hL hL' h ↦ by
    rw [← PcsUse.ChainBytes.scalarBytes_scalarOfBytes hL, ← PcsUse.ChainBytes.scalarBytes_scalarOfBytes hL', h])
    rateOf_injective length_rateOf (o := 16) (c := count) (by omega) S
  rwa [show 8 * (136 - 24 * count) = 1088 - 192 * count by omega] at h

end PcsUse.Rate

end
