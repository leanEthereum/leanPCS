/-
  LeanPcs.Protocol.ToArkLib.Whir.JohnsonCount

  The list bound `listBound n a r` (one in the unique-decoding regime) and its bound for set
  systems.
-/

module

import ArkLib.Data.Finset.PairwiseIntersection
public import Mathlib.Data.Fintype.Card
public import LeanVM.Protocol.ToArkLib.Whir.JohnsonCount

/-!
# The list bound

Annex B of leanVM's specification, `thm:johnson-general`, in integer form, on the Johnson count
`jl n a r` of `LeanVM.Protocol.ToArkLib.Whir.JohnsonCount`:

* `listBound n a r`: `1` when `n + r < 2 a` (the unique-decoding regime: two sets of at least `a`
  points of an `n`-set meet in at least `2 a − n > r` points), `jl n a r` otherwise;
* `card_le_listBound`: a family of sets of at least `a` points of an `n`-set, meeting pairwise in
  at most `r` points, has at most `listBound n a r` members when `a² > n r`.
-/

namespace LeanPcs.Protocol.Whir
open LeanVM.Protocol LeanVM.Protocol.Whir

open Finset

@[expose] public section

section SetSystem

variable {ι β : Type*} [Fintype ι] [DecidableEq ι]

/-- **The list bound**: `1` in the unique-decoding regime `n + r < 2 a`, the Johnson count
`jl n a r` otherwise. -/
def listBound (n a r : ℕ) : ℕ := if n + r < 2 * a then 1 else jl n a r

/-- **The list bound for set systems**: a family of sets of at least `a` points of an `n`-set,
meeting pairwise in at most `r` points, has at most `listBound n a r` members when `a² > n r`. In
the unique-decoding regime `n + r < 2 a` two distinct members would meet in at least
`2 a − n > r` points, so there is at most one. -/
theorem card_le_listBound (L : Finset β) (T : β → Finset ι) (a r : ℕ)
    (ha : ∀ b ∈ L, a ≤ (T b).card)
    (hr : ∀ b ∈ L, ∀ b' ∈ L, b ≠ b' → (T b ∩ T b').card ≤ r)
    (hgap : Fintype.card ι * r < a * a) :
    L.card ≤ listBound (Fintype.card ι) a r := by
  unfold listBound
  split_ifs with hud
  · refine Finset.card_le_one.mpr fun b hb b' hb' ↦ ?_
    by_contra hne
    have hu := Finset.card_union_add_card_inter (T b) (T b')
    have hU := Finset.card_le_univ (T b ∪ T b')
    have h1 := ha b hb
    have h2 := ha b' hb'
    have h3 := hr b hb b' hb' hne
    omega
  · exact card_le_jl L T a r ha hr hgap

end SetSystem

end
end LeanPcs.Protocol.Whir
