/-
  LeanPcs.Protocol.ToArkLib.Whir.JohnsonCount

  The Johnson count `jl n a r` in natural numbers, the list bound `listBound n a r` (one in the
  unique-decoding regime), and the bounds for set systems in that form.
-/

module

import ArkLib.Data.Finset.PairwiseIntersection
public import Mathlib.Data.Fintype.Card

/-!
# The Johnson count

Annex B of leanVM's specification, `thm:johnson-general`, in integer form:

* `jl n a r = ⌊n (a - r) / (a² - n r)⌋`;
* `card_le_jl`: a family of sets of at least `a` points of an `n`-set, meeting pairwise in at most
  `r` points, has at most `jl n a r` members when `a² > n r`: ArkLib's Cauchy-Schwarz incidence
  count `Finset.card_mul_sq_sub_card_mul_le_of_inter_card_le` (`|L| (a² - n r) ≤ n (a - r)`),
  divided.
* `listBound n a r`: `1` when `n + r < 2 a` (the unique-decoding regime: two sets of at least `a`
  points of an `n`-set meet in at least `2 a − n > r` points), `jl n a r` otherwise;
  `card_le_listBound`: the family has at most `listBound n a r` members when `a² > n r`.

It depends on Mathlib and one Mathlib-only ArkLib file, so that the parameters' kernel checks
import little.
-/

namespace LeanPcs.Protocol.Whir

open Finset

@[expose] public section

/-- **The Johnson count** `⌊n (a - r) / (a² - n r)⌋`: at most
this many sets of at least `a` points of an `n`-set meet pairwise in at most `r` points, when
`a² > n r` (`card_le_jl`). -/
def jl (n a r : ℕ) : ℕ := n * (a - r) / (a * a - n * r)

section SetSystem

variable {ι β : Type*} [Fintype ι] [DecidableEq ι]

/-- **Johnson bound, integer form** (Annex B, `thm:johnson-general`): a
family of sets of at least `a` points of an `n`-set, meeting pairwise in at most `r` points, has
at most `jl n a r` members when `a² > n r`. -/
theorem card_le_jl (L : Finset β) (T : β → Finset ι) (a r : ℕ)
    (ha : ∀ b ∈ L, a ≤ (T b).card)
    (hr : ∀ b ∈ L, ∀ b' ∈ L, b ≠ b' → (T b ∩ T b').card ≤ r)
    (hgap : Fintype.card ι * r < a * a) :
    L.card ≤ jl (Fintype.card ι) a r :=
  (Nat.le_div_iff_mul_le (by omega)).mpr
    (Finset.card_mul_sq_sub_card_mul_le_of_inter_card_le L T a r ha hr)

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
