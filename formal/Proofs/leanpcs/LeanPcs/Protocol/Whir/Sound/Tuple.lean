/-
  LeanPcs.Protocol.Whir.Sound.Tuple

  The Johnson count of a list of polynomial tuples, in the form of the list bound.
-/

module

public import LeanVM.Protocol.Whir.Sound.Sumcheck
public import LeanVM.Protocol.Whir.NovelBasis
public import LeanVM.Protocol.Whir.NovelSpan
public import Mathlib.Algebra.Polynomial.Div
public import LeanPcs.Protocol.ToArkLib.Whir.JohnsonCount
import Cslib.Tactic.Membership
import ToCslib.Data.Fin.Cases
public import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.FieldDivision
public import LeanVM.Protocol.Whir.Sound.Tuple

/-!
# The list bound of a list of tuples

Annex B of leanVM's specification, `thm:johnson-interleaved`, on the tuples of
`LeanVM.Protocol.Whir.Sound.Tuple`: `card_tlist_le_listBound` says that `tlist dom Q a d` has at
most `listBound n a d` members when `a² > n d` (one in the unique-decoding regime `n + d < 2 a`).
-/

namespace LeanPcs.Protocol.Whir.Sound
open LeanVM.Protocol LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters Polynomial Finset

@[expose] public section

variable {n : ℕ} {ρ : Type} [Fintype ρ]

/-- **The list bound of a list**: with `a² > n d`, at most `listBound n a d` tuples (the Johnson
count, or one in the unique-decoding regime `n + d < 2 a`). -/
theorem card_tlist_le_listBound (dom : Fin n ↪ E) (Q : ρ → Fin n → E) (a d : ℕ)
    (hgap : n * d < a * a) : (tlist dom Q a d).card ≤ listBound n a d := by
  classical
  have h := card_le_listBound (tlist dom Q a d) (fun U ↦ agreeT dom U Q) a d
    (fun U hU ↦ ((mem_tlist _ _ _ _ U).mp hU).2)
    (fun U hU V hV hne ↦ card_agreeT_inter_le dom ((mem_tlist _ _ _ _ U).mp hU).1
      ((mem_tlist _ _ _ _ V).mp hV).1 hne Q) (by simpa using hgap)
  simpa using h

end
end LeanPcs.Protocol.Whir.Sound
