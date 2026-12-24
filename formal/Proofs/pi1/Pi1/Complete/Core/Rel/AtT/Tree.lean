-- New here: the heap's tree relation at `t` (completeness, the identities at `t`).
module

public import Pi1.Complete.Core.Rel.AtT.Chunks

/-!
# The heap's tree relation at `t`

The verifier's tree relation (`heapRelationsE`): `w_1 T(S(t)) + w_1 T(t) T(t + 1) + w_h Q_0(t) + w_h² q_(2^h) = 0`,
the heap `T` read at the digits of `S(t)` (`(w.drop 1).take h`) and of `t + 1` (the first digit plus one), the tree
quotient's two chunks (`[h, 0]`: `Q_0` its first `2^h` coefficients, `q_(2^h)` its last). It holds at every `t` when
the tree quotient is exact, `w_1 (T ∘ S + T · T ∘ (X + 1)) = Q · w_h` with `Q = nov 0 N q` of `2^h + 1`
coefficients (**`tree_holds`**).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset Polynomial QuotientSecurity

namespace Pi1.Complete.Core.AtT

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Pi1.Sound.Code Pi1.Complete.Core.Values
open Membership.Completeness.Novel (nov nov_split nov_extend nov_single)

/-- The tree's numerator `w_1 (T ∘ S + T · T ∘ (X + 1))` of the heap's polynomial `T`. -/
noncomputable def treeNumerator (T : E[X]) : E[X] := digitPoly 1 * (T.comp (digitPoly 1) + T * T.comp (X + 1))

/-- **The tree relation holds at every `t`**: the heap's column read at a point of digits of `x` is `T(x)`, the
tree quotient's first chunk `nov 0 h q`, its second `q (2^h)`, the heap's value `T(t)`, and the quotient exact. -/
theorem tree_holds (st : Stacks) {h n N : ℕ} (hh : 0 < h) (hn : h + 1 ≤ n) (hN : h < N) (t heapValue : E)
    (hv q : ℕ → E)
    (hH : ∀ (p : List E) (x : E), (∀ l < h, p.getD l 0 = QuotientSecurity.sq^[l] x) → columnAt (st .c2) .heap p = (nov 0 h hv).eval x)
    (hQ0 : ∀ (p : List E) (x : E), (∀ l < h, p.getD l 0 = QuotientSecurity.sq^[l] x) →
      columnAt (st .c2) (.treeQuotient 0) p = (nov 0 h q).eval x)
    (hQ1 : columnAt (st .c2) (.treeQuotient 1) [] = q (2 ^ h))
    (hval : heapValue = (nov 0 h hv).eval t)
    (hq : ∀ a, 2 ^ h + 1 ≤ a → q a = 0)
    (hexact : treeNumerator (nov 0 h hv) = nov 0 N q * digitPoly h) :
    let w := digitsE t n
    let atT := w.take h
    let atS := (w.drop 1).take h
    let atNext := atT.set 0 (atT[0]! + 1)
    RelationHolds st ⟨[term .heap atS w[1]!, term .heap atNext (w[1]! * heapValue),
      term (.treeQuotient 0) atT w[h]!, term (.treeQuotient 1) [] (w[h]! * w[h]!)], 0⟩ := by
  intro w atT atS atNext
  have hc : ∀ j, (Column.heap : Column) ≠ .qflockSlot j := fun _ h ↦ by cases h
  have hc0 : ∀ j, (Column.treeQuotient 0 : Column) ≠ .qflockSlot j := fun _ h ↦ by cases h
  have hc1 : ∀ j, (Column.treeQuotient 1 : Column) ≠ .qflockSlot j := fun _ h ↦ by cases h
  have hw1 : w[1]! = QuotientSecurity.sq t := by
    rw [getElem!_digitsE t (by omega)]; rfl
  have hwh : w[h]! = QuotientSecurity.sq^[h] t := getElem!_digitsE t (by omega)
  have hS : columnAt (st .c2) .heap atS = (nov 0 h hv).eval (QuotientSecurity.sq t) := hH _ _ (shift_digits t hn)
  have hNx : columnAt (st .c2) .heap atNext = (nov 0 h hv).eval (t + 1) := hH _ _ (next_digits t (by omega) hh)
  have hT0 : columnAt (st .c2) (.treeQuotient 0) atT = (nov 0 h q).eval t := hQ0 _ _ (take_digits t (by omega))
  -- `Q = nov 0 h q + w_h q_(2^h)`.
  have hQ : nov 0 N q = nov 0 h q + digitPoly h * C (q (2 ^ h)) := by
    obtain ⟨m, rfl⟩ : ∃ m, N = h + 1 + m := ⟨N - (h + 1), by omega⟩
    have h1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    rw [nov_extend (h + 1) q (fun j hj ↦ hq j (by rw [pow_succ] at hj; omega)) m, nov_split,
      nov_single h (fun j ↦ q (2 ^ h + j)) fun j hj _ ↦ hq (2 ^ h + j) (by omega)]
    simp
  have hev := congrArg (Polynomial.eval t) hexact
  rw [treeNumerator, hQ] at hev
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_comp, digitPoly_eval, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one] at hev
  unfold RelationHolds
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [termValue_term st _ hc, termValue_term st _ hc, termValue_term st _ hc0, termValue_term st _ hc1,
    show (st (Column.heap).commitment) = st .c2 from rfl,
    show (st (Column.treeQuotient 0).commitment) = st .c2 from rfl,
    show (st (Column.treeQuotient 1).commitment) = st .c2 from rfl, hS, hNx, hT0, hQ1, hw1, hwh, hval]
  have hS1 : QuotientSecurity.sq^[1] t = QuotientSecurity.sq t := rfl
  rw [hS1] at hev
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  linear_combination hev + (QuotientSecurity.sq^[h] t * (nov 0 h q).eval t + QuotientSecurity.sq^[h] t * QuotientSecurity.sq^[h] t * q (2 ^ h)) * h2

end Pi1.Complete.Core.AtT

end

/-- info: 'Pi1.Complete.Core.AtT.tree_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.AtT.tree_holds
