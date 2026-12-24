-- New here: the verifier's digits of `t` and the novel basis at them (completeness, the identities at `t`).
module

public import Pi1.Complete.Core.Rel.Quot
public import Pi1.Complete.Core.Rel.Values

/-!
# The digits of `t` and the novel basis

The verifier evaluates every column at points made of `t`'s digits `w_l = S^l(t)` (`digitsE`, `S(x) = x² + x`). A
column of novel coefficients `v` read at a point `p` is the multilinear `novelE r v p = Σ_j v_j Π_(bit l of j) p_l`
(the B-coefficient bridge, `Values.mleB_subsetSums`); at the digits of `x` it is the novel-basis polynomial at `x`
(**`novelE_eval`**). The points the verifier builds from the digits are digits again:

* `getD_digitsE`: `w_l = S^l(t)`;
* `S`'s shift (`atS`, the digits from `1`) are the digits of `S(t)`; `t + 1`'s digits are `t`'s but the first
  (`sq_add_one`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset Polynomial QuotientSecurity

namespace Pi1.Complete.Core.AtT

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Pi1.Sound.Code
open Membership.Completeness.Novel (nov basisAt)

/-! ## The digits -/

theorem foldl_succ_fst (next : E → E) : ∀ (n : ℕ) (acc : Array E × E),
    ((List.range n).foldl (fun (acc : Array E × E) _ ↦ (acc.1.push acc.2, next acc.2)) acc) =
      (acc.1 ++ ((List.range n).map fun l ↦ next^[l] acc.2).toArray, next^[n] acc.2)
  | 0, acc => by simp
  | n + 1, acc => by
    rw [List.range_succ, List.foldl_append, foldl_succ_fst next n acc]
    simp only [List.foldl_cons, List.foldl_nil, List.map_append, List.map_cons, List.map_nil,
      Function.iterate_succ_apply', Prod.mk.injEq, and_true]
    apply Array.toList_inj.mp
    simp

/-- The digits as a list: `S^l(t)`, `l < n`. -/
theorem digitsE_eq (t : E) (n : ℕ) : digitsE t n = (List.range n).map fun l ↦ QuotientSecurity.sq^[l] t := by
  unfold digitsE successorsTakeE
  split_ifs with h
  · subst h; rfl
  · rw [foldl_succ_fst (fun w : E ↦ w * w + w)]
    simp only [Array.toList_append, List.nil_append]
    rfl

theorem length_digitsE (t : E) (n : ℕ) : (digitsE t n).length = n := by
  rw [digitsE_eq, List.length_map, List.length_range]

/-- **Digit `l`** is `S^l(t)`. -/
theorem getD_digitsE (t : E) {n l : ℕ} (hl : l < n) : (digitsE t n).getD l 0 = QuotientSecurity.sq^[l] t := by
  rw [digitsE_eq, List.getD_eq_getElem?_getD]
  simp [hl]

theorem getElem!_digitsE (t : E) {n l : ℕ} (hl : l < n) : (digitsE t n)[l]! = QuotientSecurity.sq^[l] t := by
  rw [← getD_digitsE t hl, List.getD_eq_getElem?_getD, getElem!_def]
  rcases (digitsE t n)[l]? <;> rfl

theorem sq_add_one (x : E) : QuotientSecurity.sq (x + 1) = QuotientSecurity.sq x := by
  rw [QuotientSecurity.sq_add, show QuotientSecurity.sq (1 : E) = 0 by unfold QuotientSecurity.sq; rw [mul_one]; exact CharTwo.add_self_eq_zero 1, add_zero]

theorem iterate_sq_add_one (x : E) (l : ℕ) (hl : 0 < l) : QuotientSecurity.sq^[l] (x + 1) = QuotientSecurity.sq^[l] x := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, sq_add_one]

/-! ## The novel basis at a point -/

/-- **A column at a point**: `Σ_(j < 2^r) v_j Π_(l < r, bit l of j) p_l`. -/
def novelE (r : ℕ) (v : ℕ → E) (p : List E) : E :=
  ∑ j ∈ range (2 ^ r), v j * ∏ l ∈ range r, (if j.testBit l then p.getD l 0 else 1)

/-- **At the digits of `x`, the novel-basis polynomial at `x`.** -/
theorem novelE_eval (r : ℕ) (v : ℕ → E) {p : List E} {x : E} (hp : ∀ l < r, p.getD l 0 = QuotientSecurity.sq^[l] x) :
    novelE r v p = (nov 0 r v).eval x := by
  unfold novelE nov basisAt
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun l hl ↦ ?_
  have hl' := Finset.mem_range.mp hl
  split_ifs
  · rw [zero_add, digitPoly_eval, hp l hl']
  · rw [Polynomial.eval_one]

/-- `novelE` reads its point's first `r` coordinates. -/
theorem novelE_congr (r : ℕ) (v : ℕ → E) {p q : List E} (h : ∀ l < r, p.getD l 0 = q.getD l 0) :
    novelE r v p = novelE r v q := by
  unfold novelE
  refine Finset.sum_congr rfl fun j _ ↦ congrArg _ (Finset.prod_congr rfl fun l hl ↦ ?_)
  rw [h l (Finset.mem_range.mp hl)]

/-! ## The verifier's points -/

section Points

variable (t : E) {n : ℕ}

/-- `w.take h` holds the digits of `t`. -/
theorem take_digits {h : ℕ} (hh : h ≤ n) : ∀ l < h, ((digitsE t n).take h).getD l 0 = QuotientSecurity.sq^[l] t := by
  intro l hl
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hl, ← List.getD_eq_getElem?_getD,
    getD_digitsE t (by omega)]

/-- `(w.drop 1).take h` holds the digits of `S(t)`. -/
theorem shift_digits {h : ℕ} (hh : h + 1 ≤ n) : ∀ l < h, (((digitsE t n).drop 1).take h).getD l 0 = QuotientSecurity.sq^[l] (QuotientSecurity.sq t) := by
  intro l hl
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hl, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
    getD_digitsE t (by omega), add_comm, Function.iterate_succ_apply]

/-- `w.take h` with its first coordinate plus one holds the digits of `t + 1`. -/
theorem next_digits {h : ℕ} (hh : h ≤ n) (h0 : 0 < h) :
    ∀ l < h, (((digitsE t n).take h).set 0 (((digitsE t n).take h)[0]! + 1)).getD l 0 = QuotientSecurity.sq^[l] (t + 1) := by
  intro l hl
  have hlen : ((digitsE t n).take h).length = h := by rw [List.length_take, length_digitsE]; omega
  have h0' : ((digitsE t n).take h)[0]! = t := by
    rw [getElem!_def, List.getElem?_take_of_lt h0, ← getElem!_def, getElem!_digitsE t (by omega)]; rfl
  rw [h0', List.getD_eq_getElem?_getD, List.getElem?_set]
  split_ifs with hl0 hl1
  · subst hl0; simp
  · omega
  · rw [← List.getD_eq_getElem?_getD, take_digits t hh l hl, iterate_sq_add_one t l (by omega)]

end Points

end Pi1.Complete.Core.AtT

end

/-- info: 'Pi1.Complete.Core.AtT.novelE_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.AtT.novelE_eval
