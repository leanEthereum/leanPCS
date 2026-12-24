-- Adapted from leanVM (https://github.com/leanEthereum/leanVM), branch PCS-openings-aggregation, commit 651453c6,
-- file formal/quotient/QuotientSecurity/Concrete.lean (MIT OR Apache-2.0): leanVM module style, the lemmas the proofs
-- use.
module

public import Base.QuotientSecurity.Tables

@[expose] public section

/-!
# Tables on a Cantor basis

* `CantorBasis.point_injective`: distinct bits are distinct points;
* `digitPoly_monic_natDegree`: a digit is monic, of degree its power of two;
* `exists_digitsEval`, `CantorBasis.exists_table`: every function on the span of `β₀ … β_{m−1}` is a table's
  polynomial there;
* `rowsPoly`: a sum of digits with constant coefficients, monic when the last is one (`rowsPoly_monic`).
-/

set_option linter.unusedSectionVars false

open Finset Polynomial

namespace QuotientSecurity

variable {F : Type*} [Field F] [CharP F 2]

/-! ## Points of a Cantor basis -/

section Basis

variable {N : ℕ} (B : CantorBasis F N)

/-- Distinct bits are distinct points. -/
theorem CantorBasis.point_injective {m : ℕ} (hm : m ≤ N) :
    Function.Injective (B.point : (Fin m → Bool) → F) := by
  intro x x' h
  by_contra hne
  have hS : (univ.filter fun k : Fin m => x k ≠ x' k).Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty] at he
    refine hne (funext fun k => ?_)
    by_contra hk
    have : k ∈ univ.filter fun k : Fin m => x k ≠ x' k := by simp [hk]
    rw [he] at this
    exact absurd this (Finset.notMem_empty _)
  set k := (univ.filter fun k : Fin m => x k ≠ x' k).max' hS with hk
  have hmem := Finset.max'_mem _ hS
  rw [← hk, Finset.mem_filter] at hmem
  have habove : ∀ j, k < j → x j = x' j := by
    intro j hj
    by_contra hj'
    have : j ∈ univ.filter fun k : Fin m => x k ≠ x' k := by simp [hj']
    exact absurd (Finset.le_max' _ j this) (not_le.mpr hj)
  have h1 := B.digit_eq hm k x
  have h2 := B.digit_eq hm k x'
  rw [h, h2, B.above_congr k x x' habove] at h1
  have h3 := add_right_cancel h1
  refine hmem.2 ?_
  cases hx : x k <;> cases hx' : x' k <;> simp [hx, hx'] at h3 ⊢

end Basis

/-! ## Digits and tables -/

/-- A digit is monic, of degree its power of two. -/
theorem digitPoly_monic_natDegree (k : ℕ) :
    (digitPoly k : F[X]).Monic ∧ (digitPoly k : F[X]).natDegree = 2 ^ k := by
  induction k with
  | zero => exact ⟨by simp [digitPoly, monic_X], by simp [digitPoly]⟩
  | succ k ih =>
    obtain ⟨hmon, hdeg⟩ := ih
    have e : (digitPoly (k + 1) : F[X]) = digitPoly k ^ 2 + digitPoly k := by simp [digitPoly]
    have h2 : (digitPoly k ^ 2 : F[X]).natDegree = 2 ^ (k + 1) := by
      rw [hmon.natDegree_pow, hdeg]; ring
    have hlt : (digitPoly k : F[X]).natDegree < (digitPoly k ^ 2 : F[X]).natDegree := by
      rw [h2, hdeg]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    rw [e]
    exact ⟨(hmon.pow 2).add_of_left (degree_lt_degree hlt),
      by rw [natDegree_add_eq_left_of_natDegree_lt hlt, h2]⟩

/-- Triangular digits interpolate: any values on the cells are those of some coefficients. -/
theorem exists_digitsEval : ∀ (m : ℕ) (g : Fin m → (Fin m → Bool) → F)
    (_hg : ∀ k x x', (∀ j, k < j → x j = x' j) → g k x = g k x') (f : (Fin m → Bool) → F),
    ∃ c : (Fin m → Bool) → F,
      ∀ x, digitsEval c (fun k => (if x k then 1 else 0) + g k x) = f x
  | 0, _, _, f => ⟨f, fun x => by
      unfold digitsEval
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Fintype.sum_unique]
      exact congrArg f (Subsingleton.elim _ _)⟩
  | m + 1, g, hg, f => by
    have hrest : ∀ (x0 : Bool) (xs : Fin m → Bool) (k : Fin m),
        g k.succ (Fin.cons x0 xs) = g k.succ (Fin.cons false xs) := by
      intro x0 xs k
      refine hg k.succ _ _ fun j hj => ?_
      obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr (Fin.pos_iff_ne_zero.mp
        (lt_of_le_of_lt (Fin.zero_le _) hj))
      simp
    have hzero : ∀ (x0 : Bool) (xs : Fin m → Bool),
        g 0 (Fin.cons x0 xs) = g 0 (Fin.cons false xs) := by
      intro x0 xs
      refine hg 0 _ _ fun j hj => ?_
      obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr (Fin.pos_iff_ne_zero.mp hj)
      simp
    have htri : ∀ (k : Fin m) (x x' : Fin m → Bool), (∀ j, k < j → x j = x' j) →
        g k.succ (Fin.cons false x) = g k.succ (Fin.cons false x') := fun k x x' h =>
      hg k.succ _ _ fun j hj => by
        obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr (Fin.pos_iff_ne_zero.mp
          (lt_of_le_of_lt (Fin.zero_le _) hj))
        simpa using h j' (Fin.succ_lt_succ_iff.mp hj)
    obtain ⟨c1, h1⟩ := exists_digitsEval m (fun k xs => g k.succ (Fin.cons false xs)) htri
      (fun xs => f (Fin.cons true xs) + f (Fin.cons false xs))
    obtain ⟨c0, h0⟩ := exists_digitsEval m (fun k xs => g k.succ (Fin.cons false xs)) htri
      (fun xs => f (Fin.cons false xs)
        + g 0 (Fin.cons false xs) * (f (Fin.cons true xs) + f (Fin.cons false xs)))
    refine ⟨fun b => if b 0 then c1 (Fin.tail b) else c0 (Fin.tail b), fun x => ?_⟩
    obtain ⟨x0, xs, rfl⟩ : ∃ x0 xs, x = Fin.cons x0 xs := ⟨x 0, Fin.tail x, (Fin.cons_self_tail x).symm⟩
    have e1 := h1 xs
    have e0 := h0 xs
    unfold digitsEval at e0 e1 ⊢
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (m + 1) => Bool), Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fintype.sum_bool, Fin.tail_cons, ite_true, Bool.false_eq_true, ite_false, one_mul, hrest x0,
      hzero x0]
    have hfac : ∀ d : F, ∑ bs : Fin m → Bool, c1 bs * (d * ∏ k : Fin m,
        (if bs k then (if xs k then 1 else 0) + g k.succ (Fin.cons false xs) else 1))
          = d * (f (Fin.cons true xs) + f (Fin.cons false xs)) := by
      intro d
      rw [← e1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun bs _ => by ring
    rw [hfac, e0]
    cases x0
    · simp only [Bool.false_eq_true, ite_false, zero_add]
      have key : ∀ p q : F, p + (q + p) = q := fun p q => by
        rw [add_comm q p, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      exact key _ _
    · simp only [ite_true]
      have : ∀ a b u : F, (1 + u) * (a + b) + (b + u * (a + b)) = a + (b + b) + (u * (a + b) + u * (a + b)) := by
        intros; ring
      rw [this, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero, add_zero]

/-- **Every function on the cells of a Cantor basis is a table's polynomial.** -/
theorem CantorBasis.exists_table {N : ℕ} (B : CantorBasis F N) {m : ℕ} (hm : m ≤ N)
    (f : (Fin m → Bool) → F) :
    ∃ c : (Fin m → Bool) → F, ∀ x, (tablePoly c).eval (B.point x) = f x := by
  obtain ⟨c, hc⟩ := exists_digitsEval m (fun k x => B.above k x)
    (fun k x x' h => B.above_congr k x x' h) f
  refine ⟨c, fun x => ?_⟩
  rw [tablePoly_eval, ← hc x]
  congr 1
  funext k
  exact B.digit_eq hm k x

/-! ## The rows' vanishing polynomial -/

section Rows

variable {n : ℕ}

/-- A sum of digits with constant coefficients. -/
noncomputable def rowsPoly (τ : Fin (n + 1) → F) : F[X] := ∑ k, C (τ k) * digitPoly (k : ℕ)

/-- `rowsPoly τ` at `t` is `∑ k, τ k * sq^[k] t`. -/
theorem rowsPoly_eval (τ : Fin (n + 1) → F) (t : F) :
    (rowsPoly τ).eval t = ∑ k, τ k * sq^[(k : ℕ)] t := by
  simp [rowsPoly, eval_finsetSum, digitPoly_eval]

/-- `rowsPoly τ` with last coefficient `1` is monic of degree `2^n`. -/
theorem rowsPoly_monic (τ : Fin (n + 1) → F) (hτ : τ (Fin.last n) = 1) :
    (rowsPoly τ).Monic ∧ (rowsPoly τ).natDegree = 2 ^ n := by
  obtain ⟨hmon, hdeg⟩ := digitPoly_monic_natDegree (F := F) n
  have hlow : (∑ k : Fin n, C (τ k.castSucc) * digitPoly (k : ℕ) : F[X]).natDegree
      < (digitPoly n : F[X]).natDegree := by
    rw [hdeg]
    have hpos : 0 < 2 ^ n := by positivity
    refine lt_of_le_of_lt (b := 2 ^ n - 1) (natDegree_sum_le_of_forall_le _ _ fun k _ => ?_)
      (by omega)
    refine (natDegree_C_mul_le _ _).trans ((natDegree_digitPoly_le _).trans ?_)
    exact Nat.le_sub_one_of_lt (Nat.pow_lt_pow_right (by norm_num) k.2)
  have e : rowsPoly τ = ∑ k : Fin n, C (τ k.castSucc) * digitPoly (k : ℕ) + digitPoly n := by
    simp [rowsPoly, Fin.sum_univ_castSucc, hτ]
  rw [e]
  exact ⟨hmon.add_of_right (degree_lt_degree hlow),
    by rw [natDegree_add_eq_right_of_natDegree_lt hlow, hdeg]⟩

end Rows

end QuotientSecurity

end
