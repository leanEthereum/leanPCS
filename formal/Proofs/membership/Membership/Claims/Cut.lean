-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Membership.Claims.Mle

/-!
# Points with coordinates inserted, and the tables they cut

A claim's point is the data's point with coordinates inserted (`Fin.insertNth`, `Fin.snoc`): as lists
(`ofFn_insertNth`, `ofFn_snoc'`) and as numbers of the cube (`cubeIdx_insertNth`). F1's `mle` is linear in the table
(`mle_add`, `mle_smul`), and it splits on its first coordinate as a novel-basis evaluation does
(`digitsEval_cons`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace Membership.Claims

open Base.Ntt

open QuotientSecurity

/-- A coordinate inserted at `i`, as lists. -/
theorem ofFn_insertNth {α : Type*} : ∀ {m : ℕ} (i : Fin (m + 1)) (x : α) (u : Fin m → α),
    List.ofFn (Fin.insertNth i x u) = (List.ofFn u).take i ++ x :: (List.ofFn u).drop i
  | 0, i, x, u => by
    obtain rfl : i = 0 := Fin.ext (by omega)
    rw [Fin.insertNth_zero', List.ofFn_succ]
    simp
  | m + 1, i, x, u => by
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.insertNth_zero', List.ofFn_succ]
      simp
    · rw [← Fin.cons_self_tail u, Fin.insertNth_succ_cons, List.ofFn_succ, List.ofFn_succ (f := Fin.cons _ _)]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_succ, List.take_succ_cons, List.drop_succ_cons,
        List.cons_append]
      rw [ofFn_insertNth j x (Fin.tail u)]

/-- A last coordinate, as lists. -/
theorem ofFn_snoc' {α : Type*} {m : ℕ} (u : Fin m → α) (x : α) :
    List.ofFn (Fin.snoc u x : Fin (m + 1) → α) = List.ofFn u ++ [x] := by
  rw [List.ofFn_succ', List.concat_eq_append]
  simp

/-- A coordinate inserted at `i`, as numbers: the bits below `i`, the new bit, the bits from `i` shifted up. -/
theorem cubeIdx_insertNth : ∀ {m : ℕ} (i : Fin (m + 1)) (x : Bool) (b : Fin m → Bool),
    cubeIdx (Fin.insertNth i x b) =
      cubeIdx b % 2 ^ (i : ℕ) + (if x then 2 ^ (i : ℕ) else 0) + 2 * 2 ^ (i : ℕ) * (cubeIdx b / 2 ^ (i : ℕ))
  | 0, i, x, b => by
    obtain rfl : i = 0 := Fin.ext (by omega)
    rw [Fin.insertNth_zero', cubeIdx_cons]
    simp only [Fin.val_zero, pow_zero, Nat.mod_one, Nat.div_one, zero_add, mul_one]
  | m + 1, i, x, b => by
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.insertNth_zero', cubeIdx_cons]
      simp only [Fin.val_zero, pow_zero, Nat.mod_one, Nat.div_one, zero_add, mul_one]
    · rw [← Fin.cons_self_tail b, Fin.insertNth_succ_cons, cubeIdx_cons, cubeIdx_cons,
        cubeIdx_insertNth j x (Fin.tail b), Fin.val_succ]
      simp only [pow_succ']
      have hP : 0 < 2 ^ (j : ℕ) := by positivity
      have hc : (if b 0 = true then 1 else 0) < 2 := by split_ifs <;> omega
      generalize 2 ^ (j : ℕ) = P at hP ⊢
      generalize cubeIdx (Fin.tail b) = T
      generalize (if b 0 = true then 1 else 0) = c at hc ⊢
      obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < P ∧ T = P * q + r :=
        ⟨T / P, T % P, Nat.mod_lt _ hP, (Nat.div_add_mod T P).symm⟩
      have e1 : (P * q + r) % P = r := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
      have e2 : (P * q + r) / P = q := by
        rw [Nat.add_comm, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt hr, zero_add]
      have e3 : (c + 2 * (P * q + r)) % (2 * P) = c + 2 * r := by
        rw [show c + 2 * (P * q + r) = (c + 2 * r) + 2 * P * q by ring, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by omega)]
      have e4 : (c + 2 * (P * q + r)) / (2 * P) = q := by
        rw [show c + 2 * (P * q + r) = (c + 2 * r) + 2 * P * q by ring, Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt (by omega), zero_add]
      rw [e1, e2, e3, e4]
      cases x <;> simp <;> ring

/-! ## Linearity, and the first coordinate of a novel-basis evaluation -/

section Field

variable {F : Type*} [Field F] [CharP F 2] {m : ℕ}

/-- `mle` depends only on the table's values. -/
theorem mle_congr {c d : (Fin m → Bool) → F} (h : ∀ b, c b = d b) (u : Fin m → F) : mle c u = mle d u := by
  rw [funext h]

/-- `mle` is additive in the table. -/
theorem mle_add (c d : (Fin m → Bool) → F) (u : Fin m → F) :
    mle (fun b => c b + d b) u = mle c u + mle d u := by
  unfold mle
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => add_mul _ _ _

/-- `mle` commutes with scaling the table. -/
theorem mle_smul (a : F) (c : (Fin m → Bool) → F) (u : Fin m → F) :
    mle (fun b => a * c b) u = a * mle c u := by
  unfold mle
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

/-- A novel-basis evaluation splits on its first digit. -/
theorem digitsEval_cons (c : (Fin (m + 1) → Bool) → F) (w : Fin (m + 1) → F) :
    digitsEval c w = digitsEval (fun b => c (Fin.cons false b)) (fun k => w k.succ) +
      w 0 * digitsEval (fun b => c (Fin.cons true b)) (fun k => w k.succ) := by
  unfold digitsEval
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (m + 1) => Bool), Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fintype.sum_bool,
    Bool.false_eq_true, ite_false, ite_true]
  rw [Finset.mul_sum, add_comm]
  congr 1 <;> exact Finset.sum_congr rfl fun b _ => by ring

end Field

end Membership.Claims

/-- info: 'Membership.Claims.cubeIdx_insertNth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Claims.cubeIdx_insertNth

end
