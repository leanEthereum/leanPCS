-- New here: the novel basis on the prover's points, for π1's quotients (completeness).
module

public import Base.Ntt.Basis
public import Base.Ntt.Transform
public import Base.Ntt.Novel
public import Spec.Pi1.Prover.Quotients
public import KeccakVmProofs.UniStatement.FlockFacts

/-!
# Points, digits and the novel basis

The facts the quotients' proofs use about the points `ω_j = B(j)` (`Spec.Membership.point`) and the novel basis
(`Base.Novel.nov`):

* `wK_eq`: the prover's `wK k x` is `w_k(x) = S^k(x)`; `w_k(ω_n) = ω_(n >>> k)` (`iterate_pointK`);
* `point_add_of_dvd`: `ω_(s + i) = ω_s + ω_i` when `2^e ∣ s`, `i < 2^e`;
* `nov_eq_of_eq`: novel coefficients are determined by their polynomial (`nov_eq_zero`); polynomials of degree below
  `T` agreeing at `T` points `ω_(base + i)` are equal (`eq_of_eval_points`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset Polynomial QuotientSecurity

namespace Pi1.Complete.Core.Quot

open LeanVM.Parameters Spec.Membership Spec.Pi1.Prover
open Base.Novel (nov nov_split nov_extend natDegree_nov_lt nov_add nov_congr nov_zero_fun
  digit_monic digit_natDegree)

/-! ## `ofK` -/

/-- `ofK 0 = 0`. -/
theorem ofK_zero' : ofK (0 : K) = 0 := map_zero ofKHom
/-- `ofK 1 = 1`. -/
theorem ofK_one' : ofK (1 : K) = 1 := map_one ofKHom
/-- `ofK` is multiplicative. -/
theorem ofK_mul' (a b : K) : ofK (a * b) = ofK a * ofK b := map_mul ofKHom a b

/-! ## Digits -/

theorem wK_eq (k : ℕ) (x : K) : wK k x = sMap^[k] x := by
  unfold wK
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ih, Function.iterate_succ_apply']
    rfl

/-- `pointK` is `point`. -/
theorem pointK_eq (j : ℕ) : pointK j = point j := rfl

/-- **The digits on the points**: `w_k(ω_n) = ω_(n >>> k)`, `n < 2^36`, `k ≤ 36`. -/
theorem iterate_pointK {n k : ℕ} (hn : n < 2 ^ basisSize) (hk : k ≤ basisSize) :
    sMap^[k] (point n) = point (n >>> k) := by
  rw [Nat.shiftRight_eq_div_pow]
  exact Base.Ntt.iterate_point (Base.Ntt.cantorUpTo le_rfl) le_rfl hn hk

/-- `wK k` shifts the point `n` right by `k`. -/
theorem wK_pointK {n k : ℕ} (hn : n < 2 ^ basisSize) (hk : k ≤ basisSize) :
    wK k (pointK n) = pointK (n >>> k) := by
  rw [wK_eq, pointK_eq, iterate_pointK hn hk]; rfl

/-! ## Points -/

/-- If `2^e` divides `s` and `i < 2^e`, then `s + i = s ^^^ i`. -/
theorem add_eq_xor_of_dvd {s i e : ℕ} (hs : 2 ^ e ∣ s) (hi : i < 2 ^ e) : s + i = s ^^^ i := by
  obtain ⟨c, rfl⟩ := hs
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add c hi]
  have h0 : (2 ^ e * c).testBit t = if t < e then false else c.testBit (t - e) := by
    simpa using Nat.testBit_two_pow_mul_add c (Nat.two_pow_pos e : (0 : ℕ) < 2 ^ e) t
  rw [h0]
  split_ifs with ht
  · simp
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by norm_num) (not_lt.mp ht)))]
    simp

/-- **`ω_(s + i) = ω_s + ω_i`** when `2^e ∣ s` and `i < 2^e`. -/
theorem point_add_of_dvd {s i e : ℕ} (hs : 2 ^ e ∣ s) (hi : i < 2 ^ e) : point (s + i) = point s + point i := by
  rw [add_eq_xor_of_dvd hs hi, Base.Novel.point_xor]

/-- `ω_(2c + 1) = ω_(2c) + 1`. -/
theorem point_odd (c : ℕ) : point (2 * c + 1) = point (2 * c) + 1 :=
  Base.Ntt.point_two_mul_add_one c

/-! ## The novel basis determines its coefficients -/

section Nov

variable {F : Type} [Field F] [CharP F 2]

/-- **A zero novel polynomial has zero coefficients.** -/
theorem nov_eq_zero : ∀ (k : ℕ) (f : ℕ → F), nov 0 k f = 0 → ∀ j < 2 ^ k, f j = 0
  | 0, f, h, j, hj => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    rw [Base.Novel.nov_zero, C_eq_zero] at h
    exact h
  | k + 1, f, h, j, hj => by
    rw [nov_split] at h
    set A := nov 0 k f
    set B := nov 0 k (fun j => f (2 ^ k + j))
    have hB : B = 0 := by
      by_contra hne
      have hdeg : (digitPoly k * B).natDegree = 2 ^ k + B.natDegree := by
        rw [(digit_monic (F := F) k).natDegree_mul' hne, digit_natDegree]
      have hA : A.natDegree < 2 ^ k := natDegree_nov_lt k f
      have hsum : A + digitPoly k * B = digitPoly k * B + A := add_comm _ _
      have hne' : digitPoly k * B ≠ 0 := by
        intro h0
        rw [h0, natDegree_zero] at hdeg
        omega
      rw [hsum] at h
      have := natDegree_add_eq_left_of_natDegree_lt (p := digitPoly k * B) (q := A) (by omega)
      rw [h, natDegree_zero] at this
      omega
    have hA : A = 0 := by rw [hB, mul_zero, add_zero] at h; exact h
    by_cases hlo : j < 2 ^ k
    · exact nov_eq_zero k f hA j hlo
    · have hj' : j - 2 ^ k < 2 ^ k := by rw [pow_succ] at hj; omega
      have := nov_eq_zero k (fun j => f (2 ^ k + j)) hB (j - 2 ^ k) hj'
      simpa [show 2 ^ k + (j - 2 ^ k) = j by omega] using this

/-- **Novel coefficients are determined by their polynomial.** -/
theorem nov_eq_of_eq (k : ℕ) {f g : ℕ → F} (h : nov 0 k f = nov 0 k g) : ∀ j < 2 ^ k, f j = g j := by
  intro j hj
  have hs : nov 0 k (fun j => f j + g j) = 0 := by
    rw [nov_add, h, CharTwo.add_self_eq_zero]
  have := nov_eq_zero k _ hs j hj
  rw [← CharTwo.sub_eq_add] at this
  exact sub_eq_zero.mp this

end Nov

/-! ## Polynomials on the points -/

/-- **Polynomials of degree below `T` agreeing at the points `ω_(base + i)`, `i < T`, are equal** (`base + T ≤ 2^36`). -/
theorem eq_of_eval_points {P Q : E[X]} {base T : ℕ} (hP : P.natDegree < T) (hQ : Q.natDegree < T)
    (hT : base + T ≤ 2 ^ basisSize) (h : ∀ i < T, P.eval (ofK (point (base + i))) = Q.eval (ofK (point (base + i)))) :
    P = Q := by
  rw [← sub_eq_zero]
  have hinj : Function.Injective (fun i : Fin T => (ofK (point (base + i)) : E)) := fun a b hab => by
    have h1 : point (base + a) = point (base + b) := ofK_injective hab
    have := Base.Ntt.point_injOn' (M := basisSize) le_rfl (by omega) (by omega) h1
    exact Fin.ext (by omega)
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero (P - Q) hinj (fun i => ?_) ?_
  · rw [Polynomial.eval_sub, h i i.2, sub_self]
  · rw [Fintype.card_fin]
    exact lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt hP hQ)

end Pi1.Complete.Core.Quot

end

/-- info: 'Pi1.Complete.Core.Quot.nov_eq_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.nov_eq_of_eq

/-- info: 'Pi1.Complete.Core.Quot.eq_of_eval_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.eq_of_eval_points

/-- info: 'Pi1.Complete.Core.Quot.point_add_of_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.point_add_of_dvd
