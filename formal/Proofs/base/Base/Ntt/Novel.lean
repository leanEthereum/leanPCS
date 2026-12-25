module

public import Base.Ntt.Basis
public import Base.Ntt.Transform
public import Spec.Membership.Prover
public import Spec.Membership.Half
public import Common.FieldLaws
public import Base.Kc3.Cantor
public import Base.QuotientSecurity.Concrete
public import Base.QuotientSecurity.Tables
public import LeanVM.Parameters.Field
public import LeanVM.Pcs.Zk.Alg.Layout
public import Spec.Membership.Verifier

/-!
# The novel basis

The novel basis at level `s` over `k` digits: `X_j = Π_{bit i of j} w_{s+i}` (`w_k = digitPoly k`), and
`nov s k f = Σ_{j < 2^k} f_j X_j` (`basisAt`, `nov`); with `w_s² = w_{s+1} + w_s` (characteristic two): `nov_split`,
`natDegree_nov_lt`, `coeff_nov_top`, `mul_nov` (the product by `w_s`, `mulCoeff`; `mulX_getD`: the statement's `mulX`),
`tablePoly_cube`. Then the transform as a novel-basis polynomial: `nov_eval_K`, `values_getD_nov_K` (and `_E`):
`values m o c` holds `nov 0 m c` at the points `o + B(p)`, and `coefficients m o v` interpolates `v` there
(`nov_coefficients_K`, `_E`). An array's novel-basis polynomial over `E`, its entries in `E` or `K`: `novE`, `novK`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Base.Novel

/-! ## The novel basis -/

section
open Finset Polynomial QuotientSecurity
open Spec.Membership (lowBit mulX divX)
open Base.Ntt (cubeIdx)
theorem testBit_two_mul_zero (y : ℕ) : (2 * y).testBit 0 = false := by
  rw [Nat.testBit_zero, decide_eq_false_iff_not]; omega

theorem testBit_two_mul_add_one_zero (y : ℕ) : (2 * y + 1).testBit 0 = true := by
  rw [Nat.testBit_zero, decide_eq_true_eq]; omega

theorem and_odd (y : ℕ) : (2 * y + 1) &&& (2 * y) = 2 * y := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  rcases i with _ | i
  · rw [testBit_two_mul_zero, Bool.and_false]
  · rw [Nat.testBit_succ, Nat.testBit_succ, show (2 * y + 1) / 2 = 2 * y / 2 by omega, Bool.and_self]

/-- `low (2y + 1) = 1`. -/
theorem lowBit_odd (y : ℕ) : lowBit (2 * y + 1) = 1 := by
  unfold lowBit
  rw [Nat.add_sub_cancel, and_odd]
  omega

theorem and_even (x : ℕ) : (2 * (x + 1)) &&& (2 * x + 1) = 2 * ((x + 1) &&& x) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  rcases i with _ | i
  · rw [testBit_two_mul_zero, testBit_two_mul_zero, Bool.false_and]
  · rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, show 2 * (x + 1) / 2 = x + 1 by omega,
      show (2 * x + 1) / 2 = x by omega, show 2 * ((x + 1) &&& x) / 2 = (x + 1) &&& x by omega, Nat.testBit_and]

/-- `low (2y) = 2 low y` for `y ≥ 1`. -/
theorem lowBit_even (y : ℕ) (hy : 0 < y) : lowBit (2 * y) = 2 * lowBit y := by
  obtain ⟨x, rfl⟩ : ∃ x, y = x + 1 := ⟨y - 1, by omega⟩
  unfold lowBit
  rw [show 2 * (x + 1) - 1 = 2 * x + 1 by omega, and_even, Nat.add_sub_cancel]
  have : (x + 1) &&& x ≤ x + 1 := Nat.and_le_left
  omega

/-- The low bit of a positive number is positive. -/
theorem lowBit_pos {j : ℕ} (h : 0 < j) : 0 < lowBit j := by
  unfold lowBit
  have : j &&& (j - 1) ≤ j - 1 := Nat.and_le_right
  omega

section Poly
variable {F : Type} [Field F] [CharP F 2]
/-- The basis element `X_j` at level `s` over `k` digits: `Π_{bit i of j, i < k} w_{s+i}`. -/
noncomputable def basisAt (s k j : ℕ) : F[X] := ∏ i ∈ range k, if j.testBit i then digitPoly (s + i) else 1

/-- **The novel-basis polynomial** at level `s` of `f` on `2^k` coefficients. -/
noncomputable def nov (s k : ℕ) (f : ℕ → F) : F[X] := ∑ j ∈ range (2 ^ k), C (f j) * basisAt s k j

/-- At zero digits, `nov` is the constant `f 0`. -/
theorem nov_zero (s : ℕ) (f : ℕ → F) : nov s 0 f = C (f 0) := by
  simp [nov, basisAt]

/-- `nov` is additive in the coefficients. -/
theorem nov_add (s k : ℕ) (f g : ℕ → F) : nov s k (fun j => f j + g j) = nov s k f + nov s k g := by
  simp only [nov, C_add, add_mul, Finset.sum_add_distrib]

/-- `nov s k f` depends only on `f j` for `j < 2^k`. -/
theorem nov_congr (s k : ℕ) {f g : ℕ → F} (h : ∀ j < 2 ^ k, f j = g j) : nov s k f = nov s k g :=
  Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.mp hj)]

/-- Zero coefficients give the zero polynomial. -/
theorem nov_zero_fun (k : ℕ) : nov (F := F) 0 k (fun _ => 0) = 0 := by
  simp [nov]

/-- `nov` commutes with scaling the coefficients by `b`. -/
theorem nov_smul (k : ℕ) (b : F) (f : ℕ → F) : nov 0 k (fun j => b * f j) = C b * nov 0 k f := by
  simp only [nov, C_mul, Finset.mul_sum, mul_assoc]

/-- The polynomial of a table zero but at its first entry. -/
theorem nov_single (k : ℕ) (f : ℕ → F) (h : ∀ j, 0 < j → j < 2 ^ k → f j = 0) : nov 0 k f = C (f 0) := by
  unfold nov
  rw [Finset.sum_eq_single 0 (fun j hj hj0 => by rw [h j (Nat.pos_of_ne_zero hj0) (Finset.mem_range.mp hj), C_0,
    zero_mul]) (fun h0 => absurd (Finset.mem_range.mpr (by positivity)) h0)]
  simp [basisAt]

theorem basisAt_even (s k j : ℕ) : basisAt (F := F) s (k + 1) (2 * j) = basisAt (s + 1) k j := by
  unfold basisAt
  rw [Finset.prod_range_succ', testBit_two_mul_zero, ite_eq_right Bool.false_ne_true, mul_one]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.testBit_succ, show 2 * j / 2 = j by omega, show s + (i + 1) = s + 1 + i by ring]

theorem basisAt_odd (s k j : ℕ) :
    basisAt (F := F) s (k + 1) (2 * j + 1) = digitPoly s * basisAt (s + 1) k j := by
  unfold basisAt
  rw [Finset.prod_range_succ', testBit_two_mul_add_one_zero, ite_eq_left rfl, add_zero, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.testBit_succ, show (2 * j + 1) / 2 = j by omega, show s + (i + 1) = s + 1 + i by ring]

theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (g : ℕ → M) : ∀ n : ℕ,
    ∑ j ∈ range (2 * n), g j = ∑ j ∈ range n, g (2 * j) + ∑ j ∈ range n, g (2 * j + 1)
  | 0 => by simp
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      sum_range_two_mul g n, Finset.sum_range_succ, Finset.sum_range_succ]
    abel

/-- **One level by the parity of the index**: `nov s (k+1) f = nov (s+1) k f_even + w_s nov (s+1) k f_odd`. -/
theorem nov_succ (s k : ℕ) (f : ℕ → F) :
    nov s (k + 1) f = nov (s + 1) k (fun j => f (2 * j)) + digitPoly s * nov (s + 1) k (fun j => f (2 * j + 1)) := by
  unfold nov
  rw [pow_succ, mul_comm (2 ^ k) 2, sum_range_two_mul, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by rw [basisAt_even]
  · exact Finset.sum_congr rfl fun j _ => by rw [basisAt_odd]; ring

/-- `w_s² = w_{s+1} + w_s` in characteristic two. -/
theorem digit_sq (s : ℕ) : digitPoly (F := F) s * digitPoly s = digitPoly (s + 1) + digitPoly s := by
  have e : (digitPoly (s + 1) : F[X]) = digitPoly s ^ 2 + digitPoly s := by simp [digitPoly]
  rw [e, pow_two, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- The coefficients of `w_s · nov s k f` (but its top term): `f (j − 1) + f (j + low j − 1)`, `0` at `j = 0`. -/
def mulCoeff {R : Type*} [Add R] [Zero R] (f : ℕ → R) (j : ℕ) : R :=
  if j = 0 then 0 else f (j - 1) + f (j + lowBit j - 1)

theorem mulCoeff_odd {R : Type*} [Add R] [Zero R] (f : ℕ → R) (y : ℕ) :
    mulCoeff f (2 * y + 1) = f (2 * y) + f (2 * y + 1) := by
  unfold mulCoeff
  rw [ite_eq_right (Nat.succ_ne_zero _), lowBit_odd, show 2 * y + 1 - 1 = 2 * y by omega,
    show 2 * y + 1 + 1 - 1 = 2 * y + 1 by omega]

theorem mulCoeff_even {R : Type*} [Add R] [Zero R] (f : ℕ → R) (y : ℕ) :
    mulCoeff f (2 * y) = mulCoeff (fun j => f (2 * j + 1)) y := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp [mulCoeff]
  · have hl := lowBit_pos hy
    unfold mulCoeff
    rw [ite_eq_right (by omega), ite_eq_right (by omega), lowBit_even y hy, show 2 * y - 1 = 2 * (y - 1) + 1 by omega,
      show 2 * y + 2 * lowBit y - 1 = 2 * (y + lowBit y - 1) + 1 by omega]

/-- **The product by `w_s` in the novel basis.** -/
theorem mul_nov : ∀ (k s : ℕ) (f : ℕ → F),
    digitPoly s * nov s k f = nov s k (mulCoeff f) + C (f (2 ^ k - 1)) * digitPoly (s + k)
  | 0, s, f => by simp [nov_zero, mulCoeff, mul_comm]
  | k + 1, s, f => by
    rw [nov_succ, nov_succ]
    have hev : nov (s + 1) k (fun j => mulCoeff f (2 * j)) = nov (s + 1) k (mulCoeff fun j => f (2 * j + 1)) :=
      nov_congr _ _ fun j _ => mulCoeff_even f j
    have hod : nov (s + 1) k (fun j => mulCoeff f (2 * j + 1)) =
        nov (s + 1) k (fun j => f (2 * j) + f (2 * j + 1)) :=
      nov_congr _ _ fun j _ => mulCoeff_odd f j
    rw [hev, hod, nov_add]
    have hih := mul_nov k (s + 1) (fun j => f (2 * j + 1))
    have htop : 2 * (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1 := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ]; omega
    rw [htop, show s + 1 + k = s + (k + 1) by ring] at hih
    rw [mul_add, ← mul_assoc, digit_sq, add_mul, hih]
    ring

/-- `digitPoly k` is monic. -/
theorem digit_monic (k : ℕ) : (digitPoly k : F[X]).Monic := (digitPoly_monic_natDegree k).1

/-- `digitPoly k` has degree `2^k`. -/
theorem digit_natDegree (k : ℕ) : (digitPoly k : F[X]).natDegree = 2 ^ k := (digitPoly_monic_natDegree k).2

theorem basisAt_low (k j : ℕ) (hj : j < 2 ^ k) : basisAt (F := F) 0 (k + 1) j = basisAt 0 k j := by
  unfold basisAt
  rw [Finset.prod_range_succ, Nat.testBit_eq_false_of_lt hj]
  simp

theorem basisAt_high (k j : ℕ) (hj : j < 2 ^ k) :
    basisAt (F := F) 0 (k + 1) (2 ^ k + j) = basisAt 0 k j * digitPoly k := by
  unfold basisAt
  rw [Finset.prod_range_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hj]
  simp only [Bool.not_false, ↓reduceIte, zero_add]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Nat.testBit_two_pow_add_gt (Finset.mem_range.mp hi)]

/-- **The halves**: `nov 0 (k+1) f = nov 0 k f + w_k · nov 0 k f(2^k + ·)`. -/
theorem nov_split (k : ℕ) (f : ℕ → F) :
    nov 0 (k + 1) f = nov 0 k f + digitPoly k * nov 0 k (fun j => f (2 ^ k + j)) := by
  unfold nov
  rw [pow_succ, mul_two, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun j hj => by rw [basisAt_low k j (Finset.mem_range.mp hj)]
  · exact Finset.sum_congr rfl fun j hj => by rw [basisAt_high k j (Finset.mem_range.mp hj)]; ring

/-- Each novel basis polynomial is monic. -/
theorem basisAt_monic (k j : ℕ) : (basisAt (F := F) 0 k j).Monic :=
  monic_prod_of_monic _ _ fun i _ => by
    split_ifs
    · exact digit_monic _
    · exact monic_one

/-- The novel basis polynomial `X_j`, `j < 2^k`, has degree `j`. -/
theorem natDegree_basisAt : ∀ (k j : ℕ), j < 2 ^ k → (basisAt (F := F) 0 k j).natDegree = j
  | 0, j, hj => by
    have : j = 0 := by simpa using hj
    subst this; simp [basisAt]
  | k + 1, j, hj => by
    by_cases hlo : j < 2 ^ k
    · rw [basisAt_low k j hlo, natDegree_basisAt k j hlo]
    · obtain ⟨j', rfl⟩ : ∃ j', j = 2 ^ k + j' := ⟨j - 2 ^ k, by omega⟩
      have hj' : j' < 2 ^ k := by rw [pow_succ] at hj; omega
      rw [basisAt_high k j' hj', (basisAt_monic k j').natDegree_mul (digit_monic k),
        natDegree_basisAt k j' hj', digit_natDegree]
      ring

/-- `nov 0 k f` has degree below `2^k`. -/
theorem natDegree_nov_lt (k : ℕ) (f : ℕ → F) : (nov 0 k f).natDegree < 2 ^ k := by
  have hpos : 0 < 2 ^ k := by positivity
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := 2 ^ k - 1) fun j hj => ?_) (by omega)
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_basisAt k j (Finset.mem_range.mp hj)]
  have := Finset.mem_range.mp hj
  omega

/-- The top coefficient of `nov 0 k f` is `f (2^k − 1)`. -/
theorem coeff_nov_top (k : ℕ) (f : ℕ → F) : (nov 0 k f).coeff (2 ^ k - 1) = f (2 ^ k - 1) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  unfold nov
  rw [finsetSum_coeff, Finset.sum_eq_single (2 ^ k - 1)]
  · have hd := natDegree_basisAt (F := F) k (2 ^ k - 1) (by omega)
    have hm := (basisAt_monic (F := F) k (2 ^ k - 1)).coeff_natDegree
    rw [hd] at hm
    rw [coeff_C_mul, hm, mul_one]
  · intro j hj hne
    have hj' : j < 2 ^ k - 1 := by have := Finset.mem_range.mp hj; omega
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by rw [natDegree_basisAt k j (by omega)]; exact hj'),
      mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-- A table zero from `2^k` on is the same on more digits. -/
theorem nov_extend (k : ℕ) (f : ℕ → F) (hf : ∀ j, 2 ^ k ≤ j → f j = 0) :
    ∀ l, nov 0 (k + l) f = nov 0 k f
  | 0 => rfl
  | l + 1 => by
    rw [← add_assoc, nov_split, nov_extend k f hf l,
      nov_congr 0 (k + l) (g := fun _ => 0) fun j _ => hf _ (by
        have := Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.le_add_right k l); omega),
      nov_zero_fun, mul_zero, add_zero]

/-- **The bridge to F1's tables**: `tablePoly` of the table `b ↦ f (cubeIdx b)` is `nov 0 m f`. -/
theorem tablePoly_cube {m : ℕ} (f : ℕ → F) :
    tablePoly (fun b : Fin m → Bool => f (cubeIdx b)) = nov 0 m f := by
  unfold tablePoly nov
  rw [Base.Ntt.sum_range_eq_sum_cube']
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  unfold basisAt
  rw [← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Base.Ntt.testBit_cubeIdx, zero_add]

/-- Entry `j` of the statement's `mulX a` is `mulCoeff` of `a`'s entries. -/
theorem mulX_getD (a : Array F) {j : ℕ} (hj : j < a.size) :
    (mulX a).getD j 0 = mulCoeff (fun i => a.getD i 0) j := by
  unfold mulX
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp only [hj, ↓reduceDIte, Option.getD_some, mulCoeff]

end Poly
end

/-! ## The transform as a novel-basis polynomial -/

section
open Finset Polynomial QuotientSecurity
open LeanVM.Parameters Spec.Membership
open Base.Ntt (cubeIdx)
/-- `ofK` commutes with `sq`. -/
theorem ofK_sq (x : K) : ofK (QuotientSecurity.sq x) = QuotientSecurity.sq (ofK x) := by
  simp only [QuotientSecurity.sq, ofK_add, ofK_mul]

/-- `ofK` commutes with iterates of `sq`. -/
theorem ofK_sq_iterate (k : ℕ) (x : K) : ofK (QuotientSecurity.sq^[k] x) = QuotientSecurity.sq^[k] (ofK x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, ofK_sq]

/-- A polynomial over `K`, read over `E`, at a point of `K`. -/
theorem map_eval_ofK (p : K[X]) (x : K) : (p.map (algebraMap K E)).eval (ofK x) = ofK (p.eval x) :=
  Base.Ntt.mapE_eval p x

/-- A novel-basis polynomial over `K`, read over `E`. -/
theorem map_nov (k : ℕ) (f : ℕ → K) :
    (nov 0 k f).map (algebraMap K E) = nov 0 k (fun j => algebraMap K E (f j)) := by
  unfold nov basisAt
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs
  · exact Base.Ntt.map_digitPoly _
  · exact Polynomial.map_one _

/-- **The novel-basis polynomial** of `2^m` coefficients in `E`. -/
noncomputable def novE (m : ℕ) (a : Array E) : E[X] := nov 0 m fun j ↦ a.getD j 0

/-- **The novel-basis polynomial** of `2^m` coefficients in `K`, over `E`. -/
noncomputable def novK (m : ℕ) (a : Array K) : E[X] := nov 0 m fun j ↦ ofK (a.getD j 0)

/-- `novE m a` has degree below `2^m`. -/
theorem natDegree_novE (m : ℕ) (a : Array E) : (novE m a).natDegree < 2 ^ m := natDegree_nov_lt m _

/-- `novK m a` has degree below `2^m`. -/
theorem natDegree_novK (m : ℕ) (a : Array K) : (novK m a).natDegree < 2 ^ m := natDegree_nov_lt m _

/-- `novK m a` at a point of `K` is the novel-basis polynomial over `K` there. -/
theorem novK_eval_ofK (m : ℕ) (a : Array K) (x : K) :
    (novK m a).eval (ofK x) = ofK ((nov 0 m fun j ↦ a.getD j 0).eval x) := by
  unfold novK
  rw [show (fun j ↦ ofK (a.getD j 0)) = fun j ↦ algebraMap K E (a.getD j 0) from rfl, ← map_nov, map_eval_ofK]

/-- `nov 0 m f` at a point of `K`. -/
theorem nov_eval_K (m : ℕ) (f : ℕ → K) (x : K) :
    (nov 0 m f).eval x = ∑ j ∈ range (2 ^ m), Base.Ntt.X m j x * f j := by
  unfold nov basisAt
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_mul, eval_C, eval_prod, mul_comm (f j)]
  congr 1
  unfold Base.Ntt.X
  refine Finset.prod_congr rfl fun t _ => ?_
  split_ifs
  · rw [zero_add, digitPoly_eval, ← Base.Ntt.S_eq_sq]
  · exact eval_one

/-- `nov 0 m f` over `E` at a point of `K`. -/
theorem nov_eval_ofK (m : ℕ) (f : ℕ → E) (x : K) :
    (nov 0 m f).eval (ofK x) = ∑ j ∈ range (2 ^ m), ofK (Base.Ntt.X m j x) * f j := by
  unfold nov basisAt
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_mul, eval_C, eval_prod, mul_comm (f j)]
  congr 1
  unfold Base.Ntt.X
  rw [Base.ofK_prod]
  refine Finset.prod_congr rfl fun t _ => ?_
  split_ifs
  · rw [zero_add, digitPoly_eval, ← ofK_sq_iterate, ← Base.Ntt.S_eq_sq]
  · rw [eval_one, ofK_one]

/-- **`values` over `K`**: entry `p` is `nov 0 m c` at `o + B(p)`. -/
theorem values_getD_nov_K {m : ℕ} (hm : m ≤ basisSize) (o : K) (c : Array K) (hc : c.size = 2 ^ m) {p : ℕ}
    (hp : p < 2 ^ m) : (values m o c).getD p 0 = (nov 0 m fun j => c.getD j 0).eval (o + point p) := by
  rw [Base.Ntt.values_getD_K (Base.Ntt.cantorUpTo hm) hm o c hc hp, nov_eval_K]

/-- **`values` over `E`**: entry `p` is `nov 0 m c` at `o + B(p)`. -/
theorem values_getD_nov_E {m : ℕ} (hm : m ≤ basisSize) (o : K) (c : Array E) (hc : c.size = 2 ^ m) {p : ℕ}
    (hp : p < 2 ^ m) : (values m o c).getD p 0 = (nov 0 m fun j => c.getD j 0).eval (ofK (o + point p)) := by
  rw [Base.Ntt.values_getD_E (Base.Ntt.cantorUpTo hm) hm o c hc hp, nov_eval_ofK]

/-- **`coefficients` over `K` interpolates.** -/
theorem nov_coefficients_K {m : ℕ} (hm : m ≤ basisSize) (o : K) (v : Array K) (hv : v.size = 2 ^ m) {p : ℕ}
    (hp : p < 2 ^ m) : (nov 0 m fun j => (coefficients m o v).getD j 0).eval (o + point p) = v.getD p 0 := by
  rw [← values_getD_nov_K hm o (coefficients m o v) (by rw [Base.Ntt.coefficients_size, hv]) hp,
    Base.Ntt.values_coefficients_K m o v hv]

/-- **`coefficients` over `E` interpolates.** -/
theorem nov_coefficients_E {m : ℕ} (hm : m ≤ basisSize) (o : K) (v : Array E) (hv : v.size = 2 ^ m) {p : ℕ}
    (hp : p < 2 ^ m) :
    (nov 0 m fun j => (coefficients m o v).getD j 0).eval (ofK (o + point p)) = v.getD p 0 := by
  rw [← values_getD_nov_E hm o (coefficients m o v) (by rw [Base.Ntt.coefficients_size, hv]) hp,
    Base.Ntt.values_coefficients_E m o v hv]

/-- Entry `i < n` of `Array.ofFn f` is `f i`. -/
theorem getD_ofFn {α : Type} {n : ℕ} (f : Fin n → α) {i : ℕ} (h : i < n) (d : α) :
    (Array.ofFn f).getD i d = f ⟨i, h⟩ := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp [h]

/-- `point` turns XOR into addition. -/
theorem point_xor (a b : ℕ) : point (a ^^^ b) = point a + point b := by
  rw [Base.Ntt.point_eq_sum, Base.Ntt.point_eq_sum, Base.Ntt.point_eq_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Nat.testBit_xor]
  cases a.testBit t <;> cases b.testBit t <;> simp [CharTwo.add_self_eq_zero]

/-- `point 1 = 1`. -/
theorem point_one : point 1 = (1 : K) := by
  have h := Base.Ntt.point_two_mul_add_one 0
  rw [mul_zero, Base.Ntt.point_zero, zero_add] at h
  exact h

/-- `B(i ⊕ 1) = B(i) + 1`. -/
theorem point_xor_one (i : ℕ) : point (i ^^^ 1) = point i + 1 := by
  rw [point_xor, point_one]

end

end Base.Novel

/-- info: 'Base.Novel.tablePoly_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Base.Novel.tablePoly_cube

/-- info: 'Base.Novel.mul_nov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Base.Novel.mul_nov

/-- info: 'Base.Novel.nov_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Base.Novel.nov_split

end
