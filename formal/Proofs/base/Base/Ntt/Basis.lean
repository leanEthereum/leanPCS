module

public import Base.QuotientSecurity.Concrete
public import Base.QuotientSecurity.Tables
public import LeanVM.Parameters.Field
public import LeanVM.Pcs.Zk.Alg.Layout
public import Spec.Membership.Verifier
public import Spec.Membership.Half
public import Common.FieldLaws
public import Base.Kc3.Cantor

/-!
# The statement's Cantor basis, and cube points as numbers

`Spec.Membership.beta` (`crates/membership/quotient/src/domain.rs`, `beta_ext`) is a Cantor basis (`isCantorBasis`, by
kernel evaluation; `cB`), so `point` is injective below `2^36` (`point_injOn'`) and `point n` is the sum of the basis
vectors at `n`'s bits (`point_eq_cB`). `cubeIdx b = Σ_{b k} 2^k`, the number whose bits are `b`, and its inverse
`bitsOf`; the sum over the cube as a sum over numbers (`sum_range_eq_sum_cube'`); a few facts on `digitPoly`, `ofK`
and the statement's `Y` (`ey_cube`: `Y³ = Y + 1`, `1 + Y` and `1 + Y²` nonzero).
-/

@[expose] public section

set_option maxRecDepth 20000

namespace Base.Ntt

/-! ## A polynomial over `K` read over `E` -/

section
open Finset Polynomial
variable {K E : Type*} [Field K] [DecidableEq K] [CharP K 2] [Field E] [Algebra K E]
omit [DecidableEq K] [CharP K 2] in
/-- A polynomial over `K`, read over `E`, at a point of `K`. -/
theorem mapE_eval (p : K[X]) (y : K) :
    (p.map (algebraMap K E)).eval (algebraMap K E y) = algebraMap K E (p.eval y) := by
  rw [eval_map, eval₂_at_apply]

end

/-! ## The Cantor basis -/

section
open Finset Polynomial
open Spec.Membership LeanVM.Parameters
/-- `beta` is a Cantor basis: `β₀ = 1` and `S(β_{k+1}) = β_k`. -/
def IsCantorBasis : Prop :=
  betaAt 0 = 1 ∧ ∀ k : Fin (basisSize - 1), sMap (betaAt (k.val + 1)) = betaAt k.val

instance : Decidable IsCantorBasis := inferInstanceAs (Decidable (_ ∧ _))

/-- **`beta` is a Cantor basis**, by kernel evaluation. -/
theorem isCantorBasis : IsCantorBasis := by decide +kernel

/-- The statement's basis as F1's `CantorBasis`. -/
def cB : QuotientSecurity.CantorBasis K basisSize where
  β := betaAt
  zero := isCantorBasis.1
  succ k hk := isCantorBasis.2 ⟨k, by omega⟩

/-- The fold adding the basis vectors at `n`'s set bits below `M` is their sum. -/
theorem foldl_point (n : ℕ) : ∀ M : ℕ,
    (List.range M).foldl (fun acc k ↦ if n.testBit k then acc + betaAt k else acc) 0 =
      ∑ t ∈ range M, if n.testBit t then betaAt t else 0
  | 0 => by simp
  | M + 1 => by
    rw [List.range_succ, List.foldl_append, foldl_point n M, Finset.sum_range_succ]
    simp only [List.foldl_cons, List.foldl_nil]
    split_ifs <;> simp

/-- `point n` as a sum over the first `M` vectors, for `n < 2^M`. -/
theorem point_eq_sum_of_lt {M n : ℕ} (hM : M ≤ basisSize) (hn : n < 2 ^ M) :
    point n = ∑ t ∈ range M, if n.testBit t then betaAt t else 0 := by
  rw [point, foldl_point]
  have e : range basisSize = range (M + (basisSize - M)) := by congr 1; omega
  rw [e, Finset.sum_range_add]
  have z : ∑ x ∈ range (basisSize - M), (if n.testBit (M + x) then betaAt (M + x) else 0) = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      simp
  rw [z, add_zero]

/-- The bits of a number, as `cB`'s point reads them. -/
def bitsOf (M i : ℕ) : Fin M → Bool := fun t => i.testBit t

/-- `point i` is the Cantor basis `cB`'s point at the bits of `i < 2^M`. -/
theorem point_eq_cB {M i : ℕ} (hM : M ≤ basisSize) (hi : i < 2 ^ M) : point i = cB.point (bitsOf M i) := by
  rw [point_eq_sum_of_lt hM hi]
  unfold QuotientSecurity.CantorBasis.point bitsOf
  exact (Fin.sum_univ_eq_sum_range (fun t => if i.testBit t then betaAt t else 0) M).symm

theorem bitsOf_injOn {M i j : ℕ} (hi : i < 2 ^ M) (hj : j < 2 ^ M) (h : bitsOf M i = bitsOf M j) : i = j := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < M
  · exact congrFun h ⟨t, ht⟩
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by norm_num) (not_lt.mp ht))),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hj (Nat.pow_le_pow_right (by norm_num) (not_lt.mp ht)))]

/-- **Distinct numbers below `2^M` (`M ≤ 36`) are distinct points.** -/
theorem point_injOn' {M i j : ℕ} (hM : M ≤ basisSize) (hi : i < 2 ^ M) (hj : j < 2 ^ M)
    (h : point i = point j) : i = j := by
  rw [point_eq_cB hM hi, point_eq_cB hM hj] at h
  exact bitsOf_injOn hi hj (cB.point_injective (m := M) hM h)

/-- `point (2H + 1) = point (2H) + 1`. -/
theorem point_two_mul_add_one (H : ℕ) : point (2 * H + 1) = point (2 * H) + 1 := by
  rw [point, point, foldl_point, foldl_point, show basisSize = 35 + 1 from rfl]
  conv_lhs => rw [Finset.sum_range_succ']
  conv_rhs => rw [Finset.sum_range_succ']
  have hs : ∀ i ∈ range 35, (if (2 * H + 1).testBit (i + 1) then betaAt (i + 1) else 0) =
      (if (2 * H).testBit (i + 1) then betaAt (i + 1) else 0) := by
    intro i _
    rw [Nat.testBit_succ, Nat.testBit_succ, show (2 * H + 1) / 2 = (2 * H) / 2 by omega]
  rw [Finset.sum_congr rfl hs]
  have h1 : (2 * H + 1).testBit 0 = true := by simp [Nat.testBit_zero]
  have h1' : (2 * H).testBit 0 = false := by simp [Nat.testBit_zero]
  rw [h1, h1', ite_eq_left rfl, isCantorBasis.1]
  simp

end

/-! ## Cube points as numbers -/

section
open Finset
/-- The number whose bits are `b`. -/
def cubeIdx {M : ℕ} (b : Fin M → Bool) : ℕ := ∑ k : Fin M, if b k then 2 ^ (k : ℕ) else 0

/-- A new last bit `x` adds `2^M` to `cubeIdx` when set. -/
theorem cubeIdx_snoc {M : ℕ} (b : Fin M → Bool) (x : Bool) :
    cubeIdx (Fin.snoc b x : Fin (M + 1) → Bool) = cubeIdx b + if x then 2 ^ M else 0 := by
  unfold cubeIdx
  rw [Fin.sum_univ_castSucc]
  simp

/-- A new first bit `x` doubles `cubeIdx` and adds `x`. -/
theorem cubeIdx_cons {M : ℕ} (x : Bool) (b : Fin M → Bool) :
    cubeIdx (Fin.cons x b : Fin (M + 1) → Bool) = (if x then 1 else 0) + 2 * cubeIdx b := by
  unfold cubeIdx
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, Fin.val_succ, pow_succ, mul_sum]
  congr 1
  exact sum_congr rfl fun k _ => by split_ifs <;> ring

/-- `cubeIdx b < 2^M` for `M` bits. -/
theorem cubeIdx_lt : ∀ {M : ℕ} (b : Fin M → Bool), cubeIdx b < 2 ^ M
  | 0, b => by simp [cubeIdx]
  | M + 1, b => by
    have h := cubeIdx_lt (M := M) (Fin.init b)
    have e : b = Fin.snoc (Fin.init b) (b (Fin.last M)) := (Fin.snoc_init_self b).symm
    rw [e, cubeIdx_snoc]
    split_ifs <;> rw [pow_succ] <;> omega

theorem bitsOf_succ (V n : ℕ) :
    bitsOf (V + 1) n = Fin.cons (n.testBit 0) (bitsOf V (n / 2)) := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · rfl
  · simp only [bitsOf, Fin.cons_succ, Fin.val_succ]
    rw [← Nat.testBit_div_two]

/-- `cubeIdx` of the `V` bits of `n < 2^V` is `n`. -/
theorem cubeIdx_bitsOf : ∀ (V n : ℕ), n < 2 ^ V → cubeIdx (bitsOf V n) = n
  | 0, n, h => by simp [cubeIdx]; omega
  | V + 1, n, h => by
    have h2 : n / 2 < 2 ^ V := by
      rw [pow_succ, mul_comm] at h
      exact Nat.div_lt_of_lt_mul h
    rw [bitsOf_succ, cubeIdx_cons, cubeIdx_bitsOf V (n / 2) h2]
    have := Nat.mod_add_div n 2
    simp only [Nat.testBit_zero, decide_eq_true_eq]
    split_ifs with h1 <;> omega

/-- Bit `k` of `cubeIdx b` is `b k`. -/
theorem testBit_cubeIdx : ∀ {V : ℕ} (b : Fin V → Bool) (k : Fin V), (cubeIdx b).testBit k = b k
  | 0, _, k => k.elim0
  | V + 1, b, k => by
    obtain ⟨x, c, rfl⟩ : ∃ x c, b = Fin.cons x c := ⟨b 0, Fin.tail b, (Fin.cons_self_tail b).symm⟩
    rw [cubeIdx_cons]
    refine Fin.cases ?_ (fun k => ?_) k
    · simp only [Fin.val_zero, Fin.cons_zero, Nat.testBit_zero]
      cases x <;> simp
    · simp only [Fin.val_succ, Fin.cons_succ, Nat.testBit_succ]
      have : ((if x = true then 1 else 0) + 2 * cubeIdx c) / 2 = cubeIdx c := by split_ifs <;> omega
      rw [this, testBit_cubeIdx]

/-- The bits of `cubeIdx b` are `b`. -/
theorem bitsOf_cubeIdx {V : ℕ} (b : Fin V → Bool) : bitsOf V (cubeIdx b) = b :=
  funext fun k => testBit_cubeIdx b k

end

/-! ## Sums over the cube -/

section
open Finset
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.Whir.Complete
open QuotientSecurity
/-- A sum over the first `2^m` numbers is a sum over the cube. -/
theorem sum_range_eq_sum_cube' {M : Type*} [AddCommMonoid M] {m : ℕ} (f : ℕ → M) :
    ∑ j ∈ range (2 ^ m), f j = ∑ b : Fin m → Bool, f (cubeIdx b) := by
  refine Finset.sum_bij' (fun j _ ↦ Base.Ntt.bitsOf m j) (fun b _ ↦ cubeIdx b)
    (fun _ _ ↦ Finset.mem_univ _) (fun b _ ↦ Finset.mem_range.mpr (cubeIdx_lt b))
    (fun j hj ↦ cubeIdx_bitsOf m j (Finset.mem_range.mp hj))
    (fun b _ ↦ bitsOf_cubeIdx b) (fun j hj ↦ ?_)
  rw [cubeIdx_bitsOf m j (Finset.mem_range.mp hj)]

end

/-! ## `digitPoly`, `ofK`, `point 0` -/

section
open Finset Polynomial
open LeanVM.Parameters Spec.Membership QuotientSecurity
/-- `digitPoly k` over `K`, mapped into `E`, is `digitPoly k` over `E`. -/
theorem map_digitPoly (k : ℕ) : (digitPoly k : K[X]).map (algebraMap K E) = digitPoly k := by
  induction k with
  | zero => simp [digitPoly]
  | succ k ih => rw [digitPoly, digitPoly, Polynomial.map_comp, ih]; simp

/-- `ofK` commutes with finite products. -/
theorem ofK_prod {ι : Type*} (t : Finset ι) (f : ι → K) : ofK (∏ i ∈ t, f i) = ∏ i ∈ t, ofK (f i) :=
  map_prod (algebraMap K E) f t

/-- `point 0 = 0`. -/
theorem point_zero : point 0 = (0 : K) := by
  rw [Base.Ntt.point_eq_sum_of_lt (M := 0) (by decide) (by norm_num)]
  simp

/-! ## The statement's `Y` -/

/-- `Y³ = Y + 1`. -/
theorem ey_cube : ey * ey * ey = ey + 1 := by decide +kernel

/-- `1 + Y ≠ 0`: else `Y = 1`, whose limb `1` is `0`. -/
theorem one_add_ey_ne_zero : (1 : E) + ey ≠ 0 := by
  intro h
  have h1 : ey = 1 := by
    have two : (2 : E) = 0 := CharTwo.two_eq_zero
    linear_combination h - two
  have := congrArg (fun e : E ↦ e.c1) h1
  exact one_ne_zero (this.trans (rfl : (1 : E).c1 = 0))

/-- `1 + Y² ≠ 0`: it is `(1 + Y)²`. -/
theorem one_add_ey_sq_ne_zero : (1 : E) + ey * ey ≠ 0 := by
  have two : (2 : E) = 0 := CharTwo.two_eq_zero
  have e : (1 : E) + ey * ey = (1 + ey) * (1 + ey) := by linear_combination (-ey) * two
  rw [e]
  exact mul_ne_zero one_add_ey_ne_zero one_add_ey_ne_zero

end

end Base.Ntt

/-- info: 'Base.Ntt.isCantorBasis' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Base.Ntt.isCantorBasis

end
