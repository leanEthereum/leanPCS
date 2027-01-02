module

public import Spec.Pi1.Keccak
public import Common.FieldLaws
public import Pi1.Rounds.FoldMle
import Mathlib.Algebra.CharP.Two

/-!
# Sums against `eq`

The verifier's folds over lists are finite sums and products (`sum_eq`, `eqAt_eq_prod`). `eq(r, ·)` of a
concatenated point is the product of its parts' (`eqAt_append`), so a sum over a row splits into its fields. The
moments are `Σ_p eq(r, p) x^p`, which is `moment r x` (`sum_eqAt_pow`), and its cyclic shift and rotations over the
`64` bits of a lane (`sum_eqAt_shift`, `rot_step`).
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters Spec.Pi1.Keccak Finset
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-! ## Folds as sums -/

theorem foldl_add_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) : ∀ (n : ℕ) (acc : M),
    (List.range n).foldl (fun acc k ↦ acc + f k) acc = acc + ∑ k ∈ range n, f k
  | 0, acc => by simp
  | n + 1, acc => by rw [List.range_succ, List.foldl_append, foldl_add_range f n, sum_range_succ]; simp [add_assoc]

theorem foldl_mul_range (f : ℕ → E) : ∀ (n : ℕ) (acc : E),
    (List.range n).foldl (fun acc k ↦ acc * f k) acc = acc * ∏ k ∈ range n, f k
  | 0, acc => by simp
  | n + 1, acc => by rw [List.range_succ, List.foldl_append, foldl_mul_range f n, prod_range_succ]; simp [mul_assoc]

theorem sum_eq (n : ℕ) (f : ℕ → E) : sum n f = ∑ i ∈ range n, f i := by
  rw [sum, foldl_add_range, zero_add]

/-- `eq(r, i)` as a product over the coordinates. -/
theorem eqAt_eq_prod (r : List E) (i : ℕ) :
    eqAt r i = ∏ k ∈ range r.length, if i.testBit k then r.getD k 0 else 1 + r.getD k 0 := by
  rw [eqAt, foldl_mul_range, one_mul]

theorem eqAt_nil (i : ℕ) : eqAt [] i = 1 := by simp [eqAt_eq_prod]

/-- **`eq` of a concatenated point**, `eq(a ++ b, i + 2^|a| m) = eq(a, i) eq(b, m)` for `i < 2^|a|`. -/
theorem eqAt_append (a b : List E) {i : ℕ} (hi : i < 2 ^ a.length) (m : ℕ) :
    eqAt (a ++ b) (i + 2 ^ a.length * m) = eqAt a i * eqAt b m := by
  rw [eqAt_eq_prod, eqAt_eq_prod, eqAt_eq_prod, List.length_append, prod_range_add]
  have hbit : ∀ k, (i + 2 ^ a.length * m).testBit k = if k < a.length then i.testBit k else m.testBit (k - a.length) :=
    fun k ↦ by rw [add_comm, Nat.testBit_two_pow_mul_add m hi]
  congr 1
  · refine prod_congr rfl fun k hk ↦ ?_
    have hk := mem_range.mp hk
    simp only [hbit, hk, ↓reduceIte, List.getD_append _ _ _ _ hk]
  · refine prod_congr rfl fun k _ ↦ ?_
    simp only [hbit, show ¬ a.length + k < a.length by omega, ↓reduceIte, Nat.add_sub_cancel_left,
      List.getD_append_right _ _ _ _ (Nat.le_add_right _ _)]

/-- `eq` at an index whose bits above the point's are zero is the point's own `eq`. -/
theorem eqAt_cons (x : E) (r : List E) (c m : ℕ) (hc : c < 2) :
    eqAt (x :: r) (c + 2 * m) = (if c = 1 then x else 1 + x) * eqAt r m := by
  have := eqAt_append [x] r (i := c) (by simpa using hc) m
  simp only [List.singleton_append, List.length_singleton, pow_one] at this
  rw [this, eqAt_eq_prod]
  interval_cases c <;> simp

/-! ## Sums over ranges -/

/-- A sum over `a b` indices as a sum of `b` blocks of `a`. -/
theorem sum_range_mul (a b : ℕ) (f : ℕ → E) :
    ∑ i ∈ range (a * b), f i = ∑ q ∈ range b, ∑ r ∈ range a, f (r + a * q) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]; simp [add_comm]

/-- A sum moves inside three sums. -/
theorem sum_comm3 {A B C D : Finset ℕ} (G : ℕ → ℕ → ℕ → ℕ → E) :
    ∑ k ∈ A, ∑ a ∈ B, ∑ b ∈ C, ∑ c ∈ D, G k a b c = ∑ a ∈ B, ∑ b ∈ C, ∑ c ∈ D, ∑ k ∈ A, G k a b c := by
  rw [sum_comm]
  refine sum_congr rfl fun _ _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_comm

/-- A sum moves inside five sums. -/
theorem sum_comm5 {A B C D F H : Finset ℕ} (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → E) :
    ∑ k ∈ A, ∑ a ∈ B, ∑ b ∈ C, ∑ c ∈ D, ∑ d ∈ F, ∑ e ∈ H, G k a b c d e =
      ∑ a ∈ B, ∑ b ∈ C, ∑ c ∈ D, ∑ d ∈ F, ∑ e ∈ H, ∑ k ∈ A, G k a b c d e := by
  rw [sum_comm]
  refine sum_congr rfl fun _ _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_comm3 _

/-- A sum over the doubled range as a sum of the pairs. -/
theorem sum_range_two_mul (m : ℕ) (f : ℕ → E) :
    ∑ i ∈ range (2 * m), f i = ∑ i ∈ range m, (f (0 + 2 * i) + f (1 + 2 * i)) := by
  rw [sum_range_mul]
  simp [sum_range_succ]

/-! ## Moments -/

theorem moment_cons_aux (r : List E) : ∀ (c y : E),
    (r.foldl (fun (acc : E × E) ri ↦ (acc.1 * (1 + ri * (acc.2 + 1)), acc.2 * acc.2)) (c, y)).1 =
      c * (r.foldl (fun (acc : E × E) ri ↦ (acc.1 * (1 + ri * (acc.2 + 1)), acc.2 * acc.2)) (1, y)).1 := by
  induction r with
  | nil => intro c y; simp
  | cons a r ih =>
    intro c y
    simp only [List.foldl_cons]
    rw [ih, ih (1 * _), one_mul, mul_assoc]

theorem moment_nil (x : E) : moment [] x = 1 := rfl

theorem moment_cons (a : E) (r : List E) (x : E) : moment (a :: r) x = (1 + a * (x + 1)) * moment r (x ^ 2) := by
  rw [moment, List.foldl_cons, moment_cons_aux, one_mul, sq, moment]

/-- **The moment**, `Σ_p eq(r, p) x^p = Π_i (1 + r_i (1 + x^(2^i)))`. -/
theorem sum_eqAt_pow : ∀ (r : List E) (x : E), ∑ p ∈ range (2 ^ r.length), eqAt r p * x ^ p = moment r x
  | [], x => by simp [eqAt_nil, moment_nil]
  | a :: r, x => by
    rw [List.length_cons, pow_succ, mul_comm, sum_range_two_mul, moment_cons, ← sum_eqAt_pow r (x ^ 2), mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [eqAt_cons a r 0 m (by omega), eqAt_cons a r 1 m (by omega)]
    simp only [zero_ne_one, ↓reduceIte, zero_add, pow_add, pow_mul]
    ring

theorem moment_one : ∀ r : List E, moment r 1 = 1
  | [] => by simp [moment_nil]
  | a :: r => by
    rw [moment_cons, one_pow, moment_one r]; linear_combination a * (CharTwo.two_eq_zero : (2 : E) = 0)

theorem sum_eqAt (r : List E) : ∑ u ∈ range (2 ^ r.length), eqAt r u = 1 := by
  have h := sum_eqAt_pow r 1
  simp only [one_pow, mul_one] at h
  rw [h, moment_one]

/-- `eq(r, ·)` of the folds is `eqAt`. -/
theorem cubeEq_eq_eqAt (r : List E) (u : ℕ) : Pi1.Rounds.cubeEq r r.length u = eqAt r u := by
  rw [Pi1.Rounds.cubeEq, eqAt_eq_prod]
  refine prod_congr rfl fun k _ ↦ ?_
  split_ifs
  · linear_combination (CharTwo.two_eq_zero : (2 : E) = 0)
  · ring

/-- **The moment of a concatenated point**, `moment (a ++ b) x = moment a x · moment b (x^(2^|a|))`. -/
theorem moment_append : ∀ (a b : List E) (x : E), moment (a ++ b) x = moment a x * moment b (x ^ 2 ^ a.length)
  | [], b, x => by rw [List.nil_append, moment_nil, one_mul, List.length_nil, pow_zero, pow_one]
  | c :: a, b, x => by
    rw [List.cons_append, moment_cons, moment_cons, moment_append a b, List.length_cons, ← pow_mul, ← pow_succ',
      mul_assoc]

/-- The moment of a point of length `6`, over the `64` bits of a lane. -/
theorem sum_bits_pow (b : List E) (hb : b.length = 6) (t : E) :
    ∑ z ∈ range 64, eqAt b z * t ^ z = moment b t := by
  rw [← sum_eqAt_pow, hb]; rfl

/-- **The cyclic shift**, `Σ_z eq(b, z) t^((z + 1) mod 64) = t Θ + eq(b, 63) (1 + t^64)`, `Θ` the moment. -/
theorem sum_eqAt_shift (b : List E) (hb : b.length = 6) (t : E) :
    ∑ z ∈ range 64, eqAt b z * t ^ ((z + 1) % 64) = t * moment b t + eqAt b 63 * (1 + t ^ 64) := by
  rw [← sum_bits_pow b hb, sum_range_succ, sum_range_succ (fun z ↦ eqAt b z * t ^ z), mul_add, mul_sum]
  have h : ∀ z ∈ range 63, eqAt b z * t ^ ((z + 1) % 64) = t * (eqAt b z * t ^ z) := fun z hz ↦ by
    rw [Nat.mod_eq_of_lt (by have := mem_range.mp hz; omega), pow_succ]; ring
  rw [sum_congr rfl h, show (63 + 1) % 64 = 0 from rfl, pow_zero]
  linear_combination (-(eqAt b 63 * t ^ 64)) * (CharTwo.two_eq_zero : (2 : E) = 0)

/-- `Rot_c = Σ_z eq(b, (z + c) mod 64) t^z`. -/
def rot (b : List E) (t : E) (c : ℕ) : E := ∑ z ∈ range 64, eqAt b ((z + c) % 64) * t ^ z

/-- `Rot_c = t Rot_(c + 1) + eq(b, c) (1 + t^64)` for `c < 64`. -/
theorem rot_step (b : List E) (t : E) {c : ℕ} (hc : c < 64) :
    rot b t c = t * rot b t (c + 1) + eqAt b c * (1 + t ^ 64) := by
  unfold rot
  rw [mul_sum]
  have h : ∀ z ∈ range 64, t * (eqAt b ((z + (c + 1)) % 64) * t ^ z) = eqAt b ((z + 1 + c) % 64) * t ^ (z + 1) :=
    fun z _ ↦ by rw [show z + (c + 1) = z + 1 + c by omega, pow_succ]; ring
  rw [sum_congr rfl h]
  have hs := sum_range_succ' (fun w ↦ eqAt b ((w + c) % 64) * t ^ w) 64
  have hs2 := sum_range_succ (fun w ↦ eqAt b ((w + c) % 64) * t ^ w) 64
  rw [show (64 + c) % 64 = c by omega] at hs2
  rw [show (0 + c) % 64 = c by omega, pow_zero, mul_one] at hs
  linear_combination hs2 - hs + (∑ z ∈ range 64, eqAt b ((z + c) % 64) * t ^ z - eqAt b c -
    ∑ x ∈ range 64, eqAt b ((x + 1 + c) % 64) * t ^ (x + 1)) * (CharTwo.two_eq_zero : (2 : E) = 0)

end Pi1.Proof

end
