module

public import Pi1.Proof.Eq
public import Pi1.Proof.Fold
public import Pi1.Proof.Dual

/-!
# The factored terminal

`terminal` reads no dense weight. Each of its weights is a sum over the words' positions of the equations' weights
against `eq(r, row)` (`hSum`, `ownSum`, `rawSum`), and `eq` of a row splits into its fields (`eqAt_row`), the pack,
the bit, the low round bits and the group of lane row and high round bits. So each sum is a product of moments.

* `conjugate_product` says that the product weight is `hSum`, `θᵀ` of the next equation's weights.
* `conjugate_linear` says that the linear weight is `hSum x + hSum (x − 2) + ownSum x`, `ownSum` through `ρπ` and
  the rotations `Rot_c` (`rotated_eq`).
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1.Keccak Pi1.Statement Finset
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

variable (packs : Packs) (t : Table) (r : List E)

/-! ## The fields of the row point -/

/-- The pack coordinates of the row point, the low ones and the chunk past the rounds. -/
def packPt : List E := r.take t.pageLog ++ r.drop (t.pageLog + 13)
/-- The bit coordinates. -/
def bitPt : List E := (r.drop t.pageLog).take 6
/-- The low round coordinates, `j mod 8`. -/
def lowPt : List E := (r.drop (t.pageLog + 6)).take 3
/-- The group coordinates, `y + 5 ⌊j / 8⌋`. -/
def groupPt : List E := (r.drop (t.pageLog + 9)).take 4

theorem length_packPt (ht : t.pageLog ≤ t.log) (hr : r.length = t.rowVars) : (packPt t r).length = t.log := by
  simp [packPt, Table.rowVars] at hr ⊢; omega
theorem length_bitPt (ht : t.pageLog ≤ t.log) (hr : r.length = t.rowVars) : (bitPt t r).length = 6 := by
  simp [bitPt, Table.rowVars] at hr ⊢; omega
theorem length_lowPt (ht : t.pageLog ≤ t.log) (hr : r.length = t.rowVars) : (lowPt t r).length = 3 := by
  simp [lowPt, Table.rowVars] at hr ⊢; omega
theorem length_groupPt (ht : t.pageLog ≤ t.log) (hr : r.length = t.rowVars) : (groupPt t r).length = 4 := by
  simp [groupPt, Table.rowVars] at hr ⊢; omega

theorem row_split : r = r.take t.pageLog ++
    (bitPt t r ++ (lowPt t r ++ (groupPt t r ++ r.drop (t.pageLog + 13)))) := by
  have e1 : r.drop (t.pageLog + 6) = (r.drop t.pageLog).drop 6 := by simp only [List.drop_drop]
  have e2 : r.drop (t.pageLog + 9) = ((r.drop t.pageLog).drop 6).drop 3 := by simp only [List.drop_drop]
  have e3 : r.drop (t.pageLog + 13) = (((r.drop t.pageLog).drop 6).drop 3).drop 4 := by
    simp only [List.drop_drop]
  simp only [bitPt, lowPt, groupPt, e1, e2, e3, List.take_append_drop]

/-- **`eq` of a row splits into its fields.** -/
theorem eqAt_row (ht : t.pageLog ≤ t.log) (hr : r.length = t.rowVars) (p j y : ℕ) {z : ℕ} (hz : z < 64)
    (hg : y + 5 * (j / 8) < 16) :
    eqAt r (t.row p j y z) = eqAt (packPt t r) p * eqAt (bitPt t r) z *
      eqAt (lowPt t r) (j % 8) * eqAt (groupPt t r) (y + 5 * (j / 8)) := by
  have hl : (r.take t.pageLog).length = t.pageLog := by simp [Table.rowVars] at hr ⊢; omega
  have hrow : t.row p j y z =
      p % 2 ^ (r.take t.pageLog).length + 2 ^ (r.take t.pageLog).length * (z + 2 ^ (bitPt t r).length *
        (j % 8 + 2 ^ (lowPt t r).length * (y + 5 * (j / 8) + 2 ^ (groupPt t r).length * (p / 2 ^ t.pageLog)))) := by
    rw [hl, length_bitPt t r ht hr, length_lowPt t r ht hr, length_groupPt t r ht hr, Table.row, Table.word, plane,
      pow_add]; ring
  have hpack : eqAt (packPt t r) p = eqAt (r.take t.pageLog) (p % 2 ^ t.pageLog) *
      eqAt (r.drop (t.pageLog + 13)) (p / 2 ^ t.pageLog) := by
    rw [packPt, ← eqAt_append _ _ (by rw [hl]; exact Nat.mod_lt _ (by positivity)), hl, Nat.mod_add_div]
  rw [hrow, hpack]
  conv_lhs => arg 1; rw [row_split t r]
  rw [eqAt_append _ _ (Nat.mod_lt _ (by positivity)), eqAt_append _ _ (by rw [length_bitPt t r ht hr]; exact hz),
    eqAt_append _ _ (by rw [length_lowPt t r ht hr]; omega),
    eqAt_append _ _ (by rw [length_groupPt t r ht hr]; exact hg), hl]
  ring

/-- The pack moment over the packs of the table. -/
theorem sum_eqAt_pow_range (ht : t.pageLog ≤ t.log) (hr : r.length = t.rowVars) (u : E) :
    ∑ p ∈ range t.count, eqAt (packPt t r) p * u ^ (t.first + p) = u ^ t.first * moment (packPt t r) u := by
  rw [← sum_eqAt_pow, length_packPt t r ht hr, mul_sum]
  exact sum_congr rfl fun p _ ↦ by rw [pow_add]; ring

/-! ## The round sums -/

/-- `eq` of round `j` in lane row `y`. -/
def roundEq (y j : ℕ) : E := eqAt (lowPt t r) (j % 8) * eqAt (groupPt t r) (y + 5 * (j / 8))

/-- `all_y = Σ_(j<24) eq(j, y) J^j` as the verifier computes it. -/
def allJ (J : E) (y : ℕ) : E :=
  (∑ i ∈ range 8, J ^ i * eqAt (lowPt t r) i) * ∑ i ∈ range 3, eqAt (groupPt t r) (5 * i + y) * (J ^ 8) ^ i

/-- `Σ_(j<23) eq(j, y) J^(j + 1)` as the verifier computes it, the term at `j = 23` added to `J all_y`. -/
def firstJ (J : E) (y : ℕ) : E :=
  J * allJ t r J y + eqAt (lowPt t r) 7 * eqAt (groupPt t r) (10 + y) * (J ^ 8) ^ 3

theorem sum_roundEq_pow (J : E) (y : ℕ) : ∑ j ∈ range 24, roundEq t r y j * J ^ j = allJ t r J y := by
  rw [show 24 = 8 * 3 from rfl, sum_range_mul, allJ, sum_mul_sum, sum_comm]
  refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_
  have hi := mem_range.mp hi
  rw [roundEq, show (i + 8 * j) % 8 = i by omega, show (i + 8 * j) / 8 = j by omega, pow_add, pow_mul,
    show y + 5 * j = 5 * j + y by ring]
  ring

theorem sum_roundEq_succ (J : E) (y : ℕ) :
    ∑ j ∈ range 23, roundEq t r y j * J ^ (j + 1) = firstJ t r J y := by
  have h := sum_roundEq_pow t r J y
  rw [sum_range_succ] at h
  rw [firstJ, ← h, mul_add, mul_sum, roundEq]
  have h2 : ∀ j ∈ range 23, J * (roundEq t r y j * J ^ j) = roundEq t r y j * J ^ (j + 1) :=
    fun j _ ↦ by ring
  rw [sum_congr rfl h2, show y + 5 * (23 / 8) = 10 + y by omega]
  linear_combination (-(eqAt (lowPt t r) 7 * eqAt (groupPt t r) (10 + y) * J ^ 24)) *
    (CharTwo.two_eq_zero : (2 : E) = 0)

/-! ## The product weights -/

/-- A sum over the lane rows of a column, `Σ_y A v^(a + 5 y) B C = A B C v^a Σ_y v^(5 y)`. -/
theorem sum_col (v A B C : E) (a : ℕ) :
    ∑ y ∈ range 5, A * (v ^ (a + 5 * y) * B * C) = A * B * C * v ^ a * ∑ y ∈ range 5, v ^ (5 * y) := by
  rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by rw [pow_add]; ring

/-- `Σ_y A v^(a + 5 y) B = A B v^a Σ_y v^(5 y)`. -/
theorem sum_col2 (v A B : E) (a : ℕ) :
    ∑ y ∈ range 5, A * (v ^ (a + 5 * y) * B) = A * B * v ^ a * ∑ y ∈ range 5, v ^ (5 * y) := by
  rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by rw [pow_add]; ring

/-- The weight of equation `(j, l, z)` without its pack factor is `v^l T^z J^j`, `T = v^25`, `J = T^64`. -/
theorem wt_eq (u v : E) (p j l z : ℕ) : wt u v p j l z = u ^ p * (v ^ l * (v ^ 25) ^ z * ((v ^ 25) ^ 64) ^ j) := by
  rw [wt, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; ring_nf

/-- `H_j` at lane `x + 5 y`, bit `z`, as the verifier splits it. -/
theorem chiWeight_eq (u v : E) (p : ℕ) {j x : ℕ} (hj : j < 24) (hx : x < 5) (y z : ℕ) :
    chiWeight u v p j (x + 5 * y) z = u ^ p * ((v ^ 25) ^ 64) ^ (j + 1) *
      if j < 23 then (v ^ (x + 5 * y) + v ^ ((x + 1) % 5) * ∑ y ∈ range 5, v ^ (5 * y)) * (v ^ 25) ^ z +
          v ^ ((x + 4) % 5) * (∑ y ∈ range 5, v ^ (5 * y)) * (v ^ 25) ^ ((z + 1) % 64)
        else v ^ (x + 5 * y) * (v ^ 25) ^ z := by
  have hx5 : (x + 5 * y) % 5 = x := by omega
  unfold chiWeight
  split_ifs with h
  · simp only [thetaT, wt_eq, hx5, sum_col]
    ring
  · obtain rfl : j = 23 := by omega
    rw [wt_eq]; ring

/-- `hSum_x = Σ_(p, j, y, z) H_j[x + 5y, z] eq(r, row)`, the product weight's multilinear extension. -/
def hSum (u v : E) (x : ℕ) : E :=
  ∑ p ∈ range t.count, ∑ j ∈ range 24, ∑ y ∈ range 5, ∑ z ∈ range 64,
    chiWeight u v (t.first + p) j (x + 5 * y) z * eqAt r (t.row p j y z)

/-- The `z` sum of `H_j[x + 5y, ·]` against `eq(b, ·)`, from the bit moment and its shift. -/
theorem zsum_chiWeight (ht : t.pageLog ≤ t.log) (hr : r.length = t.rowVars) (u v : E) (p : ℕ) {j x : ℕ}
    (hj : j < 24) (hx : x < 5)
    (y : ℕ) :
    ∑ z ∈ range 64, chiWeight u v p j (x + 5 * y) z * eqAt (bitPt t r) z =
      u ^ p * ((v ^ 25) ^ 64) ^ (j + 1) *
        if j < 23 then
          (v ^ (x + 5 * y) + v ^ ((x + 1) % 5) * ∑ y ∈ range 5, v ^ (5 * y)) * moment (bitPt t r) (v ^ 25) +
            v ^ ((x + 4) % 5) * (∑ y ∈ range 5, v ^ (5 * y)) *
              (v ^ 25 * moment (bitPt t r) (v ^ 25) + eqAt (bitPt t r) 63 * (1 + (v ^ 25) ^ 64))
        else v ^ (x + 5 * y) * moment (bitPt t r) (v ^ 25) := by
  have hb := length_bitPt t r ht hr
  simp only [chiWeight_eq u v p hj hx]
  set K := u ^ p * ((v ^ 25) ^ 64) ^ (j + 1)
  set a := v ^ (x + 5 * y) + v ^ ((x + 1) % 5) * ∑ y ∈ range 5, v ^ (5 * y)
  set b := v ^ ((x + 4) % 5) * ∑ y ∈ range 5, v ^ (5 * y)
  split_ifs
  · rw [← sum_eqAt_shift _ hb, ← sum_bits_pow _ hb, mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun z _ ↦ by ring
  · rw [← sum_bits_pow _ hb, mul_sum, mul_sum]
    exact sum_congr rfl fun z _ ↦ by ring

/-- **`hSum` in closed form**, as the products of moments `conjugate` computes. -/
theorem hSum_eq (ht : t.pageLog ≤ t.log) (hr : r.length = t.rowVars) (u v : E) {x : ℕ} (hx : x < 5) :
    hSum t r u v x =
      u ^ t.first * moment (packPt t r) u * (moment (bitPt t r) (v ^ 25) * (v ^ x * ((v ^ 25) ^ 64 *
        ∑ y ∈ range 5, v ^ (5 * y) * allJ t r ((v ^ 25) ^ 64) y) + v ^ ((x + 1) % 5) *
          (∑ y ∈ range 5, v ^ (5 * y)) * ∑ y ∈ range 5, firstJ t r ((v ^ 25) ^ 64) y) +
        (v ^ 25 * moment (bitPt t r) (v ^ 25) + eqAt (bitPt t r) 63 * (1 + (v ^ 25) ^ 64)) *
          (v ^ ((x + 4) % 5) * ∑ y ∈ range 5, v ^ (5 * y)) * ∑ y ∈ range 5, firstJ t r ((v ^ 25) ^ 64) y) := by
  set J := (v ^ 25) ^ 64
  set cs := ∑ y ∈ range 5, v ^ (5 * y)
  set bits := moment (bitPt t r) (v ^ 25)
  set bS := v ^ 25 * bits + eqAt (bitPt t r) 63 * (1 + J)
  set A : ℕ → E := fun y ↦ (v ^ (x + 5 * y) + v ^ ((x + 1) % 5) * cs) * bits + v ^ ((x + 4) % 5) * cs * bS
  set B : ℕ → E := fun y ↦ v ^ (x + 5 * y) * bits
  have hp : ∀ p ∈ range t.count, ∑ j ∈ range 24, ∑ y ∈ range 5, ∑ z ∈ range 64,
      chiWeight u v (t.first + p) j (x + 5 * y) z * eqAt r (t.row p j y z) =
        eqAt (packPt t r) p * u ^ (t.first + p) *
          ∑ y ∈ range 5, ∑ j ∈ range 24, roundEq t r y j * J ^ (j + 1) * if j < 23 then A y else B y := by
    intro p hp
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun y hy ↦ ?_
    have hy := mem_range.mp hy
    rw [mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj := mem_range.mp hj
    have hz := zsum_chiWeight t r ht hr u v (t.first + p) hj hx y
    have e : ∀ z ∈ range 64, chiWeight u v (t.first + p) j (x + 5 * y) z * eqAt r (t.row p j y z) =
        eqAt (packPt t r) p * roundEq t r y j *
          (chiWeight u v (t.first + p) j (x + 5 * y) z * eqAt (bitPt t r) z) :=
      fun z hz ↦ by rw [eqAt_row t r ht hr p j y (mem_range.mp hz) (by omega), roundEq]; ring
    rw [sum_congr rfl e, ← mul_sum, hz]
    split_ifs <;> ring
  rw [hSum, sum_congr rfl hp, ← sum_mul, sum_eqAt_pow_range t r ht hr]
  congr 1
  have hy : ∀ y ∈ range 5, ∑ j ∈ range 24, roundEq t r y j * J ^ (j + 1) * (if j < 23 then A y else B y) =
      firstJ t r J y * (v ^ ((x + 1) % 5) * cs * bits + v ^ ((x + 4) % 5) * cs * bS) +
        J * allJ t r J y * (v ^ x * v ^ (5 * y) * bits) := by
    intro y _
    rw [sum_range_succ]
    have e : ∀ j ∈ range 23, roundEq t r y j * J ^ (j + 1) * (if j < 23 then A y else B y) =
        roundEq t r y j * J ^ (j + 1) * A y := fun j hj ↦ by simp only [mem_range.mp hj, ↓reduceIte]
    rw [sum_congr rfl e, ← sum_mul, sum_roundEq_succ]
    simp only [lt_irrefl, ↓reduceIte]
    simp only [A, B, firstJ, roundEq, pow_add]
    rw [show y + 5 * (23 / 8) = 10 + y by omega]
    linear_combination (v ^ x * v ^ (5 * y) * bits) *
      (eqAt (lowPt t r) 7 * eqAt (groupPt t r) (10 + y) * J ^ 24) * (CharTwo.two_eq_zero : (2 : E) = 0)
  rw [sum_congr rfl hy, sum_add_distrib, ← sum_mul]
  have e2 : ∑ y ∈ range 5, J * allJ t r J y * (v ^ x * v ^ (5 * y) * bits) =
      bits * v ^ x * J * ∑ y ∈ range 5, v ^ (5 * y) * allJ t r J y := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  rw [e2]; ring


/-- **The product weight at one conjugate** is `hSum`. -/
theorem conjugate_product (ht : t.pageLog ≤ t.log) (hr : r.length = t.rowVars) (u v : E) {x : ℕ} (hx : x < 5) :
    (conjugate t r u v).product x = hSum t r u v x := by
  rw [hSum_eq t r ht hr u v hx]
  simp only [conjugate, sum_eq, phi_eq, packPt, bitPt, lowPt, groupPt, allJ, firstJ, Nat.mod_eq_of_lt hx,
    show (2 : ℕ) ^ 6 = 64 from rfl]

/-! ## The linear weights -/

/-- `ownSum_x` is equation `j`'s own word `B_j[π(l), z + ρ(l)]` against `eq(r, row)`, in column `x`. -/
def ownSum (u v : E) (x : ℕ) : E :=
  ∑ p ∈ range t.count, ∑ j ∈ range 24, ∑ l ∈ range 25, ∑ z ∈ range 64,
    if keccakPi l % 5 = x then
      wt u v (t.first + p) j l z * eqAt r (t.row p j (keccakPi l / 5) ((z + keccakRho.getD l 0) % 64))
    else 0

theorem keccakRho_lt : ∀ l < 25, keccakRho.getD l 0 < 64 := by decide

theorem keccakPi_lt : ∀ l < 25, keccakPi l < 25 := by decide

/-- **`ownSum` in closed form**, from the pack moment, the lane's power, the rounds and the rotation. -/
theorem ownSum_eq (ht : t.pageLog ≤ t.log) (hr : r.length = t.rowVars) (u v : E) (x : ℕ) :
    ownSum t r u v x = ∑ l ∈ range 25, if keccakPi l % 5 = x then
      u ^ t.first * moment (packPt t r) u * v ^ l * allJ t r ((v ^ 25) ^ 64) (keccakPi l / 5) *
        rot (bitPt t r) (v ^ 25) (keccakRho.getD l 0) else 0 := by
  have hpl : ∀ p ∈ range t.count, ∑ j ∈ range 24, ∑ l ∈ range 25, ∑ z ∈ range 64,
      (if keccakPi l % 5 = x then
        wt u v (t.first + p) j l z * eqAt r (t.row p j (keccakPi l / 5) ((z + keccakRho.getD l 0) % 64))
        else 0) =
      eqAt (packPt t r) p * u ^ (t.first + p) * ∑ l ∈ range 25, if keccakPi l % 5 = x then
        v ^ l * allJ t r ((v ^ 25) ^ 64) (keccakPi l / 5) * rot (bitPt t r) (v ^ 25) (keccakRho.getD l 0)
      else 0 := by
    intro p hp
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun l hl ↦ ?_
    split_ifs with h
    · rw [← sum_roundEq_pow, rot]
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun z hz ↦ sum_congr rfl fun j hj ↦ ?_
      rw [eqAt_row t r ht hr p j _ (Nat.mod_lt _ (by omega))
        (by have := keccakPi_lt l (mem_range.mp hl); have := mem_range.mp hj; omega), wt_eq, roundEq]
      ring
    · simp
  rw [ownSum, sum_congr rfl hpl, ← sum_mul, sum_eqAt_pow_range t r ht hr, mul_sum]
  exact sum_congr rfl fun l _ ↦ by split_ifs <;> ring

/-- `Rot_64 = Rot_0`, the bit moment. -/
theorem rot_zero (b : List E) (hb : b.length = 6) (t : E) : rot b t 0 = moment b t := by
  rw [rot, ← sum_bits_pow b hb]
  exact sum_congr rfl fun z hz ↦ by simp [Nat.mod_eq_of_lt (mem_range.mp hz)]

theorem rot_sixtyFour (b : List E) (t : E) : rot b t 64 = rot b t 0 := by
  unfold rot; exact sum_congr rfl fun z _ ↦ by simp

/-- The verifier's downward recursion gives `Rot_(64 − n)`. -/
theorem foldl_rot (b : List E) (hb : b.length = 6) (t : E) :
    ∀ n ≤ 64, (List.range n).foldl (fun acc i ↦ t * acc + eqAt b (63 - i) * (1 + t ^ 64)) (moment b t) =
      rot b t (64 - n)
  | 0, _ => by rw [List.range_zero, List.foldl_nil, Nat.sub_zero, rot_sixtyFour, rot_zero b hb]
  | n + 1, hn => by
    rw [List.range_succ, List.foldl_append, foldl_rot b hb t n (by omega), List.foldl_cons, List.foldl_nil,
      show 64 - n = 63 - n + 1 by omega, ← rot_step b t (show 63 - n < 64 by omega),
      show 64 - (n + 1) = 63 - n by omega]

/-- **The linear weight at the first conjugate** is `hSum x + hSum (x − 2) + ownSum x`. -/
theorem conjugate_linear (ht : t.pageLog ≤ t.log) (hr : r.length = t.rowVars) (u v : E) {x : ℕ} (hx : x < 5) :
    (conjugate t r u v).linear x =
      hSum t r u v x + hSum t r u v ((x + 3) % 5) + ownSum t r u v x := by
  have hb := length_bitPt t r ht hr
  have hl : ∀ l ∈ range 25, (if keccakPi l % 5 = x then u ^ t.first * moment (packPt t r) u * v ^ l *
      allJ t r ((v ^ 25) ^ 64) (keccakPi l / 5) * rot (bitPt t r) (v ^ 25) (keccakRho.getD l 0) else 0) =
      if keccakPi l % 5 = x then u ^ t.first * moment (packPt t r) u * v ^ l *
        allJ t r (phi (v ^ 25) 6) (keccakPi l / 5) *
        (if keccakRho.getD l 0 = 0 then moment ((r.drop t.pageLog).take 6) (v ^ 25) else
          (List.range (64 - keccakRho.getD l 0)).foldl (fun acc i ↦ v ^ 25 * acc +
            eqAt ((r.drop t.pageLog).take 6) (63 - i) * (1 + phi (v ^ 25) 6))
            (moment ((r.drop t.pageLog).take 6) (v ^ 25)))
      else 0 := by
    intro l hl
    have hρ := keccakRho_lt l (mem_range.mp hl)
    rw [phi_eq, show (2 : ℕ) ^ 6 = 64 from rfl]
    split_ifs with h1 h2
    · rw [h2, rot_zero _ hb]; rfl
    · rw [← bitPt, foldl_rot _ hb _ _ (by omega), Nat.sub_sub_self hρ.le]
    · rfl
  have hc := conjugate_product t r ht hr u v hx
  have hc3 := conjugate_product t r ht hr u v (show (x + 3) % 5 < 5 by omega)
  rw [ownSum_eq t r ht hr, sum_congr rfl hl, ← hc, ← hc3]
  simp only [conjugate, sum_eq, allJ, lowPt, groupPt, packPt]

/-! ## The raw weight -/

/-- The call coordinates of the raw slot's point. -/
def callPt : List E := r.take 4
/-- The pack coordinates of the raw slot's point. -/
def rawPackPt : List E := (r.drop 4).take packs.log
/-- The lane coordinates of the raw slot's point. -/
def lanePt : List E := (r.drop (4 + packs.log)).take 6
/-- The coordinates above the `64` lanes, where each raw row has a zero bit. -/
def restPt : List E := r.drop (10 + packs.log)

theorem raw_split : r = callPt r ++ (rawPackPt packs r ++ (lanePt packs r ++ restPt packs r)) := by
  have e1 : r.drop (4 + packs.log) = (r.drop 4).drop packs.log := by simp only [List.drop_drop]
  have e2 : r.drop (10 + packs.log) = ((r.drop 4).drop packs.log).drop 6 := by
    simp only [List.drop_drop]; congr 1; omega
  simp only [callPt, rawPackPt, lanePt, restPt, e1, e2, List.take_append_drop]

/-- `Π (1 + x)` over a point is `eq` at `0`. -/
theorem foldl_one_add : ∀ (l : List E) (c : E), l.foldl (fun a x ↦ a * (1 + x)) c = c * eqAt l 0
  | [], c => by simp [eqAt_nil]
  | x :: l, c => by
    rw [List.foldl_cons, foldl_one_add l, show (0 : ℕ) = 0 + 2 * 0 from rfl, eqAt_cons x l 0 0 (by omega)]
    simp only [zero_ne_one, ↓reduceIte]; ring

/-- **`eq` of a raw row splits** into the call, the pack, the lane, and the empty coordinates above. -/
theorem eqAt_raw (hr : packs.callVars + 6 ≤ r.length) {i p l : ℕ} (hi : i < 16) (hp : p < packs.count)
    (hl : l < 64) :
    eqAt r (l * packs.calls + 16 * p + i) = eqAt (callPt r) i * eqAt (rawPackPt packs r) p *
      (eqAt (lanePt packs r) l * (restPt packs r).foldl (fun a x ↦ a * (1 + x)) 1) := by
  have h4 : (callPt r).length = 4 := by simp [callPt, Packs.callVars] at hr ⊢; omega
  have hlog : (rawPackPt packs r).length = packs.log := by simp [rawPackPt, Packs.callVars] at hr ⊢; omega
  have h6 : (lanePt packs r).length = 6 := by simp [lanePt, Packs.callVars] at hr ⊢; omega
  have hidx : l * packs.calls + 16 * p + i =
      i + 2 ^ (callPt r).length * (p + 2 ^ (rawPackPt packs r).length * (l + 2 ^ (lanePt packs r).length * 0)) := by
    rw [h4, hlog, h6, Packs.calls, pack]; ring
  rw [hidx]
  conv_lhs => arg 1; rw [raw_split packs r]
  rw [eqAt_append _ _ (by rw [h4]; omega), eqAt_append _ _ (by rw [hlog]; exact hp),
    eqAt_append _ _ (by rw [h6]; omega), foldl_one_add, one_mul]
  ring

/-- `rawSum` is each raw word's weight in the Frobenius form against `eq(r, row)`, at one conjugate. -/
def rawSum (u v : E) (e : ℕ → K) : E :=
  ∑ p ∈ range packs.count, ∑ i ∈ range 16, ∑ l ∈ range 50,
    eqAt r (l * packs.calls + 16 * p + i) * (ofK (e i) * ∑ z ∈ range 64, ofK (mu z) * rawBitWeight u v p l z)

/-- The raw bit weights against `μ` are the moments `Θ`, `Θ'` at `T = v^25`. -/
theorem sum_mu_rawBitWeight (u v : E) (p l : ℕ) :
    ∑ z ∈ range 64, ofK (mu z) * rawBitWeight u v p l z = u ^ p *
      if l < 25 then (v ^ l + v ^ ((l % 5 + 1) % 5) * ∑ y ∈ range 5, v ^ (5 * y)) * (rawMoments (v ^ 25)).1 +
          v ^ ((l % 5 + 4) % 5) * (∑ y ∈ range 5, v ^ (5 * y)) * (rawMoments (v ^ 25)).2
        else ((v ^ 25) ^ 64) ^ 24 * v ^ (l - 25) * (rawMoments (v ^ 25)).1 := by
  rw [rawMoments_eq]
  unfold rawBitWeight
  split_ifs
  · simp only [thetaT, wt_eq, pow_zero, mul_one, sum_col2]
    generalize ∑ y ∈ range 5, v ^ (5 * y) = cs
    rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun z _ ↦ by ring
  · simp only [wt_eq]
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun z _ ↦ by ring

/-- **`rawSum` in closed form**, from the pack moment, the calls' embedding, and the lanes against `Θ`, `Θ'`. -/
theorem rawSum_eq (hr : packs.callVars + 6 ≤ r.length) (u v : E) (e : ℕ → K) :
    rawSum packs r u v e = moment (rawPackPt packs r) u * (∑ i ∈ range 16, eqAt (callPt r) i * ofK (e i)) *
      ∑ l ∈ range 50, eqAt (lanePt packs r) l * (restPt packs r).foldl (fun a x ↦ a * (1 + x)) 1 *
        if l < 25 then (v ^ l + v ^ ((l % 5 + 1) % 5) * ∑ y ∈ range 5, v ^ (5 * y)) * (rawMoments (v ^ 25)).1 +
            v ^ ((l % 5 + 4) % 5) * (∑ y ∈ range 5, v ^ (5 * y)) * (rawMoments (v ^ 25)).2
          else ((v ^ 25) ^ 64) ^ 24 * v ^ (l - 25) * (rawMoments (v ^ 25)).1 := by
  have hp : ∀ p ∈ range packs.count, ∑ i ∈ range 16, ∑ l ∈ range 50,
      eqAt r (l * packs.calls + 16 * p + i) * (ofK (e i) * ∑ z ∈ range 64, ofK (mu z) * rawBitWeight u v p l z) =
        eqAt (rawPackPt packs r) p * u ^ p * ((∑ i ∈ range 16, eqAt (callPt r) i * ofK (e i)) *
          ∑ l ∈ range 50, eqAt (lanePt packs r) l * (restPt packs r).foldl (fun a x ↦ a * (1 + x)) 1 *
            if l < 25 then (v ^ l + v ^ ((l % 5 + 1) % 5) * ∑ y ∈ range 5, v ^ (5 * y)) * (rawMoments (v ^ 25)).1 +
                v ^ ((l % 5 + 4) % 5) * (∑ y ∈ range 5, v ^ (5 * y)) * (rawMoments (v ^ 25)).2
              else ((v ^ 25) ^ 64) ^ 24 * v ^ (l - 25) * (rawMoments (v ^ 25)).1) := by
    intro p hp
    rw [sum_mul_sum, mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun l hl ↦ ?_
    rw [eqAt_raw packs r hr (mem_range.mp hi) (mem_range.mp hp) (by have := mem_range.mp hl; omega),
      sum_mu_rawBitWeight u v p l]
    ring
  have hlog : (rawPackPt packs r).length = packs.log := by simp [rawPackPt, Packs.callVars] at hr ⊢; omega
  have hm : ∑ p ∈ range packs.count, eqAt (rawPackPt packs r) p * u ^ p = moment (rawPackPt packs r) u := by
    rw [← sum_eqAt_pow, hlog]; rfl
  rw [rawSum, sum_congr rfl hp, ← sum_mul, hm, mul_assoc]

/-- The `50` raw lanes regrouped by column, the inputs through θ and the outputs directly. -/
theorem sum_lanes (eL : ℕ → E) (v cs A B J : E) :
    ∑ l ∈ range 50, eL l * (if l < 25 then (v ^ l + v ^ ((l % 5 + 1) % 5) * cs) * A + v ^ ((l % 5 + 4) % 5) * cs * B
      else J * v ^ (l - 25) * A) =
      A * (∑ x ∈ range 5, ((∑ y ∈ range 5, eL (x + 5 * y) * v ^ (x + 5 * y)) +
          (∑ y ∈ range 5, eL (x + 5 * y)) * (v ^ ((x + 1) % 5) * cs)) +
        J * ∑ x ∈ range 5, ∑ y ∈ range 5, eL (25 + x + 5 * y) * v ^ (x + 5 * y)) +
      B * ∑ x ∈ range 5, (∑ y ∈ range 5, eL (x + 5 * y)) * (v ^ ((x + 4) % 5) * cs) := by
  simp only [sum_range_succ, sum_range_zero, zero_add]
  norm_num
  ring

/-- **The raw weight at one conjugate** is `rawSum`. -/
theorem rawConjugate_eq (hr : packs.callVars + 6 ≤ r.length) (u v : E) (e : ℕ → K) :
    rawConjugate packs r u v e = rawSum packs r u v e := by
  rw [rawSum_eq packs r hr, sum_lanes]
  simp only [rawConjugate, sum_eq, rawPackPt, callPt, lanePt, restPt, phi_eq, show (2 : ℕ) ^ 6 = 64 from rfl]
  ring

end Pi1.Proof

end
