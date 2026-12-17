-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-A; `docs/ZK_PLAIN_WHIR.md` §1–§3).
import Mathlib

/-!
# The cube: `eq`, multilinear extensions, the lane–in-lane split, tensors

Over any commutative ring `R`, for cube points `x : Fin m → Bool` (coordinate `b` is bit `b` of the word index,
`bitsOf`):

* `prodW a c x = Π_b (x_b ? a_b : c_b)`: one product weight covers both `eq(p, x) = prodW p (1 − p) x` (`cubeEq`)
  and the novel basis `X_x(y) = Π_{b ∈ x} Ŵ_b(y) = prodW Ŵ(y) 1 x` (`ZkAlg.Novel`);
* `sum_prodW_append` (the split): on `Fin (r + s)` coordinates, `Σ_z G z · prodW (a ++ a') (c ++ c') z =
  Σ_y prodW a' c' y · Σ_x G (x ++ y) · prodW a c x`; `sum_prodW_tensor`: for `G = U ⊗ V` it is the product of the
  two sums;
* `mle G p = Σ_x G x · eq(p, x)`; `mle_append` (lane–in-lane: `f(p^in, p^lane) = Σ_s eq(p^lane, s) L_s(p^in)` with
  `L_s` the lane `s` of `f`), `mle_tensor`; `mle_affine`: a product of affine functions of distinct coordinates is
  its own multilinear extension;
* `bitsOf (d + s) (x + 2^d y) = bitsOf d x ++ bitsOf s y` for `x < 2^d` (`bitsOf_add`): word index `x + 2^d s` is
  the cube point (in-lane bits, lane bits); `bitsEquiv : Fin (2^m) ≃ (Fin m → Bool)`.
-/

set_option linter.unusedSectionVars false

namespace ZkAlg

variable {R : Type*} [CommRing R]

/-! ## Product weights -/

/-- `Π_b (x_b ? a_b : c_b)`. -/
def prodW {m : ℕ} (a c : Fin m → R) (x : Fin m → Bool) : R := ∏ b, if x b then a b else c b

/-- **`eq(p, x) = Π_b (x_b ? p_b : 1 − p_b)`.** -/
def cubeEq {m : ℕ} (p : Fin m → R) (x : Fin m → Bool) : R := ∏ b, if x b then p b else 1 - p b

theorem cubeEq_eq_prodW {m : ℕ} (p : Fin m → R) (x : Fin m → Bool) : cubeEq p x = prodW p (1 - p) x := rfl

/-- In characteristic `2`, `eq(p, x) = Π_b (1 + p_b + x_b)`. -/
theorem cubeEq_charTwo [CharP R 2] {m : ℕ} (p : Fin m → R) (x : Fin m → Bool) :
    cubeEq p x = ∏ b, (1 + p b + if x b then 1 else 0) := by
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  split_ifs
  · linear_combination (-1 : R) * h2
  · linear_combination (-(p b)) * h2

/-- **The sum of a product over the cube is the product of the sums.** -/
theorem sum_prod_cube {m : ℕ} (h : Fin m → Bool → R) :
    ∑ x : Fin m → Bool, ∏ b, h b (x b) = ∏ b, (h b true + h b false) := by
  classical
  rw [← Fintype.prod_sum (fun b v ↦ h b v)]
  exact Finset.prod_congr rfl fun b _ ↦ (Fintype.sum_bool _)


/-! ## The split along `Fin (r + s)` -/

theorem sum_cube_append {r s : ℕ} {M : Type*} [AddCommMonoid M] (G : (Fin (r + s) → Bool) → M) :
    ∑ z, G z = ∑ y : Fin s → Bool, ∑ x : Fin r → Bool, G (Fin.append x y) := by
  rw [← (Fin.appendEquiv r s).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem prodW_append {r s : ℕ} (a c : Fin r → R) (a' c' : Fin s → R) (x : Fin r → Bool) (y : Fin s → Bool) :
    prodW (Fin.append a a') (Fin.append c c') (Fin.append x y) = prodW a c x * prodW a' c' y := by
  simp only [prodW, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

theorem cubeEq_append {r s : ℕ} (p : Fin r → R) (q : Fin s → R) (x : Fin r → Bool) (y : Fin s → Bool) :
    cubeEq (Fin.append p q) (Fin.append x y) = cubeEq p x * cubeEq q y := by
  simp only [cubeEq, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

/-- **The split**: summing against a product weight on `r + s` coordinates, the last `s` outside. -/
theorem sum_prodW_append {r s : ℕ} (G : (Fin (r + s) → Bool) → R) (a c : Fin r → R) (a' c' : Fin s → R) :
    ∑ z, G z * prodW (Fin.append a a') (Fin.append c c') z =
      ∑ y, prodW a' c' y * ∑ x, G (Fin.append x y) * prodW a c x := by
  rw [sum_cube_append]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [prodW_append]; ring

/-- The tensor `U ⊗ V` on `r + s` coordinates: `(U ⊗ V)(x ++ y) = U x · V y`. -/
def tensor {r s : ℕ} {S : Type*} [Mul S] (U : (Fin r → Bool) → S) (V : (Fin s → Bool) → S) :
    (Fin (r + s) → Bool) → S :=
  fun z ↦ U (fun b ↦ z (Fin.castAdd s b)) * V (fun b ↦ z (Fin.natAdd r b))

theorem tensor_append {r s : ℕ} {S : Type*} [Mul S] (U : (Fin r → Bool) → S) (V : (Fin s → Bool) → S)
    (x : Fin r → Bool) (y : Fin s → Bool) : tensor U V (Fin.append x y) = U x * V y := by
  simp only [tensor, Fin.append_left, Fin.append_right]

theorem tensor_map {r s : ℕ} {S T : Type*} [Mul S] [Mul T] (f : S →ₙ* T) (U : (Fin r → Bool) → S)
    (V : (Fin s → Bool) → S) :
    (fun z ↦ f (tensor U V z)) = tensor (fun x ↦ f (U x)) (fun y ↦ f (V y)) := by
  funext z; simp only [tensor, map_mul]

/-- **The tensor's sum is the product of the sums.** -/
theorem sum_prodW_tensor {r s : ℕ} (U : (Fin r → Bool) → R) (V : (Fin s → Bool) → R) (a c : Fin r → R)
    (a' c' : Fin s → R) :
    ∑ z, tensor U V z * prodW (Fin.append a a') (Fin.append c c') z =
      (∑ x, U x * prodW a c x) * ∑ y, V y * prodW a' c' y := by
  rw [sum_prodW_append, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [tensor_append]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

/-! ## Multilinear extensions -/

/-- **The multilinear extension** `G(p) = Σ_x G(x) eq(p, x)`. -/
def mle {m : ℕ} (G : (Fin m → Bool) → R) (p : Fin m → R) : R := ∑ x, G x * cubeEq p x

theorem mle_add {m : ℕ} (G H : (Fin m → Bool) → R) (p : Fin m → R) : mle (G + H) p = mle G p + mle H p := by
  simp [mle, add_mul, Finset.sum_add_distrib]

theorem mle_smul {m : ℕ} (a : R) (G : (Fin m → Bool) → R) (p : Fin m → R) : mle (a • G) p = a * mle G p := by
  simp [mle, Finset.mul_sum, mul_assoc]

/-- **The lane–in-lane split**: `G(p ++ q) = Σ_y eq(q, y) · G(·, y)(p)`. -/
theorem mle_append {r s : ℕ} (G : (Fin (r + s) → Bool) → R) (p : Fin r → R) (q : Fin s → R) :
    mle G (Fin.append p q) = ∑ y, cubeEq q y * mle (fun x ↦ G (Fin.append x y)) p := by
  unfold mle
  have h1 : (1 : Fin (r + s) → R) - Fin.append p q = Fin.append (1 - p) (1 - q) := by
    funext b
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) b <;> simp
  simp only [cubeEq_eq_prodW, h1]
  exact sum_prodW_append G p (1 - p) q (1 - q)

/-- **The tensor's extension**: `(U ⊗ V)(p ++ q) = U(p) V(q)`. -/
theorem mle_tensor {r s : ℕ} (U : (Fin r → Bool) → R) (V : (Fin s → Bool) → R) (p : Fin r → R)
    (q : Fin s → R) : mle (tensor U V) (Fin.append p q) = mle U p * mle V q := by
  unfold mle
  have h1 : (1 : Fin (r + s) → R) - Fin.append p q = Fin.append (1 - p) (1 - q) := by
    funext b
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) b <;> simp
  simp only [cubeEq_eq_prodW, h1]
  exact sum_prodW_tensor U V p (1 - p) q (1 - q)

/-- **A product of affine functions of the coordinates is its own multilinear extension**:
`Σ_x Π_b (u_b + v_b x_b) eq(p, x) = Π_b (u_b + v_b p_b)`. -/
theorem mle_affine {m : ℕ} (u v : Fin m → R) (p : Fin m → R) :
    mle (fun x ↦ ∏ b, (u b + v b * if x b then 1 else 0)) p = ∏ b, (u b + v b * p b) := by
  unfold mle cubeEq
  simp_rw [← Finset.prod_mul_distrib]
  rw [sum_prod_cube (fun b v' ↦ (u b + v b * if v' then 1 else 0) * if v' then p b else 1 - p b)]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  simp only [ite_true, ite_false, Bool.false_eq_true]
  ring

/-- **Separation's products**: `t ↦ Π_{b ∈ B} (t_b − κ_b)` on the cube extends to itself. -/
theorem mle_prod_sub {m : ℕ} (B : Finset (Fin m)) (κ : Fin m → R) (p : Fin m → R) :
    mle (fun x ↦ ∏ b ∈ B, ((if x b then 1 else 0) - κ b)) p = ∏ b ∈ B, (p b - κ b) := by
  classical
  have key := mle_affine (fun b ↦ if b ∈ B then -κ b else 1) (fun b ↦ if b ∈ B then 1 else 0) p
  have e : ∀ t : Fin m → R, ∏ b, ((if b ∈ B then -κ b else 1) + (if b ∈ B then 1 else 0) * t b) =
      ∏ b ∈ B, (t b - κ b) := by
    intro t
    rw [← Finset.prod_subset (Finset.subset_univ B) (fun b _ hb ↦ by simp [hb])]
    refine Finset.prod_congr rfl fun b hb ↦ ?_
    simp only [hb, ite_true]; ring
  rw [e p] at key
  rw [← key]
  unfold mle
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  exact congrArg (· * cubeEq p x) (e (fun b ↦ if x b then 1 else 0)).symm

/-! ## Word indices and cube points -/

/-- The cube point of a word index: coordinate `b` is bit `b`. -/
def bitsOf (m i : ℕ) : Fin m → Bool := fun b ↦ i.testBit b

/-- **Word index `x + 2^d y` (`x < 2^d`) is the cube point `bits x ++ bits y`**: in-lane bits first, then the
lane bits. -/
theorem bitsOf_add {d s x : ℕ} (y : ℕ) (hx : x < 2 ^ d) :
    bitsOf (d + s) (x + 2 ^ d * y) = Fin.append (bitsOf d x) (bitsOf s y) := by
  funext b
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) b
  · rw [Fin.append_left]
    simp only [bitsOf, Fin.val_castAdd]
    rw [add_comm, Nat.testBit_two_pow_mul_add y hx]
    simp [i.isLt]
  · rw [Fin.append_right]
    simp only [bitsOf, Fin.val_natAdd]
    rw [add_comm, Nat.testBit_two_pow_mul_add y hx]
    simp

/-- `bitsOf` is injective on `[0, 2^m)`. -/
theorem bitsOf_injective (m : ℕ) : Function.Injective (fun i : Fin (2 ^ m) ↦ bitsOf m i) := by
  intro i j h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < m
  · exact congrFun h ⟨b, hb⟩
  · have hi : (i : ℕ) < 2 ^ b := lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hj : (j : ℕ) < 2 ^ b := lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow hi, Nat.testBit_lt_two_pow hj]

/-- **Word indices are cube points**: `Fin (2^m) ≃ (Fin m → Bool)` by the bits. -/
noncomputable def bitsEquiv (m : ℕ) : Fin (2 ^ m) ≃ (Fin m → Bool) :=
  Equiv.ofBijective (fun i ↦ bitsOf m i)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨bitsOf_injective m, by simp⟩)

theorem bitsEquiv_apply (m : ℕ) (i : Fin (2 ^ m)) : bitsEquiv m i = bitsOf m i := rfl

/-- A table on word indices as a function on the cube. -/
noncomputable def ofIdx {m : ℕ} {S : Type*} (t : Fin (2 ^ m) → S) : (Fin m → Bool) → S :=
  fun x ↦ t ((bitsEquiv m).symm x)

theorem ofIdx_bitsOf {m : ℕ} {S : Type*} (t : Fin (2 ^ m) → S) (i : Fin (2 ^ m)) :
    ofIdx t (bitsOf m i) = t i := by
  simp [ofIdx, ← bitsEquiv_apply]

/-- A sum over word indices is a sum over the cube. -/
theorem sum_idx_eq_sum_cube {m : ℕ} {M : Type*} [AddCommMonoid M] (g : Fin (2 ^ m) → M)
    (h : (Fin m → Bool) → M) (hg : ∀ i, g i = h (bitsOf m i)) : ∑ i, g i = ∑ x, h x := by
  rw [← (bitsEquiv m).sum_comp]
  exact Finset.sum_congr rfl fun i _ ↦ hg i

end ZkAlg
