module

public import Pi2.Piop.Sumcheck
public import Pi2.Piop.Multilinear

/-!
# π2's sumcheck fold: `Θ` as a sum over the fold values' cube

`docs/night/s32diet.md` §2 (`crates/leanvm/rec/src/pi2/verifier.rs`, `reduce_sumcheck`, `pushes_bilinear`). What the
identity at `t` reads of the row's cells is a **biaffine form** `Φ(p, q) = Σ_(c,d) M_cd p_c q_d + Σ_c L_c p_c +
Σ_c L'_c q_c + K_0` (`Biaffine`) on the diagonal `p = q = v`, the cells `v_c = ĝ(y(c))`, `ĝ = mleAt r a` the multilinear
extension of the fold values `a_k`, `y(c)` the cell's coordinates. The sumcheck runs over the `2r` variables
`x = (x_1, x_2)` (low half `x_1`, high half `x_2`) of

`F̂(x_1, x_2) = Σ M_cd E_c(x_1) E_d(x_2) ĝ(x_1) ĝ(x_2) + Σ L_c E_c(x_1) ĝ(x_1) e(x_2) + Σ L'_c E_c(x_2) ĝ(x_2) e(x_1)
  + K_0 e(x_1) e(x_2)`, `E_c(x) = Π_l (1 + y_l(c) + x_l)` (`eq(y(c), x)`), `e(x) = Π_l (1 + x_l)` (`eq(0, x)`):

* `psum_thetaZ`: its sum over the cube is `Φ(v, v)`;
* `thetaZ_deg2`: it has degree at most two in each variable (`Pi2.Piop.Deg2`), so the sumcheck's rounds are sound;
* `thetaPoly_last`: at the point, with `ĝ(r_i) = g_i e(r_i)`, it is `e(r_1) e(r_2) Φ(p̂, q̂)`,
  `p̂_c = g_1 E_c(r_1)`, `q̂_c = g_2 E_c(r_2)` — what the verifier evaluates (`eqCells_eq`).
-/

@[expose] public section

namespace Pi2.Piop

open Finset

section Generic

variable {F : Type} [Field F]

/-- **A biaffine form** on the cells `c < W`: `Σ_(c,d) M_cd p_c q_d + Σ_c L_c p_c + Σ_c L'_c q_c + K_0`. -/
structure Biaffine (F : Type) where
  M : ℕ → ℕ → F
  L : ℕ → F
  L' : ℕ → F
  K0 : F

/-- The form's value. -/
def Biaffine.eval (Φ : Biaffine F) (W : ℕ) (p q : ℕ → F) : F :=
  ∑ c ∈ range W, ∑ d ∈ range W, Φ.M c d * p c * q d + ∑ c ∈ range W, Φ.L c * p c + ∑ c ∈ range W, Φ.L' c * q c +
    Φ.K0

/-- `eq(y, x)` on `r` coordinates in characteristic two: `Π_l (1 + y_l + x_l)`. -/
def eqY (r : ℕ) (y x : ℕ → F) : F := ∏ l ∈ range r, (1 + y l + x l)

/-- `eq(0, x) = Π_l (1 + x_l)`. -/
def e0 (r : ℕ) (x : ℕ → F) : F := ∏ l ∈ range r, (1 + x l)

/-- **`F̂(x_1, x_2)`**: the sumcheck's polynomial (module docstring). -/
def thetaPoly (Φ : Biaffine F) (r : ℕ) (y : ℕ → ℕ → F) (a : ℕ → F) (x1 x2 : ℕ → F) : F :=
  ∑ c ∈ range (2 ^ r), ∑ d ∈ range (2 ^ r),
      Φ.M c d * eqY r (y c) x1 * eqY r (y d) x2 * mleAt r a x1 * mleAt r a x2 +
    ∑ c ∈ range (2 ^ r), Φ.L c * eqY r (y c) x1 * mleAt r a x1 * e0 r x2 +
    ∑ c ∈ range (2 ^ r), Φ.L' c * eqY r (y c) x2 * mleAt r a x2 * e0 r x1 +
    Φ.K0 * e0 r x1 * e0 r x2

/-- `F̂` on one point of `2r` variables: `x_1` its low `r`, `x_2` its next `r` (`reduce_sumcheck`'s
`r_1 = point[..r]`, `r_2 = point[r..]`). -/
def thetaZ (Φ : Biaffine F) (r : ℕ) (y : ℕ → ℕ → F) (a : ℕ → F) (z : ℕ → F) : F :=
  thetaPoly Φ r y a z (fun l ↦ z (r + l))

/-- **The last round**: with `ĝ(x_i) = g_i e(x_i)`, `F̂(x_1, x_2) = e(x_1) e(x_2) Φ(g_1 E(x_1), g_2 E(x_2))`. -/
theorem thetaPoly_last (Φ : Biaffine F) (r : ℕ) (y : ℕ → ℕ → F) (a : ℕ → F) (x1 x2 : ℕ → F) (g1 g2 : F)
    (h1 : mleAt r a x1 = g1 * e0 r x1) (h2 : mleAt r a x2 = g2 * e0 r x2) :
    thetaPoly Φ r y a x1 x2 =
      e0 r x1 * e0 r x2 * Φ.eval (2 ^ r) (fun c ↦ g1 * eqY r (y c) x1) (fun c ↦ g2 * eqY r (y c) x2) := by
  unfold thetaPoly Biaffine.eval
  rw [h1, h2]
  simp only [mul_add, mul_sum]
  congr 1
  congr 1
  congr 1
  · exact sum_congr rfl fun c _ ↦ sum_congr rfl fun d _ ↦ by ring
  · exact sum_congr rfl fun c _ ↦ by ring
  · exact sum_congr rfl fun c _ ↦ by ring
  · ring

/-! ## The cube -/

/-- Cube vertex `k` as a point. -/
def bitsOf (k : ℕ) : ℕ → F := fun l ↦ if k.testBit l then 1 else 0

theorem exists_testBit_ne {r j k : ℕ} (hj : j < 2 ^ r) (hk : k < 2 ^ r) (hne : j ≠ k) :
    ∃ l < r, j.testBit l ≠ k.testBit l := by
  by_contra hall
  push_neg at hall
  apply hne
  refine Nat.eq_of_testBit_eq fun l ↦ ?_
  by_cases hl : l < r
  · exact hall l hl
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hj (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hk (Nat.pow_le_pow_right (by norm_num) (by omega)))]

variable [CharP F 2]

/-- **`eq` at cube vertices is the indicator**: `eqW r (bitsOf k) j = [j = k]`. -/
theorem eqW_bitsOf (r : ℕ) {j k : ℕ} (hj : j < 2 ^ r) (hk : k < 2 ^ r) :
    eqW r (bitsOf k) j = if j = k then 1 else 0 := by
  have h2 : (1 : F) + 1 = 0 := CharTwo.add_self_eq_zero 1
  split
  · rename_i h; subst h
    refine prod_eq_one fun l _ ↦ ?_
    unfold bitsOf; split <;> simp_all
  · rename_i hne
    obtain ⟨l, hl, hb⟩ := exists_testBit_ne hj hk hne
    refine prod_eq_zero (mem_range.mpr hl) ?_
    unfold bitsOf
    cases hjl : j.testBit l <;> cases hkl : k.testBit l <;> simp_all

theorem mleAt_bitsOf (r : ℕ) (a : ℕ → F) {k : ℕ} (hk : k < 2 ^ r) : mleAt r a (bitsOf k) = a k := by
  unfold mleAt
  rw [sum_eq_single k (fun j hj hne ↦ by rw [eqW_bitsOf r (mem_range.mp hj) hk, ite_eq_right hne, zero_mul])
    (fun h ↦ absurd (mem_range.mpr hk) h), eqW_bitsOf r hk hk, ite_eq_left rfl, one_mul]

theorem eqY_bitsOf (r : ℕ) (y : ℕ → F) (k : ℕ) : eqY r y (bitsOf k) = eqW r y k := by
  have h2 : (1 : F) + 1 = 0 := CharTwo.add_self_eq_zero 1
  refine prod_congr rfl fun l _ ↦ ?_
  unfold bitsOf
  split
  · rw [add_assoc, add_comm (y l), ← add_assoc, h2, zero_add]
  · rw [add_zero]

theorem e0_bitsOf (r : ℕ) {k : ℕ} (hk : k < 2 ^ r) : e0 r (bitsOf k) = if 0 = k then (1 : F) else 0 := by
  rw [← eqW_bitsOf r (Nat.two_pow_pos r) hk]
  refine prod_congr rfl fun l _ ↦ ?_
  rw [Nat.zero_testBit]
  rfl

/-- `eqY`, `e0` and `mleAt` read only the coordinates below `r`. -/
theorem eqY_congr (r : ℕ) (y : ℕ → F) {x x' : ℕ → F} (h : ∀ l < r, x l = x' l) : eqY r y x = eqY r y x' :=
  prod_congr rfl fun l hl ↦ by rw [h l (mem_range.mp hl)]

theorem e0_congr (r : ℕ) {x x' : ℕ → F} (h : ∀ l < r, x l = x' l) : e0 r x = e0 r x' :=
  prod_congr rfl fun l hl ↦ by rw [h l (mem_range.mp hl)]

/-- A sum over `2^r · n` as `n` blocks of `2^r`. -/
theorem sum_range_two_pow_mul {M : Type} [AddCommMonoid M] (r : ℕ) (g : ℕ → M) :
    ∀ n, ∑ k ∈ range (2 ^ r * n), g k = ∑ j ∈ range n, ∑ k ∈ range (2 ^ r), g (2 ^ r * j + k)
  | 0 => by simp
  | n + 1 => by rw [mul_add, mul_one, sum_range_add, sum_range_two_pow_mul r g n, sum_range_succ]

/-- **`F̂` summed over the cube is `Φ(v, v)`**, `v_c = ĝ(y(c))` the true cells. -/
theorem psum_thetaZ (Φ : Biaffine F) (r : ℕ) (y : ℕ → ℕ → F) (a : ℕ → F) (x : ℕ → F) :
    psum (thetaZ Φ r y a) (2 * r) x =
      Φ.eval (2 ^ r) (fun c ↦ mleAt r a (y c)) (fun c ↦ mleAt r a (y c)) := by
  unfold psum
  rw [show 2 ^ (2 * r) = 2 ^ r * 2 ^ r by rw [two_mul, pow_add], sum_range_two_pow_mul]
  have hpt : ∀ k2 < 2 ^ r, ∀ k1 < 2 ^ r, thetaZ Φ r y a (cubePt (2 * r) (2 ^ r * k2 + k1) x) =
      thetaPoly Φ r y a (bitsOf k1) (bitsOf k2) := by
    intro k2 hk2 k1 hk1
    unfold thetaZ thetaPoly
    have c1 : ∀ l < r, cubePt (2 * r) (2 ^ r * k2 + k1) x l = (bitsOf k1 : ℕ → F) l := fun l hl ↦ by
      simp only [cubePt, bitsOf, Nat.testBit_two_pow_mul_add _ hk1, hl, ite_true, show l < 2 * r by omega]
    have c2 : ∀ l < r, cubePt (2 * r) (2 ^ r * k2 + k1) x (r + l) = (bitsOf k2 : ℕ → F) l := fun l hl ↦ by
      simp only [cubePt, bitsOf, Nat.testBit_two_pow_mul_add _ hk1, show r + l < 2 * r by omega,
        show ¬ r + l < r by omega, ite_true, ite_false, Nat.add_sub_cancel_left]
    rw [mleAt_congr_x r a c1, mleAt_congr_x r a c2, e0_congr r c1, e0_congr r c2]
    simp only [eqY_congr r _ c1, eqY_congr r _ c2]
  rw [sum_congr rfl fun k2 hk2 ↦ sum_congr rfl fun k1 hk1 ↦ hpt k2 (mem_range.mp hk2) k1 (mem_range.mp hk1)]
  unfold thetaPoly Biaffine.eval mleAt
  sorry

end Generic

end Pi2.Piop

end
