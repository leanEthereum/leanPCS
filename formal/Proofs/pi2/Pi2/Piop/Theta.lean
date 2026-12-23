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
  push Not at hall
  apply hne
  refine Nat.eq_of_testBit_eq fun l ↦ ?_
  by_cases hl : l < r
  · exact hall l hl
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hj (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hk (Nat.pow_le_pow_right (by norm_num) (by omega)))]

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

/-- Four sums, the inner pair brought out. -/
theorem sum_swap4 {M : Type} [AddCommMonoid M] (s t : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → M) :
    ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ t, ∑ d ∈ t, f a b c d = ∑ c ∈ t, ∑ d ∈ t, ∑ a ∈ s, ∑ b ∈ s, f a b c d := by
  calc _ = ∑ a ∈ s, ∑ c ∈ t, ∑ b ∈ s, ∑ d ∈ t, f a b c d := sum_congr rfl fun _ _ ↦ sum_comm
    _ = ∑ a ∈ s, ∑ c ∈ t, ∑ d ∈ t, ∑ b ∈ s, f a b c d :=
        sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_comm
    _ = ∑ c ∈ t, ∑ a ∈ s, ∑ d ∈ t, ∑ b ∈ s, f a b c d := sum_comm
    _ = _ := sum_congr rfl fun _ _ ↦ sum_comm

variable [CharP F 2]

/-- **`eq` at cube vertices is the indicator**: `eqW r (bitsOf k) j = [j = k]`. -/
theorem eqW_bitsOf (r : ℕ) {j k : ℕ} (hj : j < 2 ^ r) (hk : k < 2 ^ r) :
    eqW r (bitsOf (F := F) k) j = if j = k then 1 else 0 := by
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

theorem e0_bitsOf (r : ℕ) {k : ℕ} (hk : k < 2 ^ r) : e0 r (bitsOf (F := F) k) = if 0 = k then 1 else 0 := by
  rw [← eqW_bitsOf r (Nat.two_pow_pos r) hk]
  refine prod_congr rfl fun l _ ↦ ?_
  rw [Nat.zero_testBit]
  rfl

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
  have hb : ∀ k2 ∈ range (2 ^ r), ∀ k1 ∈ range (2 ^ r), thetaPoly Φ r y a (bitsOf k1) (bitsOf k2) =
      ∑ c ∈ range (2 ^ r), ∑ d ∈ range (2 ^ r), Φ.M c d * (eqW r (y c) k1 * a k1) * (eqW r (y d) k2 * a k2) +
      (if 0 = k2 then ∑ c ∈ range (2 ^ r), Φ.L c * (eqW r (y c) k1 * a k1) else 0) +
      (if 0 = k1 then ∑ c ∈ range (2 ^ r), Φ.L' c * (eqW r (y c) k2 * a k2) else 0) +
      (if 0 = k2 then (if 0 = k1 then Φ.K0 else 0) else 0) := by
    intro k2 hk2 k1 hk1
    unfold thetaPoly
    rw [mleAt_bitsOf r a (mem_range.mp hk1), mleAt_bitsOf r a (mem_range.mp hk2), e0_bitsOf r (mem_range.mp hk1),
      e0_bitsOf r (mem_range.mp hk2)]
    simp only [eqY_bitsOf]
    congr 1
    congr 1
    congr 1
    · exact sum_congr rfl fun c _ ↦ sum_congr rfl fun d _ ↦ by ring
    · split <;> simp only [mul_one, mul_zero, sum_const_zero]
      exact sum_congr rfl fun c _ ↦ by ring
    · split <;> simp only [mul_one, mul_zero, sum_const_zero]
      exact sum_congr rfl fun c _ ↦ by ring
    · split <;> split <;> simp
  rw [sum_congr rfl fun k2 hk2 ↦ sum_congr rfl fun k1 hk1 ↦ hb k2 hk2 k1 hk1]
  simp only [sum_add_distrib]
  have h0 : 0 ∈ range (2 ^ r) := mem_range.mpr (Nat.two_pow_pos r)
  unfold Biaffine.eval mleAt
  congr 1
  congr 1
  congr 1
  · rw [sum_comm, sum_swap4]
    refine sum_congr rfl fun c _ ↦ sum_congr rfl fun d _ ↦ ?_
    beta_reduce
    rw [mul_assoc, sum_mul_sum, mul_sum]
    exact sum_congr rfl fun k1 _ ↦ by rw [mul_sum]; exact sum_congr rfl fun k2 _ ↦ by ring
  · rw [sum_comm, sum_congr rfl fun k1 _ ↦ (sum_ite_eq (range (2 ^ r)) 0 fun _ ↦ _).trans (ite_eq_left h0),
      sum_comm]
    exact sum_congr rfl fun c _ ↦ by rw [mul_sum]
  · rw [sum_congr rfl fun k2 _ ↦ sum_ite_eq _ _ _]
    simp only [h0, ite_true]
    rw [sum_comm]
    exact sum_congr rfl fun c _ ↦ by rw [mul_sum]
  · simp [sum_ite_eq, h0]

end Generic

/-! ## Degree two in each variable -/

section Degree

variable {F : Type} [Field F]

open Polynomial in
/-- **Degree at most `n` in coordinate `i`**: on every line along it, a polynomial of degree at most `n`. -/
def DegAt (n i : ℕ) (f : (ℕ → F) → F) : Prop :=
  ∀ x : ℕ → F, ∃ P : F[X], P.natDegree ≤ n ∧ ∀ a, f (Function.update x i a) = P.eval a

open Polynomial in
theorem DegAt.mono {n m i : ℕ} {f : (ℕ → F) → F} (h : DegAt n i f) (hnm : n ≤ m) : DegAt m i f :=
  fun x ↦ let ⟨P, hP, he⟩ := h x; ⟨P, hP.trans hnm, he⟩

open Polynomial in
theorem DegAt.add {n i : ℕ} {f g : (ℕ → F) → F} (hf : DegAt n i f) (hg : DegAt n i g) :
    DegAt n i fun z ↦ f z + g z := fun x ↦
  let ⟨P, hP, he⟩ := hf x
  let ⟨Q, hQ, hq⟩ := hg x
  ⟨P + Q, natDegree_add_le_of_degree_le hP hQ, fun a ↦ by beta_reduce; rw [eval_add, he, hq]⟩

open Polynomial in
theorem DegAt.mul {n m i : ℕ} {f g : (ℕ → F) → F} (hf : DegAt n i f) (hg : DegAt m i g) :
    DegAt (n + m) i fun z ↦ f z * g z := fun x ↦
  let ⟨P, hP, he⟩ := hf x
  let ⟨Q, hQ, hq⟩ := hg x
  ⟨P * Q, natDegree_mul_le_of_le hP hQ, fun a ↦ by beta_reduce; rw [eval_mul, he, hq]⟩

open Polynomial in
theorem DegAt.const (i : ℕ) (c : F) : DegAt 0 i fun _ ↦ c := fun _ ↦ ⟨C c, by simp, fun _ ↦ by simp⟩

theorem DegAt.sum {n i : ℕ} (s : Finset ℕ) {f : ℕ → (ℕ → F) → F} (h : ∀ k ∈ s, DegAt n i (f k)) :
    DegAt n i fun z ↦ ∑ k ∈ s, f k z := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact (DegAt.const i 0).mono (Nat.zero_le _)
  | insert k s hk ih =>
    simp only [sum_insert hk]
    exact (h k (mem_insert_self k s)).add (ih fun j hj ↦ h j (mem_insert_of_mem hj))

open Polynomial in
/-- Degree two in each coordinate is `Deg2`. -/
theorem deg2_of_degAt {f : (ℕ → F) → F} (h : ∀ i, DegAt 2 i f) : Deg2 f := by
  intro x i
  obtain ⟨P, hP, he⟩ := h i x
  refine ⟨(P.coeff 0, P.coeff 1, P.coeff 2), fun a ↦ ?_⟩
  rw [he, eval_eq_sum_range' (by omega : P.natDegree < 3)]
  simp only [sum_range_succ, sum_range_zero, qeval]
  ring

/-- **Affine in each of the first `r` coordinates and reading no other**: as `eqY`, `e0`, `mleAt` are. -/
structure MultiAff (r : ℕ) (φ : (ℕ → F) → F) : Prop where
  loc : ∀ x x' : ℕ → F, (∀ l < r, x l = x' l) → φ x = φ x'
  aff : ∀ l < r, DegAt 1 l φ

theorem MultiAff.congr {r : ℕ} {φ ψ : (ℕ → F) → F} (h : MultiAff r φ) (he : ∀ x, φ x = ψ x) : MultiAff r ψ :=
  ⟨fun x x' hx ↦ by rw [← he, ← he, h.loc x x' hx], fun l hl x ↦
    let ⟨P, hP, hq⟩ := h.aff l hl x; ⟨P, hP, fun a ↦ by rw [← he, hq]⟩⟩

open Polynomial in
/-- A product of affine factors, one a coordinate. -/
theorem multiAff_prod (r : ℕ) (α β : ℕ → F) : MultiAff r fun x ↦ ∏ l ∈ range r, (α l + β l * x l) := by
  refine ⟨fun x x' hx ↦ prod_congr rfl fun l hl ↦ by rw [hx l (mem_range.mp hl)], fun l0 hl0 x ↦ ?_⟩
  set K := ∏ l ∈ (range r).erase l0, (α l + β l * x l)
  refine ⟨C (α l0 * K) + C (β l0 * K) * X, ?_, fun a ↦ ?_⟩
  · refine natDegree_add_le_of_degree_le (by rw [natDegree_C]; omega) ((natDegree_C_mul_le _ _).trans ?_)
    rw [natDegree_X]
  · rw [← mul_prod_erase _ _ (mem_range.mpr hl0), Function.update_self]
    have : ∏ l ∈ (range r).erase l0, (α l + β l * Function.update x l0 a l) = K :=
      prod_congr rfl fun l hl ↦ by rw [Function.update_of_ne (mem_erase.mp hl).1]
    rw [this]
    simp only [eval_add, eval_C, eval_mul, eval_X]
    ring

theorem MultiAff.add {r : ℕ} {φ ψ : (ℕ → F) → F} (hφ : MultiAff r φ) (hψ : MultiAff r ψ) :
    MultiAff r fun x ↦ φ x + ψ x :=
  ⟨fun x x' hx ↦ by rw [hφ.loc x x' hx, hψ.loc x x' hx], fun l hl ↦ (hφ.aff l hl).add (hψ.aff l hl)⟩

theorem MultiAff.mul_const {r : ℕ} {φ : (ℕ → F) → F} (hφ : MultiAff r φ) (c : F) :
    MultiAff r fun x ↦ φ x * c :=
  ⟨fun x x' hx ↦ by rw [hφ.loc x x' hx], fun l hl ↦ ((hφ.aff l hl).mul (DegAt.const l c)).mono le_rfl⟩

theorem MultiAff.sum {r : ℕ} (s : Finset ℕ) {φ : ℕ → (ℕ → F) → F} (h : ∀ k ∈ s, MultiAff r (φ k)) :
    MultiAff r fun x ↦ ∑ k ∈ s, φ k x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨fun _ _ _ ↦ rfl, fun l _ ↦ (DegAt.const l 0).mono (Nat.zero_le _)⟩
  | insert k s hk ih =>
    simp only [sum_insert hk]
    exact (h k (mem_insert_self k s)).add (ih fun j hj ↦ h j (mem_insert_of_mem hj))

theorem multiAff_eqY (r : ℕ) (y : ℕ → F) : MultiAff r (eqY r y) :=
  (multiAff_prod r (fun l ↦ 1 + y l) fun _ ↦ 1).congr fun x ↦ prod_congr rfl fun l _ ↦ by ring

theorem multiAff_e0 (r : ℕ) : MultiAff r (e0 (F := F) r) :=
  (multiAff_prod r (fun _ ↦ 1) fun _ ↦ 1).congr fun x ↦ prod_congr rfl fun l _ ↦ by ring

theorem multiAff_mleAt (r : ℕ) (a : ℕ → F) : MultiAff r (mleAt r a) :=
  (MultiAff.sum (range (2 ^ r)) fun k _ ↦
    ((multiAff_prod r (fun l ↦ if k.testBit l then 0 else 1) fun _ ↦ 1).congr fun x ↦
      prod_congr rfl fun l _ ↦ by split <;> ring).mul_const (a k)).congr fun _ ↦ rfl

open Polynomial in
/-- A function of the coordinates `s … s + r − 1`, affine in each: degree one in those, zero in the others. -/
theorem MultiAff.slice {r : ℕ} {φ : (ℕ → F) → F} (h : MultiAff r φ) (s i : ℕ) :
    DegAt (if s ≤ i ∧ i < s + r then 1 else 0) i fun z ↦ φ fun l ↦ z (s + l) := by
  split
  · rename_i hi
    intro x
    obtain ⟨P, hP, he⟩ := h.aff (i - s) (by omega) fun l ↦ x (s + l)
    refine ⟨P, hP, fun a ↦ ?_⟩
    rw [← he]
    show φ _ = φ _
    congr 1
    funext l
    by_cases hl : l = i - s
    · subst hl; rw [Nat.add_sub_cancel' hi.1, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne hl]
  · rename_i hi
    intro x
    refine ⟨C (φ fun l ↦ x (s + l)), by simp, fun a ↦ ?_⟩
    rw [eval_C]
    exact h.loc _ _ fun l hl ↦ Function.update_of_ne (by omega) _ _

/-- **`F̂` has degree at most two in each variable.** -/
theorem thetaZ_deg2 (Φ : Biaffine F) (r : ℕ) (y : ℕ → ℕ → F) (a : ℕ → F) : Deg2 (thetaZ Φ r y a) := by
  refine deg2_of_degAt fun i ↦ ?_
  set d1 := if 0 ≤ i ∧ i < 0 + r then 1 else 0 with hd1
  set d2 := if r ≤ i ∧ i < r + r then 1 else 0 with hd2
  have hd : d1 + d2 ≤ 1 := by rw [hd1, hd2]; split <;> split <;> omega
  have s1 : ∀ {φ : (ℕ → F) → F}, MultiAff r φ → DegAt d1 i φ := fun hφ ↦ by
    have := hφ.slice 0 i
    intro x
    obtain ⟨P, hP, he⟩ := this x
    exact ⟨P, hP, fun a' ↦ by rw [← he]; congr 1; funext l; rw [Nat.zero_add]⟩
  have s2 : ∀ {φ : (ℕ → F) → F}, MultiAff r φ → DegAt d2 i fun z ↦ φ fun l ↦ z (r + l) := fun hφ ↦ hφ.slice r i
  unfold thetaZ thetaPoly
  refine ((DegAt.add (DegAt.add (DegAt.add ?_ ?_) ?_) ?_))
  · refine DegAt.sum _ fun c _ ↦ DegAt.sum _ fun d _ ↦ ?_
    exact ((((DegAt.const i (Φ.M c d)).mul (s1 (multiAff_eqY r (y c)))).mul (s2 (multiAff_eqY r (y d)))).mul
      (s1 (multiAff_mleAt r a))).mul (s2 (multiAff_mleAt r a)) |>.mono (by omega)
  · refine DegAt.sum _ fun c _ ↦ ?_
    exact (((DegAt.const i (Φ.L c)).mul (s1 (multiAff_eqY r (y c)))).mul (s1 (multiAff_mleAt r a))).mul
      (s2 (multiAff_e0 r)) |>.mono (by omega)
  · refine DegAt.sum _ fun c _ ↦ ?_
    exact (((DegAt.const i (Φ.L' c)).mul (s2 (multiAff_eqY r (y c)))).mul (s2 (multiAff_mleAt r a))).mul
      (s1 (multiAff_e0 r)) |>.mono (by omega)
  · exact (((DegAt.const i Φ.K0).mul (s1 (multiAff_e0 r))).mul (s2 (multiAff_e0 r))).mono (by omega)

end Degree

/-- info: 'Pi2.Piop.psum_thetaZ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.psum_thetaZ

/-- info: 'Pi2.Piop.thetaZ_deg2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.thetaZ_deg2

/-- info: 'Pi2.Piop.thetaPoly_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.thetaPoly_last

end Pi2.Piop

end
