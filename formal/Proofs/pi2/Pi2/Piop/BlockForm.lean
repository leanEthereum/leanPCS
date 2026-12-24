module

public import Pi2.Piop.Cells
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Base.Facts

/-!
# The block fold: forms whose products lie in one half of the row

`crates/leanvm/rec/src/pi2/verifier.rs`'s `pushes_weighted`, `formula_weighted` and `Spec::block_diagonal` (S32's
block fold, `docs/recursion.md`). A **block form** on arrays of `W` cells is `Σ_(c,d) M_cd p_c q_d + Σ_c L_c p_c +
k K₀` with `M_cd = 0` unless `c, d` lie in one half of the row (`c, d < h` or `c, d ≥ h`, `h = W/2`): its quadratic
part reads `p` and `q` within a half, its linear part `p` alone, its constant is weighed `k`.

* `pushesWeighted_block`: for a block-diagonal view (`VerifierSpec.blockDiagonal`, groups of role `0`), the pushes'
  fraction with the constants weighed `k` has a denominator that reads no cell and a numerator that is a block form;
* `pushesWeighted_diag`: at `p = q = v`, `k = 1` it is the pushes' fraction at the cells `v` (`pushesAtCells`);
* `BlockForm.eval_halves`: **the two points of the line**: with `u₀` the true cells on the first half, `u₁` on the
  second, `p = (1 + μ) u` on the first half and `μ u` on the second, `k = 1 + μ`, the form at `μ = 0` plus the form at
  `μ = 1` is the form at the true cells `v` (characteristic two: `1 + 1 = 0`);
* `BlockForm.eval_line`: along a line of cells `u(μ)` affine in `μ`, the form is a cubic in `μ`;
* `card_eval_eq_le`: two different polynomials of degree at most `3` agree at at most three points.
-/

@[expose] public section

namespace Pi2.Piop

open Finset Polynomial LeanVM.Parameters Spec.Pi2

/-! ## Block forms -/

/-- **A block form** on the cells `c < W`: `Σ_(c,d) M_cd p_c q_d + Σ_c L_c p_c + k K₀`. -/
structure BlockForm where
  M : ℕ → ℕ → E
  L : ℕ → E
  K0 : E

/-- The form's value. -/
def BlockForm.eval (B : BlockForm) (W : ℕ) (p q : ℕ → E) (k : E) : E :=
  ∑ c ∈ range W, ∑ d ∈ range W, B.M c d * p c * q d + ∑ c ∈ range W, B.L c * p c + k * B.K0

/-- Its products lie within a half: `M_cd ≠ 0` only for `c, d` both below `h` or both from `h`. -/
def BlockForm.Diag (B : BlockForm) (W h : ℕ) : Prop := ∀ c < W, ∀ d < W, B.M c d ≠ 0 → (c < h ↔ d < h)

theorem BlockForm.eval_congr (B : BlockForm) (W : ℕ) {p p' q q' : ℕ → E} (hp : ∀ c < W, p c = p' c)
    (hq : ∀ c < W, q c = q' c) (k : E) : B.eval W p q k = B.eval W p' q' k := by
  unfold BlockForm.eval
  have h1 : ∑ c ∈ range W, ∑ d ∈ range W, B.M c d * p c * q d =
      ∑ c ∈ range W, ∑ d ∈ range W, B.M c d * p' c * q' d :=
    sum_congr rfl fun c hc ↦ sum_congr rfl fun d hd ↦ by rw [hp c (mem_range.mp hc), hq d (mem_range.mp hd)]
  have h2 : ∑ c ∈ range W, B.L c * p c = ∑ c ∈ range W, B.L c * p' c :=
    sum_congr rfl fun c hc ↦ by rw [hp c (mem_range.mp hc)]
  rw [h1, h2]

/-- **A block form of arrays** of `W` cells, halves at `h`. -/
def IsBlockOn (W h : ℕ) (Φ : Array E → Array E → E → E) : Prop :=
  ∃ B : BlockForm, B.Diag W h ∧ ∀ p q k, p.size = W → q.size = W → Φ p q k = B.eval W (at! p) (at! q) k

section Closure

variable {W h : ℕ}

theorem IsBlockOn.congr {Φ Ψ : Array E → Array E → E → E} (hΦ : IsBlockOn W h Φ)
    (he : ∀ p q k, p.size = W → q.size = W → Φ p q k = Ψ p q k) : IsBlockOn W h Ψ :=
  let ⟨B, hB, hE⟩ := hΦ; ⟨B, hB, fun p q k hp hq ↦ by rw [← he p q k hp hq, hE p q k hp hq]⟩

/-- `k K₀`: the constant weighed. -/
theorem isBlockOn_weight (K0 : E) : IsBlockOn W h fun _ _ k ↦ k * K0 :=
  ⟨⟨fun _ _ ↦ 0, fun _ ↦ 0, K0⟩, fun _ _ _ _ h0 ↦ absurd rfl h0, fun _ _ _ _ _ ↦ by simp [BlockForm.eval]⟩

theorem isBlockOn_zero : IsBlockOn W h fun _ _ _ ↦ 0 :=
  (isBlockOn_weight 0).congr fun _ _ _ _ _ ↦ mul_zero _

theorem IsBlockOn.add {Φ Ψ : Array E → Array E → E → E} (hΦ : IsBlockOn W h Φ) (hΨ : IsBlockOn W h Ψ) :
    IsBlockOn W h fun p q k ↦ Φ p q k + Ψ p q k :=
  let ⟨B, hB, hBe⟩ := hΦ
  let ⟨C, hC, hCe⟩ := hΨ
  ⟨⟨fun c d ↦ B.M c d + C.M c d, fun c ↦ B.L c + C.L c, B.K0 + C.K0⟩,
    fun c hc d hd hne ↦ by
      by_cases h1 : B.M c d = 0
      · exact hC c hc d hd fun h2 ↦ hne (by simp only [h1, h2, add_zero])
      · exact hB c hc d hd h1,
    fun p q k hp hq ↦ by
      beta_reduce
      rw [hBe p q k hp hq, hCe p q k hp hq]
      simp only [BlockForm.eval, add_mul, sum_add_distrib]
      ring⟩

theorem IsBlockOn.const_mul {Φ : Array E → Array E → E → E} (hΦ : IsBlockOn W h Φ) (a : E) :
    IsBlockOn W h fun p q k ↦ a * Φ p q k :=
  let ⟨B, hB, hBe⟩ := hΦ
  ⟨⟨fun c d ↦ a * B.M c d, fun c ↦ a * B.L c, a * B.K0⟩,
    fun c hc d hd hne ↦ hB c hc d hd fun h0 ↦ hne (by simp only [h0, mul_zero]),
    fun p q k hp hq ↦ by
      beta_reduce
      rw [hBe p q k hp hq]
      simp only [BlockForm.eval, mul_add, mul_sum, mul_assoc]
      ring⟩

theorem IsBlockOn.mul_const {Φ : Array E → Array E → E → E} (hΦ : IsBlockOn W h Φ) (a : E) :
    IsBlockOn W h fun p q k ↦ Φ p q k * a :=
  (hΦ.const_mul a).congr fun _ _ _ _ _ ↦ mul_comm _ _

/-- A sum of block forms over a list. -/
theorem foldl_add_block {α : Type} (g : α → Array E → Array E → E → E) :
    ∀ (l : List α) (init : Array E → Array E → E → E), (∀ a ∈ l, IsBlockOn W h (g a)) → IsBlockOn W h init →
      IsBlockOn W h fun p q k ↦ l.foldl (fun acc a ↦ acc + g a p q k) (init p q k)
  | [], _, _, h0 => h0
  | a :: l, _, hg, h0 => foldl_add_block g l _ (fun b hb ↦ hg b (List.mem_cons_of_mem _ hb))
      (h0.add (hg a (List.mem_cons_self ..)))

/-! ## Linear forms within a set of cells -/

/-- **Linear in the cells**, reading only cells in `S` below `W` (no constant). -/
def IsLinIn (W : ℕ) (S : ℕ → Prop) (φ : Array E → E) : Prop :=
  ∃ α : ℕ → E, (∀ c < W, α c ≠ 0 → S c) ∧ ∀ p : Array E, p.size = W → φ p = ∑ c ∈ range W, α c * at! p c

variable {S : ℕ → Prop}

theorem IsLinIn.congr {φ ψ : Array E → E} (hφ : IsLinIn W S φ) (he : ∀ p, p.size = W → φ p = ψ p) :
    IsLinIn W S ψ :=
  let ⟨α, hα, hE⟩ := hφ; ⟨α, hα, fun p hp ↦ by rw [← he p hp, hE p hp]⟩

theorem isLinIn_zero : IsLinIn W S fun _ ↦ 0 := ⟨fun _ ↦ 0, fun _ _ h0 ↦ absurd rfl h0, fun _ _ ↦ by simp⟩

theorem IsLinIn.add {φ ψ : Array E → E} (hφ : IsLinIn W S φ) (hψ : IsLinIn W S ψ) :
    IsLinIn W S fun p ↦ φ p + ψ p :=
  let ⟨α, hα, hαe⟩ := hφ
  let ⟨β, hβ, hβe⟩ := hψ
  ⟨fun c ↦ α c + β c, fun c hc hne ↦ by
      by_cases h1 : α c = 0
      · exact hβ c hc fun h2 ↦ hne (by simp only [h1, h2, add_zero])
      · exact hα c hc h1,
    fun p hp ↦ by
      beta_reduce
      rw [hαe p hp, hβe p hp, ← sum_add_distrib]
      simp only [add_mul]⟩

theorem IsLinIn.const_mul {φ : Array E → E} (hφ : IsLinIn W S φ) (a : E) : IsLinIn W S fun p ↦ a * φ p :=
  let ⟨α, hα, hαe⟩ := hφ
  ⟨fun c ↦ a * α c, fun c hc hne ↦ hα c hc fun h0 ↦ hne (by simp only [h0, mul_zero]),
    fun p hp ↦ by beta_reduce; rw [hαe p hp, mul_sum]; simp only [mul_assoc]⟩

/-- One cell, in `S` if below `W`. -/
theorem isLinIn_at (j : ℕ) (hj : j < W → S j) : IsLinIn W S fun p ↦ at! p j := by
  by_cases hjW : j < W
  · refine ⟨fun c ↦ if c = j then 1 else 0, fun c _ hne ↦ ?_, fun p _ ↦ ?_⟩
    · by_cases hcj : c = j
      · exact hcj ▸ hj hjW
      · exact absurd (by simp [hcj]) hne
    · rw [sum_eq_single j (fun c _ hc ↦ by simp [hc]) (fun h0 ↦ absurd (mem_range.mpr hjW) h0)]
      simp
  · exact isLinIn_zero.congr fun p hp ↦ (at!_of_size_le (by omega)).symm

/-- **A linear form of `p` alone** is a block form. -/
theorem IsLinIn.left {φ : Array E → E} (hφ : IsLinIn W S φ) : IsBlockOn W h fun p _ _ ↦ φ p :=
  let ⟨α, _, hαe⟩ := hφ
  ⟨⟨fun _ _ ↦ 0, α, 0⟩, fun _ _ _ _ h0 ↦ absurd rfl h0, fun p _ _ hp _ ↦ by simp [BlockForm.eval, hαe p hp]⟩

/-- **A linear form of `p` times one of `q`, both within one half**, is a block form. -/
theorem IsLinIn.mul (hS : ∀ c < W, ∀ d < W, S c → S d → (c < h ↔ d < h)) {φ ψ : Array E → E}
    (hφ : IsLinIn W S φ) (hψ : IsLinIn W S ψ) : IsBlockOn W h fun p q _ ↦ φ p * ψ q :=
  let ⟨α, hα, hαe⟩ := hφ
  let ⟨β, hβ, hβe⟩ := hψ
  ⟨⟨fun c d ↦ α c * β d, fun _ ↦ 0, 0⟩,
    fun c hc d hd hne ↦ hS c hc d hd (hα c hc (left_ne_zero_of_mul hne)) (hβ d hd (right_ne_zero_of_mul hne)),
    fun p q _ hp hq ↦ by
      beta_reduce
      rw [hαe p hp, hβe q hq, sum_mul_sum]
      simp only [BlockForm.eval, zero_mul, sum_const_zero, mul_zero, add_zero]
      exact sum_congr rfl fun c _ ↦ sum_congr rfl fun d _ ↦ by ring⟩

end Closure

/-! ## The halves of a row -/

/-- `c &&& 2^k` below `2^(k+1)`: zero exactly on the first half. -/
theorem and_two_pow_eq_zero_iff {c k : ℕ} (hc : c < 2 ^ (k + 1)) : c &&& 2 ^ k = 0 ↔ c < 2 ^ k := by
  constructor
  · intro h0
    by_contra hge
    push Not at hge
    have hdiv : c / 2 ^ k = 1 := by
      have h1 : 1 ≤ c / 2 ^ k := (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr (by omega)
      have h2 : c / 2 ^ k < 2 := Nat.div_lt_of_lt_mul (by rw [pow_succ] at hc; linarith)
      omega
    have hb : c.testBit k = true := by rw [testBit_iff, hdiv]
    have := congrArg (fun n ↦ n.testBit k) h0
    simp [Nat.testBit_and, hb, Nat.testBit_two_pow_self] at this
  · intro hlt
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hi : k = i
    · subst hi; rw [Nat.testBit_eq_false_of_lt hlt]; rfl
    · simp [hi]

/-- Two cells below `2^(k+1)` of equal `· &&& 2^k` lie in one half. -/
theorem half_iff_of_and_eq {c d k : ℕ} (hc : c < 2 ^ (k + 1)) (hd : d < 2 ^ (k + 1))
    (h : c &&& 2 ^ k = d &&& 2 ^ k) : (c < 2 ^ k ↔ d < 2 ^ k) := by
  rw [← and_two_pow_eq_zero_iff hc, ← and_two_pow_eq_zero_iff hd, h]

/-! ## The pushes' fraction with the constants weighed -/

section Pushes

variable {W h : ℕ}

/-- **A running fraction whose numerator is a block form**: never started, or a block numerator over a denominator
that reads no cell. -/
def BlockAcc (W h : ℕ) (acc : Array E → Array E → E → Option (E × E)) : Prop :=
  (∀ p q k, p.size = W → q.size = W → acc p q k = none) ∨
    ∃ (D : E) (N : Array E → Array E → E → E), IsBlockOn W h N ∧
      ∀ p q k, p.size = W → q.size = W → acc p q k = some (N p q k, D)

theorem BlockAcc.addFraction {acc : Array E → Array E → E → Option (E × E)} (hacc : BlockAcc W h acc)
    {val : Array E → Array E → E → E} (hv : IsBlockOn W h val) (d : E) :
    BlockAcc W h fun p q k ↦ addFraction (acc p q k) (val p q k) d := by
  right
  rcases hacc with h0 | ⟨D, N, hN, hE⟩
  · exact ⟨d, val, hv, fun p q k hp hq ↦ by beta_reduce; rw [h0 p q k hp hq]; rfl⟩
  · exact ⟨D * d, fun p q k ↦ N p q k * d + D * val p q k, (hN.mul_const d).add (hv.const_mul D),
      fun p q k hp hq ↦ by beta_reduce; rw [hE p q k hp hq]; rfl⟩

theorem foldl_blockAcc {α : Type} (step : Array E → Array E → E → Option (E × E) → α → Option (E × E)) :
    ∀ (l : List α), (∀ x ∈ l, ∀ acc : Array E → Array E → E → Option (E × E), BlockAcc W h acc →
      BlockAcc W h fun p q k ↦ step p q k (acc p q k) x) →
    ∀ init : Array E → Array E → E → Option (E × E), BlockAcc W h init →
      BlockAcc W h fun p q k ↦ l.foldl (step p q k) (init p q k)
  | [], _, _, h0 => h0
  | x :: l, hs, init, h0 =>
    foldl_blockAcc step l (fun y hy ↦ hs y (List.mem_cons_of_mem _ hy)) _ (hs x (List.mem_cons_self ..) init h0)

theorem BlockAcc.fraction {acc : Array E → Array E → E → Option (E × E)} (hacc : BlockAcc W h acc) :
    ∃ (D : E) (N : Array E → Array E → E → E), IsBlockOn W h N ∧
      ∀ p q k, p.size = W → q.size = W → fractionOf (acc p q k) = (N p q k, D) := by
  rcases hacc with h0 | ⟨D, N, hN, hE⟩
  · exact ⟨1, fun _ _ _ ↦ 0, isBlockOn_zero, fun p q k hp hq ↦ by rw [h0 p q k hp hq]; rfl⟩
  · exact ⟨D, N, hN, fun p q k hp hq ↦ by rw [hE p q k hp hq]; rfl⟩

/-- **Pushing block values keeps every entry a block form** (the sizes uniform), each pushed value allowed to use
that the list's element is in the list. -/
theorem foldl_push_block {α : Type} (f : Array E → Array E → Array E → α → E) :
    ∀ (l : List α), (∀ A : Array E → Array E → Array E, (∀ j, IsBlockOn W h fun p q _ ↦ at! (A p q) j) →
      ∀ x ∈ l, IsBlockOn W h fun p q _ ↦ f p q (A p q) x) →
    ∀ (n : ℕ) (init : Array E → Array E → Array E),
      (∀ p q, p.size = W → q.size = W → (init p q).size = n) → (∀ j, IsBlockOn W h fun p q _ ↦ at! (init p q) j) →
      (∀ p q, p.size = W → q.size = W →
        (l.foldl (fun A x ↦ A.push (f p q A x)) (init p q)).size = n + l.length) ∧
      ∀ j, IsBlockOn W h fun p q _ ↦ at! (l.foldl (fun A x ↦ A.push (f p q A x)) (init p q)) j
  | [], _, n, init, hs, hj => ⟨fun p q hp hq ↦ by simpa using hs p q hp hq, hj⟩
  | x :: l, hf, n, init, hs, hj => by
    have hs' : ∀ p q, p.size = W → q.size = W → ((init p q).push (f p q (init p q) x)).size = n + 1 :=
      fun p q hp hq ↦ by rw [Array.size_push, hs p q hp hq]
    have hj' : ∀ j, IsBlockOn W h fun p q _ ↦ at! ((init p q).push (f p q (init p q) x)) j := by
      intro j
      by_cases h1 : j < n
      · exact (hj j).congr fun p q _ hp hq ↦ by rw [at!_push, hs p q hp hq, ite_eq_left h1]
      · by_cases h2 : j = n
        · exact (hf init hj x (List.mem_cons_self ..)).congr fun p q _ hp hq ↦ by
            rw [at!_push, hs p q hp hq, ite_eq_right h1, ite_eq_left h2]
        · exact isBlockOn_zero.congr fun p q _ hp hq ↦ by
            rw [at!_push, hs p q hp hq, ite_eq_right h1, ite_eq_right h2]
    obtain ⟨h1, h2⟩ := foldl_push_block f l (fun A hA y hy ↦ hf A hA y (List.mem_cons_of_mem _ hy)) (n + 1) _ hs' hj'
    exact ⟨fun p q hp hq ↦ by rw [List.foldl_cons, h1 p q hp hq, List.length_cons]; ring, h2⟩

/-- A bare linear form (no constant) on the cells is linear, within any `S` holding its cells. -/
theorem isLinIn_lin {S : ℕ → Prop} (l : Lin) (gammas : ℕ → E) (hl : ∀ c ∈ l.cells, S c) :
    IsLinIn W S fun p ↦ (⟨l.terms, none⟩ : Lin).eval (fun c ↦ at! p c) gammas := by
  unfold Lin.eval
  suffices ∀ (ts : List (Coeff × ℕ)) (init : Array E → E), (∀ t ∈ ts, S t.2) → IsLinIn W S init →
      IsLinIn W S fun p ↦ ts.foldl (fun acc (c, i) ↦ acc + c.eval gammas * at! p i) (init p) from
    this _ _ (fun t ht ↦ hl t.2 (List.mem_map_of_mem ht)) isLinIn_zero
  intro ts
  induction ts with
  | nil => intro init _ h0; exact h0
  | cons t ts ih =>
    intro init hts h0
    exact ih _ (fun u hu ↦ hts u (List.mem_cons_of_mem _ hu))
      (h0.add ((isLinIn_at t.2 fun _ ↦ hts t (List.mem_cons_self ..)).const_mul _))

/-- A bare linear form of `p` alone is a block form. -/
theorem isBlockOn_lin (l : Lin) (gammas : ℕ → E) :
    IsBlockOn W h fun p _ _ ↦ (⟨l.terms, none⟩ : Lin).eval (fun c ↦ at! p c) gammas :=
  (isLinIn_lin (S := fun _ ↦ True) l gammas fun _ _ ↦ trivial).left

/-- The cells of a product's two factors lie in one half (`block_diagonal`'s per-product check). -/
def ProductInHalf (top : ℕ) (a b : Lin) : Prop :=
  match a.cells ++ b.cells with
  | [] => True
  | first :: rest => ∀ c ∈ rest, c &&& top = first &&& top

theorem ProductInHalf.all {top : ℕ} {a b : Lin} (hab : ProductInHalf top a b) :
    ∀ d ∈ a.cells ++ b.cells, d &&& top = (a.cells ++ b.cells).headD 0 &&& top := by
  unfold ProductInHalf at hab
  revert hab
  generalize a.cells ++ b.cells = l
  cases l with
  | nil => intro _ d hd; cases hd
  | cons e rest =>
    intro hab d hd
    rcases List.mem_cons.mp hd with rfl | hd'
    · rfl
    · exact hab d hd'

/-- One product of `formula_weighted`, its coefficient included. -/
def productWeighted (x : Coeff × Lin × Lin) (p q : Nat → E) (gammas : Nat → E) (k : E) : E :=
  match x with
  | (c, a, b) =>
    let aP := (⟨a.terms, none⟩ : Lin).eval p gammas
    let y := aP * (⟨b.terms, none⟩ : Lin).eval q gammas
    let y := match b.constant with
      | none => y
      | some bc => y + bc.eval gammas * aP
    let y := match a.constant with
      | none => y
      | some ac =>
        let y := y + ac.eval gammas * (⟨b.terms, none⟩ : Lin).eval p gammas
        match b.constant with
        | none => y
        | some bc => y + k * ac.eval gammas * bc.eval gammas
    c.eval gammas * y

/-- A linear form's constant, `0` if none. -/
def constOf (l : Lin) (gammas : Nat → E) : E :=
  match l.constant with
  | none => 0
  | some c => c.eval gammas

/-- **One product of `formula_weighted`** without its matches: `c (a(p) b(q) + b_c a(p) + a_c b(p) + k a_c b_c)`. -/
theorem productWeighted_eq (c : Coeff) (a b : Lin) (p q : Nat → E) (gammas : Nat → E) (k : E) :
    productWeighted (c, a, b) p q gammas k = c.eval gammas *
      ((⟨a.terms, none⟩ : Lin).eval p gammas * (⟨b.terms, none⟩ : Lin).eval q gammas +
        constOf b gammas * (⟨a.terms, none⟩ : Lin).eval p gammas +
        constOf a gammas * (⟨b.terms, none⟩ : Lin).eval p gammas + k * constOf a gammas * constOf b gammas) := by
  simp only [productWeighted]
  unfold constOf
  cases a.constant <;> cases b.constant <;> dsimp only <;> ring

theorem foldl_add_eq {α : Type} (g : α → E) : ∀ (l : List α) (x : E), l.foldl (fun acc a ↦ acc + g a) x = x + (l.map g).sum
  | [], _ => by simp
  | a :: l, x => by rw [List.foldl_cons, foldl_add_eq g l, List.map_cons, List.sum_cons, add_assoc]

/-- `formula_weighted` as its linear part, its weighed constant and the sum of its products. -/
theorem Formula.weighted_eq (f : Formula) (p q : Nat → E) (gammas : Nat → E) (k : E) :
    f.weighted p q gammas k = (⟨f.lin.terms, none⟩ : Lin).eval p gammas +
      (match f.lin.constant with
        | none => 0
        | some c => k * c.eval gammas) + (f.products.map fun x ↦ productWeighted x p q gammas k).sum := by
  unfold Formula.weighted
  refine (List.foldl_ext _ (fun acc x ↦ acc + productWeighted x p q gammas k) _ fun acc x _ ↦ ?_).trans ?_
  · obtain ⟨c, a, b⟩ := x
    rfl
  · rw [foldl_add_eq]
    rfl

theorem isBlockOn_list_sum {α : Type} (g : α → Array E → Array E → E → E) :
    ∀ (l : List α), (∀ a ∈ l, IsBlockOn W h (g a)) → IsBlockOn W h fun p q k ↦ (l.map fun a ↦ g a p q k).sum
  | [], _ => isBlockOn_zero.congr fun _ _ _ _ _ ↦ by simp
  | a :: l, hg => ((hg a (List.mem_cons_self ..)).add (isBlockOn_list_sum g l fun b hb ↦
      hg b (List.mem_cons_of_mem _ hb))).congr fun _ _ _ _ _ ↦ by simp

/-- **`formula_weighted` is a block form** if each product's cells lie in one half. -/
theorem isBlockOn_weighted {r : ℕ} (f : Formula) (gammas : ℕ → E)
    (hf : ∀ x ∈ f.products, ProductInHalf (2 ^ r) x.2.1 x.2.2) :
    IsBlockOn (2 ^ (r + 1)) (2 ^ r) fun p q k ↦
      f.weighted (fun c ↦ at! p c) (fun c ↦ at! q c) gammas k := by
  set W := 2 ^ (r + 1)
  refine IsBlockOn.congr ?_ fun p q k _ _ ↦ (Formula.weighted_eq f _ _ gammas k).symm
  refine ((isBlockOn_lin f.lin gammas).add ?_).add (isBlockOn_list_sum _ f.products fun x hx ↦ ?_)
  · cases f.lin.constant with
    | none => exact isBlockOn_zero
    | some c => exact (isBlockOn_weight (c.eval gammas)).congr fun _ _ _ _ _ ↦ rfl
  obtain ⟨c, a, b⟩ := x
  set S : ℕ → Prop := fun d ↦ d &&& 2 ^ r = (a.cells ++ b.cells).headD 0 &&& 2 ^ r
  have hall := (hf _ hx).all
  have hS : ∀ c < W, ∀ d < W, S c → S d → (c < 2 ^ r ↔ d < 2 ^ r) := fun c hc d hd hSc hSd ↦
    half_iff_of_and_eq hc hd (hSc.trans hSd.symm)
  have ha : IsLinIn W S fun p ↦ (⟨a.terms, none⟩ : Lin).eval (fun c ↦ at! p c) gammas :=
    isLinIn_lin a gammas fun d hd ↦ hall d (List.mem_append_left _ hd)
  have hb : IsLinIn W S fun p ↦ (⟨b.terms, none⟩ : Lin).eval (fun c ↦ at! p c) gammas :=
    isLinIn_lin b gammas fun d hd ↦ hall d (List.mem_append_right _ hd)
  have hab := IsLinIn.mul hS ha hb
  have hpa : IsBlockOn W (2 ^ r) fun p _ _ ↦ (⟨a.terms, none⟩ : Lin).eval (fun c ↦ at! p c) gammas := ha.left
  have hpb : IsBlockOn W (2 ^ r) fun p _ _ ↦ (⟨b.terms, none⟩ : Lin).eval (fun c ↦ at! p c) gammas := hb.left
  exact ((((hab.add (hpa.const_mul (constOf b gammas))).add (hpb.const_mul (constOf a gammas))).add
    (isBlockOn_weight (constOf a gammas * constOf b gammas))).const_mul (c.eval gammas)).congr
    fun _ _ _ _ _ ↦ by rw [productWeighted_eq]; ring

/-- `block_diagonal`'s conditions, as the proofs read them: the sum plan's products, and each unplanned group's
products, within a half. -/
theorem blockDiagonal_spec (spec : VerifierSpec) (hd : spec.blockDiagonal = true) :
    (∀ plan, spec.sums = some plan → ∀ x ∈ plan.products,
      x.1 &&& 2 ^ (spec.logRow - 1) = x.2 &&& 2 ^ (spec.logRow - 1)) ∧
    ∀ gi (g : Group), spec.groups[gi]? = some g →
      (∃ plan, spec.sums = some plan ∧ (plan.groups.getD gi none).isSome = true) ∨
      ∀ x ∈ g.formula.products, ProductInHalf (2 ^ (spec.logRow - 1)) x.2.1 x.2.2 := by
  unfold VerifierSpec.blockDiagonal at hd
  simp only [Bool.and_eq_true] at hd
  obtain ⟨hp, hg⟩ := hd
  refine ⟨fun plan hs x hx ↦ ?_, fun gi g hgi ↦ ?_⟩
  · rw [hs] at hp
    simp only [List.all_eq_true, beq_iff_eq] at hp
    exact hp x hx
  · rw [List.all_eq_true] at hg
    have hmem : (g, gi) ∈ spec.groups.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simpa using hgi)
    have hx := hg _ hmem
    simp only [Bool.or_eq_true] at hx
    rcases hx with hpl | hprod
    · left
      cases hs : spec.sums with
      | none => rw [hs] at hpl; cases hpl
      | some plan => rw [hs] at hpl; exact ⟨plan, rfl, hpl⟩
    · right
      rw [List.all_eq_true] at hprod
      rintro ⟨c, a, b⟩ hx
      have hx' := hprod _ hx
      unfold ProductInHalf
      revert hx'
      generalize a.cells ++ b.cells = l
      cases l with
      | nil => intro; trivial
      | cons first rest =>
        intro hx'
        simp only [List.all_eq_true, beq_iff_eq] at hx'
        exact hx'

/-- The atoms of the sum plan at `(p, q)`: `planAtoms`. -/
theorem planAtoms_block (plan : SumPlan) {r : ℕ}
    (hprod : ∀ x ∈ plan.products, x.1 &&& 2 ^ r = x.2 &&& 2 ^ r) :
    ∀ j, IsBlockOn (2 ^ (r + 1)) (2 ^ r) fun p q _ ↦ at! (planAtoms plan p q) j := by
  intro j
  obtain ⟨hs1, hj1⟩ := foldl_push_block (W := 2 ^ (r + 1)) (h := 2 ^ r)
    (fun p q (_ : Array E) (x : ℕ × ℕ) ↦ at! p x.1 * at! q x.2) plan.products
    (fun _ _ x hx ↦ IsLinIn.mul (S := fun d ↦ d &&& 2 ^ r = x.1 &&& 2 ^ r)
      (fun c hc d hd hSc hSd ↦ half_iff_of_and_eq hc hd (hSc.trans hSd.symm))
      (isLinIn_at x.1 fun _ ↦ rfl) (isLinIn_at x.2 fun _ ↦ (hprod x hx).symm))
    (2 ^ (r + 1)) (fun p _ ↦ p) (fun _ _ hp _ ↦ hp)
    (fun j ↦ (isLinIn_at (S := fun _ ↦ True) j fun _ ↦ trivial).left)
  obtain ⟨-, hj2⟩ := foldl_push_block (W := 2 ^ (r + 1)) (h := 2 ^ r)
    (fun _ _ (A : Array E) (x : ℕ × ℕ) ↦ at! A x.1 + at! A x.2) plan.pairs
    (fun _ hA x _ ↦ (hA x.1).add (hA x.2)) _ _ hs1 hj1
  exact hj2 j

/-- **The pushes' fraction with the constants weighed is a block form** (`pushes_weighted`): for a block-diagonal view
whose groups have role `0` (rows of 32: formulas relative to their role), on arrays of `2^r` cells its denominator
reads no cell and its numerator is a block form, halves at `2^(r−1)`. -/
theorem pushesWeighted_block (spec : VerifierSpec) (at_ : AtT) (hd : spec.blockDiagonal = true)
    (hrole : ∀ g ∈ spec.groups, g.role = 0) (hr : 1 ≤ spec.logRow) :
    ∃ (D : E) (N : Array E → Array E → E → E), IsBlockOn (2 ^ spec.logRow) (2 ^ (spec.logRow - 1)) N ∧
      ∀ p q k, p.size = 2 ^ spec.logRow → q.size = 2 ^ spec.logRow →
        pushesWeighted spec at_ p q k = (N p q k, D) := by
  obtain ⟨hdp, hdg⟩ := blockDiagonal_spec spec hd
  set r := spec.logRow - 1
  have hW : 2 ^ spec.logRow = 2 ^ (r + 1) := by congr 1; omega
  rw [hW]
  set W := 2 ^ (r + 1)
  have hv0 : IsBlockOn W (2 ^ r) fun p _ _ ↦ at! p 0 := (isLinIn_at (S := fun _ ↦ True) 0 fun _ ↦ trivial).left
  have hgroup : ∀ gi (g : Group), spec.groups[gi]? = some g → spec.sums = none ∨
      (∃ plan, spec.sums = some plan ∧ plan.groups.getD gi none = none) →
      IsBlockOn W (2 ^ r) fun p q k ↦
        g.formula.weighted (fun c ↦ at! p (c ^^^ g.role)) (fun c ↦ at! q (c ^^^ g.role)) at_.gammas k := by
    intro gi g hg hnp
    rcases hdg gi g hg with ⟨plan, hs, hsome⟩ | hprods
    · exfalso
      rcases hnp with h0 | ⟨plan', hs', hpl⟩
      · rw [h0] at hs; cases hs
      · rw [hs'] at hs; cases hs; rw [hpl] at hsome; cases hsome
    · simp only [hrole g (List.mem_of_getElem? hg), Nat.xor_zero]
      exact isBlockOn_weighted g.formula at_.gammas hprods
  unfold pushesWeighted kappaShareWeighted
  cases hs : spec.sums with
  | none =>
    dsimp only
    refine BlockAcc.fraction (foldl_blockAcc _ spec.kappa (fun x _ acc hacc ↦
      hacc.addFraction ((isBlockOn_weight (kE x.2)).congr fun _ _ _ _ _ ↦ rfl) _) _
      (foldl_blockAcc _ _ (fun x hx acc hacc ↦ ?_) _ (Or.inl fun _ _ _ _ _ ↦ rfl)))
    obtain ⟨⟨g, ⟨numerator, denominator⟩⟩, gi⟩ := x
    have hg : spec.groups[gi]? = some g := by
      have h1 := List.mem_zipIdx_iff_getElem?.mp hx
      rw [List.getElem?_zip_eq_some] at h1
      exact h1.1
    refine hacc.addFraction ?_ _
    have he := (hgroup gi g hg (Or.inl hs)).add hv0
    cases numerator with
    | none => exact he
    | some n => exact he.const_mul n
  | some plan =>
    dsimp only
    have hatoms := planAtoms_block plan (hdp plan hs)
    refine BlockAcc.fraction (foldl_blockAcc _ spec.kappa (fun x _ acc hacc ↦
      hacc.addFraction ((isBlockOn_weight (kE x.2)).congr fun _ _ _ _ _ ↦ rfl) _) _
      (foldl_blockAcc _ _ (fun x hx acc hacc ↦ ?_) _ (Or.inl fun _ _ _ _ _ ↦ rfl)))
    obtain ⟨⟨g, ⟨numerator, denominator⟩⟩, gi⟩ := x
    have hg : spec.groups[gi]? = some g := by
      have h1 := List.mem_zipIdx_iff_getElem?.mp hx
      rw [List.getElem?_zip_eq_some] at h1
      exact h1.1
    refine hacc.addFraction ?_ _
    have he : IsBlockOn W (2 ^ r) fun p q k ↦ (match plan.groups.getD gi none with
        | some (constant, set) => set.foldl (fun acc a ↦ acc + at! (planAtoms plan p q) a) 0 + k * kE constant
        | none => g.formula.weighted (fun c ↦ at! p (c ^^^ g.role)) (fun c ↦ at! q (c ^^^ g.role)) at_.gammas k) := by
      cases hpl : plan.groups.getD gi none with
      | some cs =>
        obtain ⟨constant, set⟩ := cs
        exact (foldl_add_block (fun a p q _ ↦ at! (planAtoms plan p q) a) set (fun _ _ _ ↦ 0)
          (fun a _ ↦ hatoms a) isBlockOn_zero).add (isBlockOn_weight _)
      | none => exact hgroup gi g hg (Or.inr ⟨plan, hs, hpl⟩)
    cases numerator with
    | none => exact he.add hv0
    | some n => exact (he.add hv0).const_mul n

/-! ## The two points of the line -/

/-- The block fold's weight of cell `c` at `μ` (`block_atoms`): `1 + μ` on the first half, `μ` on the second. -/
def halfWeight (h c : ℕ) (μ : E) : E := if c < h then 1 + μ else μ

/-- **The two points of the line**: at `μ = 0` the first half's true cells (`u₀`), weight one, the second half's
`p` zero; at `μ = 1` the reverse, the constant's weight zero (characteristic two). Their sum is the form at the true
cells `v`. -/
theorem BlockForm.eval_halves {B : BlockForm} {W h : ℕ} (hB : B.Diag W h) (v u0 u1 : ℕ → E)
    (h0 : ∀ c < h, u0 c = v c) (h1 : ∀ c < W, h ≤ c → u1 c = v c) :
    B.eval W (fun c ↦ halfWeight h c 0 * u0 c) u0 (1 + 0) + B.eval W (fun c ↦ halfWeight h c 1 * u1 c) u1 (1 + 1) =
      B.eval W v v 1 := by
  have h2 : (1 : E) + 1 = 0 := CharTwo.add_self_eq_zero 1
  have hM : ∀ c ∈ range W, ∀ d ∈ range W, B.M c d * (halfWeight h c 0 * u0 c) * u0 d +
      B.M c d * (halfWeight h c 1 * u1 c) * u1 d = B.M c d * v c * v d := by
    intro c hc d hd
    rw [mem_range] at hc hd
    by_cases hm : B.M c d = 0
    · simp [hm]
    have hcd := hB c hc d hd hm
    unfold halfWeight
    by_cases hch : c < h
    · rw [ite_eq_left hch, ite_eq_left hch, h0 c hch, h0 d (hcd.mp hch), h2]; ring
    · have hdh : ¬ d < h := fun x ↦ hch (hcd.mpr x)
      rw [ite_eq_right hch, ite_eq_right hch, h1 c hc (by omega), h1 d hd (by omega)]; ring
  have hL : ∀ c ∈ range W, B.L c * (halfWeight h c 0 * u0 c) + B.L c * (halfWeight h c 1 * u1 c) = B.L c * v c := by
    intro c hc
    rw [mem_range] at hc
    unfold halfWeight
    by_cases hch : c < h
    · rw [ite_eq_left hch, ite_eq_left hch, h0 c hch, h2]; ring
    · rw [ite_eq_right hch, ite_eq_right hch, h1 c hc (by omega)]; ring
  unfold BlockForm.eval
  rw [← sum_congr rfl fun c hc ↦ sum_congr rfl fun d hd ↦ hM c hc d hd, ← sum_congr rfl hL, h2]
  simp only [sum_add_distrib]
  ring

/-- **Along a line, a cubic**: with the cells `u(μ)` affine in `μ` (`U c` of degree at most one), the form at
`p = halfWeight · u`, `q = u`, `k = 1 + μ` is a polynomial of degree at most `3` in `μ`. -/
theorem BlockForm.eval_line (B : BlockForm) (W h : ℕ) (U : ℕ → E[X]) (hU : ∀ c, (U c).natDegree ≤ 1) :
    ∃ P : E[X], P.natDegree ≤ 3 ∧ ∀ μ, P.eval μ =
      B.eval W (fun c ↦ halfWeight h c μ * (U c).eval μ) (fun c ↦ (U c).eval μ) (1 + μ) := by
  set HW : ℕ → E[X] := fun c ↦ if c < h then 1 + X else X
  have hHW : ∀ c, (HW c).natDegree ≤ 1 := by
    intro c
    simp only [HW]
    split
    · exact (natDegree_add_le _ _).trans (by simp)
    · exact natDegree_X_le
  have hHWe : ∀ c μ, (HW c).eval μ = halfWeight h c μ := by
    intro c μ
    simp only [HW, halfWeight]
    split <;> simp
  refine ⟨∑ c ∈ range W, ∑ d ∈ range W, C (B.M c d) * (HW c * U c) * U d +
      ∑ c ∈ range W, C (B.L c) * (HW c * U c) + (1 + X) * C B.K0, ?_, fun μ ↦ ?_⟩
  · refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ?_
    · refine natDegree_sum_le_of_forall_le _ _ fun c _ ↦ natDegree_sum_le_of_forall_le _ _ fun d _ ↦ ?_
      exact natDegree_mul_le_of_le ((natDegree_C_mul_le _ _).trans (natDegree_mul_le_of_le (hHW c) (hU c))) (hU d)
    · refine natDegree_sum_le_of_forall_le _ _ fun c _ ↦ ?_
      exact (natDegree_C_mul_le _ _).trans ((natDegree_mul_le_of_le (hHW c) (hU c)).trans (by norm_num))
    · have h1 : ((1 : E[X]) + X).natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
      have h2 : (C B.K0).natDegree ≤ 0 := by rw [natDegree_C]
      exact (natDegree_mul_le_of_le h1 h2).trans (by norm_num)
  · simp only [BlockForm.eval, eval_add, eval_finsetSum, eval_mul, eval_C, eval_one, eval_X, hHWe]

/-- **Two different polynomials of degree at most `3` agree at at most three points.** -/
theorem card_eval_eq_le {P Q : E[X]} (hP : P.natDegree ≤ 3) (hQ : Q.natDegree ≤ 3) (hne : P ≠ Q) :
    (univ.filter fun x ↦ P.eval x = Q.eval x).card ≤ 3 := by
  have hne0 : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (P - Q).natDegree ≤ 3 := (natDegree_sub_le _ _).trans (max_le hP hQ)
  refine (card_le_card fun x hx ↦ ?_).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans hdeg))
  rw [Multiset.mem_toFinset, mem_roots hne0, IsRoot.def, eval_sub, (mem_filter.mp hx).2, sub_self]

/-- **`P`'s four coefficients** as a polynomial (`reduce_block`'s `c`). -/
noncomputable def cubicOf (c : List E) : E[X] :=
  C (c.getD 0 0) + C (c.getD 1 0) * X + C (c.getD 2 0) * X ^ 2 + C (c.getD 3 0) * X ^ 3

/-- The cubic of a coefficient list has degree at most `3`. -/
theorem cubicOf_natDegree (c : List E) : (cubicOf c).natDegree ≤ 3 := by
  unfold cubicOf
  refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ?_) ?_
  · rw [natDegree_C]; omega
  · exact (natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by omega))
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le 2).trans (by omega))
  · exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le 3)

/-- `P(x)` as the verifier evaluates it. -/
theorem cubicOf_eval (c : List E) (x : E) :
    (cubicOf c).eval x = c.getD 0 0 + x * (c.getD 1 0 + x * (c.getD 2 0 + x * c.getD 3 0)) := by
  simp only [cubicOf, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  ring

/-- **`Θ = P(0) + P(1) = c₁ + c₂ + c₃`** (characteristic two). -/
theorem cubicOf_theta (c : List E) :
    (cubicOf c).eval 0 + (cubicOf c).eval 1 = c.getD 1 0 + c.getD 2 0 + c.getD 3 0 := by
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  rw [cubicOf_eval, cubicOf_eval]
  linear_combination c.getD 0 0 * h2

/-! ## At the true cells -/

theorem foldl_congr_list {α : Type} (f g : E → α → E) :
    ∀ (l : List α) (x : E), (∀ a ∈ l, ∀ acc, f acc a = g acc a) → l.foldl f x = l.foldl g x
  | [], _, _ => rfl
  | a :: l, x, h => by
    rw [List.foldl_cons, List.foldl_cons, h a (List.mem_cons_self ..)]
    exact foldl_congr_list f g l _ fun b hb ↦ h b (List.mem_cons_of_mem _ hb)

/-- A linear form is its bare part plus its constant. -/
theorem Lin.eval_bare (l : Lin) (cell gammas : ℕ → E) :
    l.eval cell gammas = (⟨l.terms, none⟩ : Lin).eval cell gammas +
      (match l.constant with
        | none => 0
        | some c => c.eval gammas) := by
  unfold Lin.eval
  dsimp only
  rw [foldl_congr_list _ (fun acc (t : Coeff × ℕ) ↦ acc + t.1.eval gammas * cell t.2) _ _ fun _ _ _ ↦ rfl,
    foldl_congr_list _ (fun acc (t : Coeff × ℕ) ↦ acc + t.1.eval gammas * cell t.2) _ _ fun _ _ _ ↦ rfl,
    foldl_add_eq, foldl_add_eq]
  cases l.constant <;> simp only [zero_add] <;> ring

/-- **`formula_weighted` on the diagonal with weight one is the formula.** -/
theorem Formula.weighted_diag (f : Formula) (cell gammas : ℕ → E) :
    f.weighted cell cell gammas 1 = f.eval cell gammas := by
  rw [Formula.weighted_eq]
  unfold Formula.eval
  rw [foldl_congr_list _ (fun acc (x : Coeff × Lin × Lin) ↦ acc + x.1.eval gammas * x.2.1.eval cell gammas *
    x.2.2.eval cell gammas) _ _ fun _ _ _ ↦ rfl, foldl_add_eq, Lin.eval_bare f.lin]
  have hp : ∀ x ∈ f.products, productWeighted x cell cell gammas 1 =
      x.1.eval gammas * x.2.1.eval cell gammas * x.2.2.eval cell gammas := by
    rintro ⟨c, a, b⟩ _
    rw [productWeighted_eq, Lin.eval_bare a, Lin.eval_bare b]
    unfold constOf
    cases a.constant <;> cases b.constant <;> dsimp only <;> ring
  rw [List.map_congr_left hp]
  cases f.lin.constant <;> simp only [one_mul]

theorem kappaShareWeighted_one (spec : VerifierSpec) (t : E) (acc : Option (E × E)) :
    kappaShareWeighted spec t 1 acc = kappaShare spec t acc := by
  unfold kappaShareWeighted kappaShare
  exact List.foldl_ext _ _ _ fun acc ⟨pair, kap⟩ _ ↦ by
    show addFraction acc (1 * kE kap) _ = addFraction acc (kE kap) _
    rw [one_mul]

/-- **On the diagonal with weight one, `pushes_weighted` is the pushes' fraction at the cells**: unplanned groups by
`Formula.weighted_diag`, planned ones by the plan's exactness. -/
theorem pushesWeighted_diag (spec : VerifierSpec) (at_ : AtT) (hplan : PlanDiag spec at_.gammas) (v : Array E)
    (hv : v.size = 2 ^ spec.logRow) : pushesWeighted spec at_ v v 1 = pushesAtCells spec at_ v := by
  unfold pushesWeighted pushesAtCells
  dsimp only
  rw [kappaShareWeighted_one]
  cases hs : spec.sums with
  | none =>
    dsimp only
    refine congrArg (fun acc ↦ fractionOf (kappaShare spec (at! at_.zt 0) acc))
      (Base.foldl_congr_mem _ _ _ _ fun x _ acc ↦ ?_)
    obtain ⟨⟨g, ⟨numerator, denominator⟩⟩, gi⟩ := x
    dsimp only
    rw [Formula.weighted_diag]
    cases numerator <;> rfl
  | some plan =>
    dsimp only
    refine congrArg (fun acc ↦ fractionOf (kappaShare spec (at! at_.zt 0) acc))
      (Base.foldl_congr_mem _ _ _ _ fun x hx acc ↦ ?_)
    obtain ⟨⟨g, ⟨numerator, denominator⟩⟩, gi⟩ := x
    have hg : spec.groups[gi]? = some g := by
      have h1 := List.mem_zipIdx_iff_getElem?.mp hx
      rw [List.getElem?_zip_eq_some] at h1
      exact h1.1
    dsimp only
    cases hpg : plan.groups.getD gi none with
    | none => dsimp only; rw [Formula.weighted_diag]; cases numerator <;> rfl
    | some cs =>
      obtain ⟨constant, set⟩ := cs
      dsimp only
      rw [← hplan plan hs v hv gi g constant set hg hpg]
      have hA : ∀ x : E, set.foldl (fun acc a ↦ acc + at! (planAtoms plan v v) a) x =
          x + (set.map (at! (planAtoms plan v v))).sum := foldl_add_eq _ set
      erw [hA, hA]
      rw [one_mul, zero_add, add_comm (kE constant)]
      cases numerator <;> rfl

end Pushes

/-- info: 'Pi2.Piop.pushesWeighted_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.pushesWeighted_block

/-- info: 'Pi2.Piop.pushesWeighted_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.pushesWeighted_diag

/-- info: 'Pi2.Piop.isBlockOn_weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.isBlockOn_weighted

/-- info: 'Pi2.Piop.BlockForm.eval_halves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.BlockForm.eval_halves

/-- info: 'Pi2.Piop.BlockForm.eval_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.BlockForm.eval_line

/-- info: 'Pi2.Piop.card_eval_eq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.card_eval_eq_le

/-- info: 'Pi2.Piop.cubicOf_theta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.cubicOf_theta

end Pi2.Piop

end
