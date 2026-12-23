module

public import Pi2.Piop.Theta

/-!
# π2's sumcheck fold: the verifier's last round is a biaffine form

`crates/leanvm/rec/src/pi2/verifier.rs`'s `pushes_bilinear` and `eq_cells` (S32, `docs/night/s32diet.md` §2): the
pushes' fraction `A / B` at `(p̂, q̂)` has a denominator `B` that reads no cell and a numerator `A` that is a
**biaffine form** in `(p̂, q̂)` on arrays of `W = 2^r` cells (`pushesBilinear_biaffine`), whether a group is evaluated
by `formula_bilinear` or by the sum plan's atoms (cells, products `p_a q_b`, sums of two atoms). With `eqCells`'s
cells `g · eq(y(c), ρ)` (`eqCells_eq_eqY`), the verifier's last-round value is the form `Pi2.Piop.thetaPoly` reads.
-/

@[expose] public section

namespace Pi2.Piop

open Finset LeanVM.Parameters Spec.Pi2

/-! ## Affine and biaffine functions of arrays of `W` cells -/

/-- **Affine in the cells** of arrays of size `W`. -/
def IsAffOn (W : ℕ) (φ : Array E → E) : Prop :=
  ∃ (α : ℕ → E) (α0 : E), ∀ p : Array E, p.size = W → φ p = ∑ c ∈ range W, α c * at! p c + α0

/-- **Biaffine in the cells** of pairs of arrays of size `W`. -/
def IsBiaffOn (W : ℕ) (Φ : Array E → Array E → E) : Prop :=
  ∃ B : Biaffine E, ∀ p q : Array E, p.size = W → q.size = W → Φ p q = B.eval W (at! p) (at! q)

theorem at!_of_size_le {p : Array E} {j : ℕ} (h : p.size ≤ j) : at! p j = 0 := by
  simp [at!, Array.getD_eq_getD_getElem?, h]

theorem IsAffOn.congr {W : ℕ} {φ ψ : Array E → E} (h : IsAffOn W φ) (he : ∀ p, p.size = W → φ p = ψ p) :
    IsAffOn W ψ :=
  let ⟨α, α0, hα⟩ := h; ⟨α, α0, fun p hp ↦ by rw [← he p hp, hα p hp]⟩

theorem isAffOn_const (W : ℕ) (c : E) : IsAffOn W fun _ ↦ c := ⟨fun _ ↦ 0, c, fun _ _ ↦ by simp⟩

theorem isAffOn_at (W j : ℕ) : IsAffOn W fun p ↦ at! p j := by
  by_cases hj : j < W
  · refine ⟨fun c ↦ if c = j then 1 else 0, 0, fun p _ ↦ ?_⟩
    beta_reduce
    rw [add_zero, sum_eq_single j (fun c _ hc ↦ by rw [ite_eq_right hc, zero_mul])
      (fun h ↦ absurd (mem_range.mpr hj) h), ite_eq_left rfl, one_mul]
  · exact (isAffOn_const W 0).congr fun p hp ↦ (at!_of_size_le (by omega)).symm

theorem IsAffOn.add {W : ℕ} {φ ψ : Array E → E} (hφ : IsAffOn W φ) (hψ : IsAffOn W ψ) :
    IsAffOn W fun p ↦ φ p + ψ p :=
  let ⟨α, α0, hα⟩ := hφ
  let ⟨β, β0, hβ⟩ := hψ
  ⟨fun c ↦ α c + β c, α0 + β0, fun p hp ↦ by
    beta_reduce
    rw [hα p hp, hβ p hp, show ∑ c ∈ range W, (α c + β c) * at! p c =
      ∑ c ∈ range W, α c * at! p c + ∑ c ∈ range W, β c * at! p c by rw [← sum_add_distrib]; simp only [add_mul]]
    ring⟩

theorem IsAffOn.const_mul {W : ℕ} {φ : Array E → E} (hφ : IsAffOn W φ) (k : E) : IsAffOn W fun p ↦ k * φ p :=
  let ⟨α, α0, hα⟩ := hφ
  ⟨fun c ↦ k * α c, k * α0, fun p hp ↦ by beta_reduce; rw [hα p hp, mul_add, mul_sum]; simp only [mul_assoc]⟩

theorem IsBiaffOn.congr {W : ℕ} {Φ Ψ : Array E → Array E → E} (h : IsBiaffOn W Φ)
    (he : ∀ p q, p.size = W → q.size = W → Φ p q = Ψ p q) : IsBiaffOn W Ψ :=
  let ⟨B, hB⟩ := h; ⟨B, fun p q hp hq ↦ by rw [← he p q hp hq, hB p q hp hq]⟩

theorem isBiaffOn_const (W : ℕ) (k : E) : IsBiaffOn W fun _ _ ↦ k :=
  ⟨⟨fun _ _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, k⟩, fun _ _ _ _ ↦ by simp [Biaffine.eval]⟩

theorem IsBiaffOn.add {W : ℕ} {Φ Ψ : Array E → Array E → E} (hΦ : IsBiaffOn W Φ) (hΨ : IsBiaffOn W Ψ) :
    IsBiaffOn W fun p q ↦ Φ p q + Ψ p q :=
  let ⟨B, hB⟩ := hΦ
  let ⟨C, hC⟩ := hΨ
  ⟨⟨fun c d ↦ B.M c d + C.M c d, fun c ↦ B.L c + C.L c, fun c ↦ B.L' c + C.L' c, B.K0 + C.K0⟩,
    fun p q hp hq ↦ by
      beta_reduce
      rw [hB p q hp hq, hC p q hp hq]
      simp only [Biaffine.eval, add_mul, sum_add_distrib]
      ring⟩

theorem IsBiaffOn.const_mul {W : ℕ} {Φ : Array E → Array E → E} (hΦ : IsBiaffOn W Φ) (k : E) :
    IsBiaffOn W fun p q ↦ k * Φ p q :=
  let ⟨B, hB⟩ := hΦ
  ⟨⟨fun c d ↦ k * B.M c d, fun c ↦ k * B.L c, fun c ↦ k * B.L' c, k * B.K0⟩, fun p q hp hq ↦ by
    beta_reduce
    rw [hB p q hp hq]
    simp only [Biaffine.eval, mul_add, mul_sum, mul_assoc]⟩

theorem IsBiaffOn.mul_const {W : ℕ} {Φ : Array E → Array E → E} (hΦ : IsBiaffOn W Φ) (k : E) :
    IsBiaffOn W fun p q ↦ Φ p q * k :=
  (hΦ.const_mul k).congr fun _ _ _ _ ↦ mul_comm _ _

/-- An affine function of `p` alone. -/
theorem IsAffOn.left {W : ℕ} {φ : Array E → E} (hφ : IsAffOn W φ) : IsBiaffOn W fun p _ ↦ φ p :=
  let ⟨α, α0, hα⟩ := hφ
  ⟨⟨fun _ _ ↦ 0, α, fun _ ↦ 0, α0⟩, fun p _ hp _ ↦ by simp [Biaffine.eval, hα p hp]⟩

/-- An affine function of `q` alone. -/
theorem IsAffOn.right {W : ℕ} {φ : Array E → E} (hφ : IsAffOn W φ) : IsBiaffOn W fun _ q ↦ φ q :=
  let ⟨α, α0, hα⟩ := hφ
  ⟨⟨fun _ _ ↦ 0, fun _ ↦ 0, α, α0⟩, fun _ q _ hq ↦ by simp [Biaffine.eval, hα q hq]⟩

/-- **An affine function of `p` times one of `q`** is biaffine. -/
theorem IsAffOn.mul {W : ℕ} {φ ψ : Array E → E} (hφ : IsAffOn W φ) (hψ : IsAffOn W ψ) :
    IsBiaffOn W fun p q ↦ φ p * ψ q :=
  let ⟨α, α0, hα⟩ := hφ
  let ⟨β, β0, hβ⟩ := hψ
  ⟨⟨fun c d ↦ α c * β d, fun c ↦ α c * β0, fun d ↦ α0 * β d, α0 * β0⟩, fun p q hp hq ↦ by
    beta_reduce
    rw [hα p hp, hβ q hq]
    have h1 : (∑ c ∈ range W, α c * at! p c) * (∑ d ∈ range W, β d * at! q d) =
        ∑ c ∈ range W, ∑ d ∈ range W, α c * β d * at! p c * at! q d := by
      rw [sum_mul_sum]; exact sum_congr rfl fun c _ ↦ sum_congr rfl fun d _ ↦ by ring
    have h2 : (∑ c ∈ range W, α c * at! p c) * β0 = ∑ c ∈ range W, α c * β0 * at! p c := by
      rw [sum_mul]; exact sum_congr rfl fun c _ ↦ by ring
    have h3 : α0 * (∑ d ∈ range W, β d * at! q d) = ∑ d ∈ range W, α0 * β d * at! q d := by
      rw [mul_sum]; exact sum_congr rfl fun c _ ↦ by ring
    simp only [Biaffine.eval]
    rw [← h1, ← h2, ← h3]
    ring⟩

/-! ## The formulas -/

/-- A linear form on the cells (relative to a role) is affine. -/
theorem isAffOn_lin (W : ℕ) (l : Lin) (role : ℕ) (gammas : ℕ → E) :
    IsAffOn W fun p ↦ l.eval (fun c ↦ at! p (c ^^^ role)) gammas := by
  unfold Lin.eval
  suffices ∀ (ts : List (Coeff × ℕ)) (init : Array E → E), IsAffOn W init →
      IsAffOn W fun p ↦ ts.foldl (fun acc (c, i) ↦ acc + c.eval gammas * at! p (i ^^^ role)) (init p) from
    this _ _ (isAffOn_const W _)
  intro ts
  induction ts with
  | nil => intro init h; exact h
  | cons t ts ih =>
    intro init h
    exact ih _ (h.add ((isAffOn_at W _).const_mul _))

/-- **`formula_bilinear` is biaffine.** -/
theorem isBiaffOn_bilinear (W : ℕ) (f : Formula) (role : ℕ) (gammas : ℕ → E) :
    IsBiaffOn W fun p q ↦ f.bilinear (fun c ↦ at! p (c ^^^ role)) (fun c ↦ at! q (c ^^^ role)) gammas := by
  unfold Formula.bilinear
  suffices ∀ (ps : List (Coeff × Lin × Lin)) (init : Array E → Array E → E), IsBiaffOn W init →
      IsBiaffOn W fun p q ↦ ps.foldl (fun acc (c, a, b) ↦
        let x := a.eval (fun c ↦ at! p (c ^^^ role)) gammas * b.eval (fun c ↦ at! q (c ^^^ role)) gammas
        let x := match a.constant with
          | none => x
          | some ac =>
            let bare : Lin := ⟨b.terms, none⟩
            x + ac.eval gammas * (bare.eval (fun c ↦ at! p (c ^^^ role)) gammas +
              bare.eval (fun c ↦ at! q (c ^^^ role)) gammas)
        acc + c.eval gammas * x) (init p q) from
    this _ _ (isAffOn_lin W f.lin role gammas).left
  intro ps
  induction ps with
  | nil => intro init h; exact h
  | cons t ps ih =>
    intro init h
    obtain ⟨c, a, b⟩ := t
    refine ih _ (h.add (IsBiaffOn.const_mul ?_ _))
    cases a.constant with
    | none => exact (isAffOn_lin W a role gammas).mul (isAffOn_lin W b role gammas)
    | some ac =>
      exact ((isAffOn_lin W a role gammas).mul (isAffOn_lin W b role gammas)).add
        (IsBiaffOn.const_mul ((isAffOn_lin W ⟨b.terms, none⟩ role gammas).left.add
          (isAffOn_lin W ⟨b.terms, none⟩ role gammas).right) _)

/-! ## The atoms of the sum plan -/

theorem at!_push (arr : Array E) (x : E) (j : ℕ) :
    at! (arr.push x) j = if j < arr.size then at! arr j else if j = arr.size then x else 0 := by
  simp only [at!, Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split
  · rename_i h; simp [h]
  · rename_i h
    split
    · rename_i h'; simp [h']
    · rename_i h'; simp [h']

/-- **Pushing biaffine values keeps every entry biaffine** (the sizes uniform). -/
theorem foldl_push_biaff' {α : Type} (W : ℕ) (f : Array E → Array E → Array E → α → E)
    (hf : ∀ A : Array E → Array E → Array E, (∀ j, IsBiaffOn W fun p q ↦ at! (A p q) j) →
      ∀ x, IsBiaffOn W fun p q ↦ f p q (A p q) x) :
    ∀ (l : List α) (n : ℕ) (init : Array E → Array E → Array E),
      (∀ p q, p.size = W → q.size = W → (init p q).size = n) → (∀ j, IsBiaffOn W fun p q ↦ at! (init p q) j) →
      (∀ p q, p.size = W → q.size = W →
        (l.foldl (fun A x ↦ A.push (f p q A x)) (init p q)).size = n + l.length) ∧
      ∀ j, IsBiaffOn W fun p q ↦ at! (l.foldl (fun A x ↦ A.push (f p q A x)) (init p q)) j
  | [], n, init, hs, hj => ⟨fun p q hp hq ↦ by simpa using hs p q hp hq, hj⟩
  | x :: l, n, init, hs, hj => by
    have hs' : ∀ p q, p.size = W → q.size = W → ((init p q).push (f p q (init p q) x)).size = n + 1 :=
      fun p q hp hq ↦ by rw [Array.size_push, hs p q hp hq]
    have hj' : ∀ j, IsBiaffOn W fun p q ↦ at! ((init p q).push (f p q (init p q) x)) j := by
      intro j
      by_cases h1 : j < n
      · exact (hj j).congr fun p q hp hq ↦ by rw [at!_push, hs p q hp hq, ite_eq_left h1]
      · by_cases h2 : j = n
        · exact (hf init hj x).congr fun p q hp hq ↦ by
            rw [at!_push, hs p q hp hq, ite_eq_right h1, ite_eq_left h2]
        · exact (isBiaffOn_const W 0).congr fun p q hp hq ↦ by
            rw [at!_push, hs p q hp hq, ite_eq_right h1, ite_eq_right h2]
    obtain ⟨h1, h2⟩ := foldl_push_biaff' W f hf l (n + 1) _ hs' hj'
    exact ⟨fun p q hp hq ↦ by rw [List.foldl_cons, h1 p q hp hq, List.length_cons]; ring, h2⟩

/-- `foldl_push_biaff'` for any fold whose step pushes `f`. -/
theorem foldl_push_biaff {α : Type} (W : ℕ) (step : Array E → Array E → Array E → α → Array E)
    (f : Array E → Array E → Array E → α → E) (hstep : ∀ p q A x, step p q A x = A.push (f p q A x))
    (hf : ∀ A : Array E → Array E → Array E, (∀ j, IsBiaffOn W fun p q ↦ at! (A p q) j) →
      ∀ x, IsBiaffOn W fun p q ↦ f p q (A p q) x)
    (l : List α) (n : ℕ) (init : Array E → Array E → Array E)
    (hs : ∀ p q, p.size = W → q.size = W → (init p q).size = n) (hj : ∀ j, IsBiaffOn W fun p q ↦ at! (init p q) j) :
    (∀ p q, p.size = W → q.size = W → (l.foldl (step p q) (init p q)).size = n + l.length) ∧
      ∀ j, IsBiaffOn W fun p q ↦ at! (l.foldl (step p q) (init p q)) j := by
  have he : ∀ p q, step p q = fun A x ↦ A.push (f p q A x) := fun p q ↦ funext fun A ↦ funext fun x ↦ hstep p q A x
  simp only [he]
  exact foldl_push_biaff' W f hf l n init hs hj

/-! ## The pushes' fraction -/

/-- **A running fraction biaffine in the cells**: never started, or with a numerator biaffine and a denominator
that reads no cell. -/
def AccOK (W : ℕ) (acc : Array E → Array E → Option (E × E)) : Prop :=
  (∀ p q, p.size = W → q.size = W → acc p q = none) ∨
    ∃ (D : E) (N : Array E → Array E → E), IsBiaffOn W N ∧ ∀ p q, p.size = W → q.size = W → acc p q = some (N p q, D)

theorem AccOK.addFraction {W : ℕ} {acc : Array E → Array E → Option (E × E)} (h : AccOK W acc)
    {val : Array E → Array E → E} (hv : IsBiaffOn W val) (d : E) :
    AccOK W fun p q ↦ addFraction (acc p q) (val p q) d := by
  right
  rcases h with h | ⟨D, N, hN, h⟩
  · exact ⟨d, val, hv, fun p q hp hq ↦ by beta_reduce; rw [h p q hp hq]; rfl⟩
  · exact ⟨D * d, fun p q ↦ N p q * d + D * val p q, (hN.mul_const d).add (hv.const_mul D),
      fun p q hp hq ↦ by beta_reduce; rw [h p q hp hq]; rfl⟩

theorem foldl_accOK {α : Type} (W : ℕ) (step : Array E → Array E → Option (E × E) → α → Option (E × E))
    (hstep : ∀ x (acc : Array E → Array E → Option (E × E)), AccOK W acc → AccOK W fun p q ↦ step p q (acc p q) x) :
    ∀ (l : List α) (init : Array E → Array E → Option (E × E)), AccOK W init →
      AccOK W fun p q ↦ l.foldl (step p q) (init p q)
  | [], _, h => h
  | x :: l, init, h => foldl_accOK W step hstep l _ (hstep x init h)

theorem AccOK.fraction {W : ℕ} {acc : Array E → Array E → Option (E × E)} (h : AccOK W acc) :
    ∃ (D : E) (N : Array E → Array E → E), IsBiaffOn W N ∧
      ∀ p q, p.size = W → q.size = W → fractionOf (acc p q) = (N p q, D) := by
  rcases h with h | ⟨D, N, hN, h⟩
  · exact ⟨1, fun _ _ ↦ 0, isBiaffOn_const W 0, fun p q hp hq ↦ by rw [h p q hp hq]; rfl⟩
  · exact ⟨D, N, hN, fun p q hp hq ↦ by rw [h p q hp hq]; rfl⟩

/-- **`pushes_bilinear` is biaffine**: on arrays of `2^r` cells, its denominator reads no cell and its numerator is a
biaffine form. -/
theorem pushesBilinear_biaffine (spec : VerifierSpec) (at_ : AtT) :
    ∃ (D : E) (N : Array E → Array E → E), IsBiaffOn (2 ^ spec.logRow) N ∧
      ∀ p q, p.size = 2 ^ spec.logRow → q.size = 2 ^ spec.logRow → pushesBilinear spec at_ p q = (N p q, D) := by
  unfold pushesBilinear
  cases hs : spec.sums with
  | none =>
    dsimp only
    done
  | some plan =>
    dsimp only
    done

end Pi2.Piop

end