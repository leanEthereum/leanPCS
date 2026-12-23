module

public import Pi2.Piop.Theta
public import Pi2.Piop.Solve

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

theorem kappaShare_accOK (W : ℕ) (spec : VerifierSpec) (t : E) {acc : Array E → Array E → Option (E × E)}
    (h : AccOK W acc) : AccOK W fun p q ↦ kappaShare spec t (acc p q) := by
  unfold kappaShare
  refine foldl_accOK W (fun _ _ acc x ↦ addFraction acc (kE x.2) (t + kE x.1.z)) ?_ spec.kappa acc h
  intro x acc' h'
  exact h'.addFraction (isBiaffOn_const W _) _

theorem foldl_add_biaff (W : ℕ) (g : ℕ → Array E → Array E → E) (hg : ∀ a, IsBiaffOn W (g a)) :
    ∀ (l : List ℕ) (init : Array E → Array E → E), IsBiaffOn W init →
      IsBiaffOn W fun p q ↦ l.foldl (fun acc a ↦ acc + g a p q) (init p q)
  | [], _, h => h
  | a :: l, _, h => foldl_add_biaff W g hg l _ (h.add (hg a))

/-- **`pushes_bilinear` is biaffine**: on arrays of `2^r` cells, its denominator reads no cell and its numerator is a
biaffine form. -/
theorem pushesBilinear_biaffine (spec : VerifierSpec) (at_ : AtT) :
    ∃ (D : E) (N : Array E → Array E → E), IsBiaffOn (2 ^ spec.logRow) N ∧
      ∀ p q, p.size = 2 ^ spec.logRow → q.size = 2 ^ spec.logRow → pushesBilinear spec at_ p q = (N p q, D) := by
  set W := 2 ^ spec.logRow
  have hv0 : IsBiaffOn W fun p _ ↦ at! p 0 := (isAffOn_at W 0).left
  unfold pushesBilinear
  cases hs : spec.sums with
  | none =>
    dsimp only
    refine AccOK.fraction (kappaShare_accOK W spec _ (foldl_accOK W _ ?_ _ _ (Or.inl fun _ _ _ _ ↦ rfl)))
    intro x acc h
    refine h.addFraction ?_ _
    have hb := (isBiaffOn_bilinear W x.1.1.formula x.1.1.role at_.gammas).add hv0
    cases x.1.2.1 with
    | none => exact hb
    | some n => exact hb.const_mul n
  | some plan =>
    dsimp only
    have hf1 : ∀ (A : Array E → Array E → Array E), (∀ j, IsBiaffOn W fun p q ↦ at! (A p q) j) →
        ∀ x : ℕ × ℕ, IsBiaffOn W fun p q ↦ at! p x.1 * at! q x.2 :=
      fun _ _ x ↦ (isAffOn_at W x.1).mul (isAffOn_at W x.2)
    obtain ⟨hs1, hj1⟩ := foldl_push_biaff W (fun p q (atoms : Array E) (x : ℕ × ℕ) ↦ atoms.push (at! p x.1 * at! q x.2))
      (fun p q _ x ↦ at! p x.1 * at! q x.2) (fun _ _ _ _ ↦ rfl) hf1 plan.products W (fun p _ ↦ p)
      (fun _ _ hp _ ↦ hp) (fun j ↦ (isAffOn_at W j).left)
    have hf2 : ∀ (A : Array E → Array E → Array E), (∀ j, IsBiaffOn W fun p q ↦ at! (A p q) j) →
        ∀ x : ℕ × ℕ, IsBiaffOn W fun p q ↦ at! (A p q) x.1 + at! (A p q) x.2 :=
      fun _ hA x ↦ (hA x.1).add (hA x.2)
    obtain ⟨-, hj2⟩ := foldl_push_biaff W (fun _ _ (atoms : Array E) (x : ℕ × ℕ) ↦
        atoms.push (at! atoms x.1 + at! atoms x.2))
      (fun _ _ A x ↦ at! A x.1 + at! A x.2) (fun _ _ _ _ ↦ rfl) hf2 plan.pairs _ _ hs1 hj1
    refine AccOK.fraction (kappaShare_accOK W spec _ (foldl_accOK W _ ?_ _ _ (Or.inl fun _ _ _ _ ↦ rfl)))
    intro x acc h
    refine h.addFraction ?_ _
    have he : IsBiaffOn W fun p q ↦ (match plan.groups.getD x.2 none with
        | some (constant, set) =>
          List.foldl (fun acc a ↦ acc + at! (List.foldl (fun atoms x ↦ atoms.push (at! atoms x.1 + at! atoms x.2))
            (List.foldl (fun atoms x ↦ atoms.push (at! p x.1 * at! q x.2)) p plan.products) plan.pairs) a)
            (kE constant) set
        | none => x.1.1.formula.bilinear (fun c ↦ at! p (c ^^^ x.1.1.role))
            (fun c ↦ at! q (c ^^^ x.1.1.role)) at_.gammas) := by
      cases plan.groups.getD x.2 none with
      | none => exact isBiaffOn_bilinear W x.1.1.formula x.1.1.role at_.gammas
      | some cs =>
        obtain ⟨constant, set⟩ := cs
        exact foldl_add_biaff W _ hj2 set _ (isBiaffOn_const W _)
    cases x.1.2.1 with
    | none => exact he.add hv0
    | some n => exact (he.add hv0).const_mul n

/-! ## The verifier's cells and the diagonal -/

/-- **`p̂ = eqCells w ρ g`** is `g · E_c(ρ)` (`eqY`), the cell's coordinates `y_l(c) = w_l + ω_(c >> l)`. -/
theorem eqCells_eq_eqY (h : CantorOK) (w : Array E) (rho : List E) (root : E) {c : ℕ} (hc : c < 2 ^ rho.length) :
    at! (eqCells w rho root) c =
      root * eqY rho.length (fun l ↦ at! w l + omega (c >>> l)) (fun l ↦ rho.getD l 0) :=
  eqCells_eq h w rho root hc

/-- **`formula_bilinear` on the diagonal is the formula** (characteristic two: `a_c (b(p) + b(p)) = 0`). -/
theorem Formula.bilinear_diag (f : Formula) (cell : ℕ → E) (gammas : ℕ → E) :
    f.bilinear cell cell gammas = f.eval cell gammas := by
  unfold Formula.bilinear Formula.eval
  generalize f.lin.eval cell gammas = init
  generalize f.products = ps
  induction ps generalizing init with
  | nil => simp only [List.foldl_nil]
  | cons t ps ih =>
    obtain ⟨c, a, b⟩ := t
    rw [List.foldl_cons, List.foldl_cons, ih]
    apply congrArg (fun z ↦ List.foldl _ z ps)
    cases hc : a.constant with
    | none => simp only [hc, mul_assoc]
    | some ac => simp only [hc, CharTwo.add_self_eq_zero, mul_zero, add_zero, mul_assoc]

/-- **The pushes' fraction at the cells `v`**, D8t-style (`reduce`'s accumulation over the groups, with `at_t`'s group
fractions): every group's formula on the cells relative to its role, plus `v_0`. -/
def pushesAtCells (spec : VerifierSpec) (at_ : AtT) (v : Array E) : E × E :=
  let acc := (spec.groups.zip at_.groups).zipIdx.foldl (fun acc ((g, (numerator, denominator)), _) ↦
    let value := g.formula.eval (fun c ↦ at! v (c ^^^ g.role)) at_.gammas + at! v 0
    addFraction acc (match numerator with | none => value | some n => n * value) denominator) none
  fractionOf (kappaShare spec (at! at_.zt 0) acc)

/-- The sum plan's atoms at `(p, q)` (`pushes_bilinear`'s `atoms`). -/
def planAtoms (plan : SumPlan) (p q : Array E) : Array E :=
  plan.pairs.foldl (fun (atoms : Array E) (a, b) ↦ atoms.push (at! atoms a + at! atoms b))
    (plan.products.foldl (fun (atoms : Array E) (a, b) ↦ atoms.push (at! p a * at! q b)) p)

/-- **The sum plan is exact on the diagonal** (`SumPlan::new`'s contract; not proved here): every planned group's
atoms, at `p = q = v`, sum to its formula. -/
def PlanDiag (spec : VerifierSpec) (gammas : ℕ → E) : Prop :=
  ∀ plan, spec.sums = some plan → ∀ v : Array E, v.size = 2 ^ spec.logRow →
    ∀ gi (g : Group) constant set, spec.groups[gi]? = some g → plan.groups.getD gi none = some (constant, set) →
      set.foldl (fun acc a ↦ acc + at! (planAtoms plan v v) a) (kE constant) =
        g.formula.eval (fun c ↦ at! v (c ^^^ g.role)) gammas

theorem foldl_congr_mem {α β : Type} (f g : β → α → β) :
    ∀ (l : List α) (init : β), (∀ x ∈ l, ∀ acc, f acc x = g acc x) → l.foldl f init = l.foldl g init
  | [], _, _ => rfl
  | x :: l, init, h => by
    rw [List.foldl_cons, List.foldl_cons, h x (List.mem_cons_self ..) init]
    exact foldl_congr_mem f g l _ fun y hy ↦ h y (List.mem_cons_of_mem _ hy)

/-- **On the diagonal, `pushes_bilinear` is the pushes' fraction at the cells**: unplanned groups by
`Formula.bilinear_diag`, planned ones by the plan's exactness. -/
theorem pushesBilinear_diag (spec : VerifierSpec) (at_ : AtT) (hplan : PlanDiag spec at_.gammas) (v : Array E)
    (hv : v.size = 2 ^ spec.logRow) : pushesBilinear spec at_ v v = pushesAtCells spec at_ v := by
  unfold pushesBilinear pushesAtCells
  cases hs : spec.sums with
  | none =>
    dsimp only
    refine congrArg (fun acc ↦ fractionOf (kappaShare spec (at! at_.zt 0) acc))
      (foldl_congr_mem _ _ _ _ fun x _ acc ↦ ?_)
    obtain ⟨⟨g, ⟨numerator, denominator⟩⟩, gi⟩ := x
    dsimp only
    rw [Formula.bilinear_diag]
    rfl
  | some plan =>
    dsimp only
    refine congrArg (fun acc ↦ fractionOf (kappaShare spec (at! at_.zt 0) acc))
      (foldl_congr_mem _ _ _ _ fun x hx acc ↦ ?_)
    obtain ⟨⟨g, ⟨numerator, denominator⟩⟩, gi⟩ := x
    have hg : spec.groups[gi]? = some g := by
      have h1 := List.mem_zipIdx_iff_getElem?.mp hx
      rw [List.getElem?_zip_eq_some] at h1
      exact h1.1
    dsimp only
    cases hpg : plan.groups.getD gi none with
    | none => simp only [Formula.bilinear_diag]; rfl
    | some cs =>
      obtain ⟨constant, set⟩ := cs
      dsimp only
      rw [← hplan plan hs v hv gi g constant set hg hpg]
      rfl

/-! ## The last round's check is `F̂` at the point -/

theorem Biaffine.eval_congr (B : Biaffine E) (W : ℕ) {p p' q q' : ℕ → E} (hp : ∀ c < W, p c = p' c)
    (hq : ∀ c < W, q c = q' c) : B.eval W p q = B.eval W p' q' := by
  unfold Biaffine.eval
  have h1 : ∑ c ∈ range W, ∑ d ∈ range W, B.M c d * p c * q d = ∑ c ∈ range W, ∑ d ∈ range W, B.M c d * p' c * q' d :=
    sum_congr rfl fun c hc ↦ sum_congr rfl fun d hd ↦ by rw [hp c (mem_range.mp hc), hq d (mem_range.mp hd)]
  have h2 : ∑ c ∈ range W, B.L c * p c = ∑ c ∈ range W, B.L c * p' c :=
    sum_congr rfl fun c hc ↦ by rw [hp c (mem_range.mp hc)]
  have h3 : ∑ c ∈ range W, B.L' c * q c = ∑ c ∈ range W, B.L' c * q' c :=
    sum_congr rfl fun c hc ↦ by rw [hq c (mem_range.mp hc)]
  rw [h1, h2, h3]

theorem eqCells_size (h : CantorOK) (w : Array E) (rho : List E) (root : E) :
    (eqCells w rho root).size = 2 ^ rho.length := by
  have := (eqCells_layers h w rho rho.length [root]).1
  simp only [List.length_singleton, one_mul] at this
  unfold eqCells
  rw [List.size_toArray, this]

/-- `Π (1 + x)` over a list, as the verifier's `e_i` folds it. -/
theorem foldl_mul_one_add (l : List E) (init : E) :
    l.foldl (fun acc x ↦ acc * (1 + x)) init = init * ∏ i ∈ range l.length, (1 + l.getD i 0) := by
  induction l generalizing init with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, ih, List.length_cons, prod_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

/-- **The last round's check is `F̂` at the point** (`reduce_sumcheck`): given the biaffine form `B` of
`X p_0 + Y A(p, q)` at `σ(t) = σ` (`pushesBilinear_biaffine`) and `W`'s two claims as the multilinear extension `ĝ`
of the fold values, `ĝ(r_i) = g_i e(r_i)`, the check `last = e_1 e_2 (X p̂_0 + Y A)` is `last = F̂(r)`. -/
theorem tail_check_iff (h : CantorOK) (spec : VerifierSpec) (head : Head) (pointX : Array E)
    (g1 g2 last sigma : E) (hsize : pointX.size = 2 * spec.logRow) (B : Biaffine E)
    (hB : ∀ p q : Array E, p.size = 2 ^ spec.logRow → q.size = 2 ^ spec.logRow →
      (Tail.of spec head pointX g1 g2).xCoefficient head.t sigma * at! p 0 +
        (Tail.of spec head pointX g1 g2).yCoefficient *
          (pushesBilinear spec (Tail.of spec head pointX g1 g2).at_ p q).1 =
        B.eval (2 ^ spec.logRow) (at! p) (at! q))
    (a : ℕ → E) (hg1 : mleAt spec.logRow a (pointOf pointX) = g1 * e0 spec.logRow (pointOf pointX))
    (hg2 : mleAt spec.logRow a (fun l ↦ pointOf pointX (spec.logRow + l)) =
      g2 * e0 spec.logRow (fun l ↦ pointOf pointX (spec.logRow + l))) :
    (Tail.of spec head pointX g1 g2).check head.t last sigma ↔
      last = thetaZ B spec.logRow (fun c l ↦ at! (digits head.t spec.logN) l + omega (c >>> l)) a (pointOf pointX) := by
  set tl := Tail.of spec head pointX g1 g2 with htl
  have hl1 : tl.r1.length = spec.logRow := by simp [htl, Tail.of, hsize]; omega
  have hl2 : tl.r2.length = spec.logRow := by simp [htl, Tail.of, hsize]; omega
  have hr1 : ∀ l < spec.logRow, tl.r1.getD l 0 = pointOf pointX l := fun l hl ↦ by
    simp [htl, Tail.of, pointOf, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, hl]
  have hr2 : ∀ l < spec.logRow, tl.r2.getD l 0 = pointOf pointX (spec.logRow + l) := fun l hl ↦ by
    simp [htl, Tail.of, pointOf, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  have hw : tl.at_.w = digits head.t spec.logN := rfl
  have hp : tl.p = eqCells tl.at_.w tl.r1 g1 := rfl
  have hq : tl.q = eqCells tl.at_.w tl.r2 g2 := rfl
  have hps : tl.p.size = 2 ^ spec.logRow := by rw [hp, eqCells_size h, hl1]
  have hqs : tl.q.size = 2 ^ spec.logRow := by rw [hq, eqCells_size h, hl2]
  have he12 : tl.e12 = e0 spec.logRow (pointOf pointX) * e0 spec.logRow (fun l ↦ pointOf pointX (spec.logRow + l)) := by
    show tl.e1 * tl.e2 = _
    have h1 : tl.e1 = tl.r1.foldl (fun acc x ↦ acc * (1 + x)) 1 := rfl
    have h2 : tl.e2 = tl.r2.foldl (fun acc x ↦ acc * (1 + x)) 1 := rfl
    rw [h1, h2, foldl_mul_one_add, foldl_mul_one_add, hl1, hl2, one_mul, one_mul]
    unfold e0
    exact congrArg₂ (· * ·) (prod_congr rfl fun l hl ↦ by rw [hr1 l (mem_range.mp hl)])
      (prod_congr rfl fun l hl ↦ by rw [hr2 l (mem_range.mp hl)])
  have hnum : tl.num = (pushesBilinear spec tl.at_ tl.p tl.q).1 := rfl
  have key : thetaZ B spec.logRow (fun c l ↦ at! (digits head.t spec.logN) l + omega (c >>> l)) a (pointOf pointX) =
      tl.e12 * (tl.xCoefficient head.t sigma * tl.p0 + tl.yCoefficient * tl.num) := by
    unfold thetaZ
    rw [thetaPoly_last B spec.logRow _ a _ _ g1 g2 hg1 hg2, he12, hnum, Tail.p0, hB tl.p tl.q hps hqs]
    refine congrArg (fun z ↦ e0 spec.logRow (pointOf pointX) *
      e0 spec.logRow (fun l ↦ pointOf pointX (spec.logRow + l)) * z) ?_
    refine Biaffine.eval_congr B _ (fun c hc ↦ ?_) (fun c hc ↦ ?_)
    · rw [hp, eqCells_eq_eqY h _ _ _ (by rw [hl1]; exact hc), hl1, hw]
      exact congrArg _ (eqY_congr spec.logRow _ fun l hl ↦ (hr1 l hl).symm)
    · rw [hq, eqCells_eq_eqY h _ _ _ (by rw [hl2]; exact hc), hl2, hw]
      exact congrArg _ (eqY_congr spec.logRow _ fun l hl ↦ (hr2 l hl).symm)
  rw [Tail.check, key]

/-- info: 'Pi2.Piop.pushesBilinear_biaffine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.pushesBilinear_biaffine

/-- info: 'Pi2.Piop.pushesBilinear_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.pushesBilinear_diag

/-- info: 'Pi2.Piop.tail_check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.tail_check_iff

/-- info: 'Pi2.Piop.Formula.bilinear_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.Formula.bilinear_diag

end Pi2.Piop

end