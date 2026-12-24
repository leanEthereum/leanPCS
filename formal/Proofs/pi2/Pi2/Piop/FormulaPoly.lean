module

public import Spec.Pi2.Verifier
public import Common.FieldLaws
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# The circuit's formulas as polynomials

`crates/leanvm/rec/src/pi2/circuit.rs`'s `Lin::eval`, `Formula::eval`: a formula of degree at most two in a row's cells,
its coefficients `E` constants times powers of `γ`. Two readings as polynomials:

* **in `x`**, the cells polynomials and `γ` fixed (`linX`, `formulaX`): what the push polynomial `P_v` is made
  of, of degree at most twice the cells' (`natDegree_formulaX_le`);
* **in `γ`**, the cells fixed (`linG`, `formulaG`): the copy argument's residues as polynomials in `γ`, of
  degree at most the formula's highest power of `γ` (`natDegree_formulaG_le`), for `Pi2.Piop.natDegree_pushG_le`.

The verifier's powers of `γ`, `at! (powers γ (M + 1))`, are `γ^k` up to `M` (`at_powers`).
-/

@[expose] public section

namespace Pi2.Piop

open LeanVM.Parameters Spec.Pi2 Polynomial

/-- `powers x n` holds `x^k` at `k < n`. -/
theorem at_powers (x : E) {n k : Nat} (hk : k < n) : at! (powers x n) k = x ^ k := by
  unfold at! powers
  suffices ∀ (l : List Nat) (out : Array E) (p : E), p = x ^ out.size →
      (∀ j < out.size, out.getD j 0 = x ^ j) →
      ∀ j < out.size + l.length, (l.foldl (fun (acc : Array E × E) _ ↦ (acc.1.push acc.2, acc.2 * x)) (out, p)).1.getD j 0
        = x ^ j by
    exact this (List.range n) #[] 1 (by simp) (by simp) k (by simpa using hk)
  intro l
  induction l with
  | nil => intro out p _ h j hj; exact h j (by simpa using hj)
  | cons _ l ih =>
    intro out p hp h j hj
    rw [List.foldl_cons]
    refine ih (out.push p) (p * x) (by rw [hp, Array.size_push, pow_succ]) (fun j' hj' ↦ ?_) j
      (by rw [Array.size_push]; simp at hj; omega)
    rw [Array.getD_eq_getD_getElem?]
    by_cases hlt : j' < out.size
    · rw [Array.getElem?_push_lt hlt]
      have := h j' hlt
      rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt] at this
    · have : j' = out.size := by rw [Array.size_push] at hj'; omega
      subst this
      rw [Array.getElem?_push_size, Option.getD_some, hp]

/-- A map through a fold, step by step. -/
theorem foldl_map_hom {α β γ : Type} (φ : α → β) (f : α → γ → α) (g : β → γ → β)
    (h : ∀ a x, φ (f a x) = g (φ a) x) : ∀ (l : List γ) (a : α), φ (l.foldl f a) = l.foldl g (φ a)
  | [], _ => rfl
  | x :: l, a => by rw [List.foldl_cons, List.foldl_cons, foldl_map_hom φ f g h l, h]

/-- A linear form reads only its cells. -/
theorem Lin_eval_congr (l : Lin) {g₁ g₂ : Nat → E} (h : ∀ x ∈ l.cells, g₁ x = g₂ x) (gammas : Nat → E) :
    l.eval g₁ gammas = l.eval g₂ gammas := by
  unfold Lin.eval
  apply List.foldl_ext
  rintro acc ⟨c, i⟩ hp
  show acc + c.eval gammas * g₁ i = acc + c.eval gammas * g₂ i
  rw [h i (List.mem_map_of_mem (f := fun x : Coeff × Nat ↦ x.2) hp)]

/-- **A formula reads only its cells** (`Formula::cells`). -/
theorem Formula_eval_congr (f : Formula) {g₁ g₂ : Nat → E} (h : ∀ x ∈ f.cells, g₁ x = g₂ x) (gammas : Nat → E) :
    f.eval g₁ gammas = f.eval g₂ gammas := by
  have hmem : ∀ x, x ∈ f.lin.cells ++ f.products.flatMap (fun (_, a, b) ↦ a.cells ++ b.cells) → g₁ x = g₂ x := by
    intro x hx
    exact h x (by unfold Formula.cells; rw [List.mem_mergeSort, List.mem_eraseDups]; exact hx)
  unfold Formula.eval
  rw [Lin_eval_congr f.lin (fun x hx ↦ hmem x (List.mem_append_left _ hx))]
  apply List.foldl_ext
  rintro acc ⟨c, a, b⟩ hp
  show acc + c.eval gammas * a.eval g₁ gammas * b.eval g₁ gammas = acc + c.eval gammas * a.eval g₂ gammas * b.eval g₂ gammas
  rw [Lin_eval_congr a (fun x hx ↦ hmem x (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨_, hp, List.mem_append_left _ hx⟩))),
    Lin_eval_congr b (fun x hx ↦ hmem x (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨_, hp, List.mem_append_right _ hx⟩)))]

/-! ## In `x` -/

/-- A coefficient's value at `γ`'s powers, the constant of a linear form. -/
def linConst (l : Lin) (gammas : Nat → E) : E := match l.constant with | none => 0 | some c => c.eval gammas

/-- **A linear form on polynomial cells.** -/
noncomputable def linX (l : Lin) (cell : Nat → E[X]) (gammas : Nat → E) : E[X] :=
  l.terms.foldl (fun acc (c, i) ↦ acc + C (c.eval gammas) * cell i) (C (linConst l gammas))

theorem eval_linX (l : Lin) (cell : Nat → E[X]) (gammas : Nat → E) (t : E) :
    (linX l cell gammas).eval t = l.eval (fun i ↦ (cell i).eval t) gammas := by
  unfold linX Lin.eval
  rw [foldl_map_hom (eval t) _ (fun acc (p : Coeff × Nat) ↦ acc + p.1.eval gammas * (cell p.2).eval t)
    (fun acc p ↦ by obtain ⟨c, i⟩ := p; simp only [eval_add, eval_mul, eval_C]), eval_C]
  rfl

theorem natDegree_linX_le (l : Lin) {cell : Nat → E[X]} {d : Nat} (h : ∀ i, (cell i).natDegree ≤ d)
    (gammas : Nat → E) : (linX l cell gammas).natDegree ≤ d := by
  unfold linX
  suffices ∀ (ts : List (Coeff × Nat)) (acc : E[X]), acc.natDegree ≤ d →
      (ts.foldl (fun acc (c, i) ↦ acc + C (c.eval gammas) * cell i) acc).natDegree ≤ d by
    exact this _ _ (by rw [natDegree_C]; exact Nat.zero_le _)
  intro ts
  induction ts with
  | nil => intro _ h; exact h
  | cons p ts ih =>
    intro acc hacc
    rw [List.foldl_cons]
    exact ih _ (natDegree_add_le_of_degree_le hacc ((natDegree_C_mul_le _ _).trans (h _)))

/-- **A formula on polynomial cells.** -/
noncomputable def formulaX (f : Formula) (cell : Nat → E[X]) (gammas : Nat → E) : E[X] :=
  f.products.foldl (fun acc (c, a, b) ↦ acc + C (c.eval gammas) * linX a cell gammas * linX b cell gammas)
    (linX f.lin cell gammas)

/-- `formulaX` evaluates to the formula on the cells' values. -/
theorem eval_formulaX (f : Formula) (cell : Nat → E[X]) (gammas : Nat → E) (t : E) :
    (formulaX f cell gammas).eval t = f.eval (fun i ↦ (cell i).eval t) gammas := by
  unfold formulaX Formula.eval
  rw [foldl_map_hom (eval t) _ (fun acc (p : Coeff × Lin × Lin) ↦ acc + p.1.eval gammas *
      p.2.1.eval (fun i ↦ (cell i).eval t) gammas * p.2.2.eval (fun i ↦ (cell i).eval t) gammas)
    (fun acc p ↦ by obtain ⟨c, a, b⟩ := p; simp only [eval_add, eval_mul, eval_C, eval_linX]), eval_linX]

/-- A formula of cells of degree `≤ d` has degree at most `2d`. -/
theorem natDegree_formulaX_le (f : Formula) {cell : Nat → E[X]} {d : Nat} (h : ∀ i, (cell i).natDegree ≤ d)
    (gammas : Nat → E) : (formulaX f cell gammas).natDegree ≤ 2 * d := by
  unfold formulaX
  suffices ∀ (ps : List (Coeff × Lin × Lin)) (acc : E[X]), acc.natDegree ≤ 2 * d →
      (ps.foldl (fun acc (c, a, b) ↦ acc + C (c.eval gammas) * linX a cell gammas * linX b cell gammas)
        acc).natDegree ≤ 2 * d by
    exact this _ _ ((natDegree_linX_le f.lin h gammas).trans (by omega))
  intro ps
  induction ps with
  | nil => intro _ h; exact h
  | cons p ps ih =>
    intro acc hacc
    rw [List.foldl_cons]
    refine ih _ (natDegree_add_le_of_degree_le hacc ?_)
    refine (natDegree_mul_le_of_le ((natDegree_C_mul_le _ _).trans (natDegree_linX_le p.2.1 h gammas))
      (natDegree_linX_le p.2.2 h gammas)).trans (by omega)

/-! ## In `γ` -/

/-- **A coefficient as a polynomial in `γ`**: `value · γ^gamma`. -/
noncomputable def coeffG (c : Coeff) : E[X] := C c.value * X ^ c.gamma

theorem eval_coeffG (c : Coeff) (γ : E) : (coeffG c).eval γ = c.eval (fun k ↦ γ ^ k) := by
  simp [coeffG, Coeff.eval]

theorem natDegree_coeffG_le (c : Coeff) : (coeffG c).natDegree ≤ c.gamma :=
  (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)

/-- **A linear form as a polynomial in `γ`**, the cells fixed. -/
noncomputable def linG (l : Lin) (cell : Nat → E) : E[X] :=
  l.terms.foldl (fun acc (c, i) ↦ acc + coeffG c * C (cell i))
    (match l.constant with | none => 0 | some c => coeffG c)

/-- `linG` at `γ` is the linear form at `γ`'s powers. -/
theorem eval_linG (l : Lin) (cell : Nat → E) (γ : E) :
    (linG l cell).eval γ = l.eval cell (fun k ↦ γ ^ k) := by
  unfold linG Lin.eval
  rw [foldl_map_hom (eval γ) _ (fun acc (p : Coeff × Nat) ↦ acc + p.1.eval (fun k ↦ γ ^ k) * cell p.2)
    (fun acc p ↦ by obtain ⟨c, i⟩ := p; simp only [eval_add, eval_mul, eval_C, eval_coeffG])]
  congr 1
  cases l.constant <;> simp [eval_coeffG]

/-- `linG` has degree at most the form's highest power of `γ`. -/
theorem natDegree_linG_le (l : Lin) (cell : Nat → E) : (linG l cell).natDegree ≤ l.maxGamma := by
  unfold linG Lin.maxGamma
  have hmax : ∀ (xs : List Nat) (b : Nat), b ≤ xs.foldl max b := by
    intro xs; induction xs with
    | nil => intro; exact le_refl _
    | cons y ys ih => intro b; exact (le_max_left b y).trans (ih _)
  have hmem : ∀ (xs : List Nat) (b : Nat), ∀ y ∈ xs, y ≤ xs.foldl max b := by
    intro xs; induction xs with
    | nil => intro _ y hy; simp at hy
    | cons z zs ih =>
      intro b y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact (le_max_right b y).trans (hmax zs _)
      · exact ih _ y hy
  set M := ((l.terms.map (·.1.gamma)) ++ (l.constant.map (·.gamma)).toList).foldl max 0
  have hterm : ∀ p ∈ l.terms, p.1.gamma ≤ M := fun p hp ↦
    hmem _ 0 _ (List.mem_append_left _ (List.mem_map_of_mem hp))
  have hconst : (match l.constant with | none => (0 : E[X]) | some c => coeffG c).natDegree ≤ M := by
    cases hc : l.constant with
    | none => simp
    | some c =>
      refine (natDegree_coeffG_le c).trans (hmem _ 0 _ (List.mem_append_right _ ?_))
      simp [hc]
  suffices ∀ (ts : List (Coeff × Nat)) (k : E[X]), k.natDegree ≤ M → (∀ p ∈ ts, p.1.gamma ≤ M) →
      (ts.foldl (fun acc (c, i) ↦ acc + coeffG c * C (cell i)) k).natDegree ≤ M from this _ _ hconst hterm
  intro ts
  induction ts with
  | nil => intro k hk _; exact hk
  | cons p ts ih =>
    intro k hk hts
    rw [List.foldl_cons]
    refine ih _ (natDegree_add_le_of_degree_le hk ?_) (fun q hq ↦ hts q (List.mem_cons_of_mem _ hq))
    exact (natDegree_mul_le_of_le (natDegree_coeffG_le _) (natDegree_C _).le).trans
      (by rw [add_zero]; exact hts p (List.mem_cons_self ..))

/-- The highest power of `γ` a formula takes (`max_gamma`'s per-formula term). -/
def formulaMaxGamma (f : Formula) : Nat :=
  ((f.products.map fun (p : Coeff × Lin × Lin) ↦ p.1.gamma + p.2.1.maxGamma + p.2.2.maxGamma) ++
    [f.lin.maxGamma]).foldl max 0

/-- **A formula as a polynomial in `γ`**, the cells fixed. -/
noncomputable def formulaG (f : Formula) (cell : Nat → E) : E[X] :=
  f.products.foldl (fun acc (c, a, b) ↦ acc + coeffG c * linG a cell * linG b cell) (linG f.lin cell)

/-- `formulaG` at `γ` is the formula at `γ`'s powers. -/
theorem eval_formulaG (f : Formula) (cell : Nat → E) (γ : E) :
    (formulaG f cell).eval γ = f.eval cell (fun k ↦ γ ^ k) := by
  unfold formulaG Formula.eval
  rw [foldl_map_hom (eval γ) _ (fun acc (p : Coeff × Lin × Lin) ↦ acc + p.1.eval (fun k ↦ γ ^ k) *
      p.2.1.eval cell (fun k ↦ γ ^ k) * p.2.2.eval cell (fun k ↦ γ ^ k))
    (fun acc p ↦ by obtain ⟨c, a, b⟩ := p; simp only [eval_add, eval_mul, eval_coeffG, eval_linG]), eval_linG]

theorem le_foldl_max (xs : List Nat) (b : Nat) : b ≤ xs.foldl max b := by
  induction xs generalizing b with
  | nil => exact le_refl _
  | cons y ys ih => exact (le_max_left b y).trans (ih _)

/-- Every member of a list is at most its `max` fold. -/
theorem mem_le_foldl_max (xs : List Nat) (b : Nat) : ∀ y ∈ xs, y ≤ xs.foldl max b := by
  induction xs generalizing b with
  | nil => intro y hy; simp at hy
  | cons z zs ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact (le_max_right b y).trans (le_foldl_max zs _)
    · exact ih _ y hy

/-- `formulaG` has degree at most the formula's highest power of `γ`. -/
theorem natDegree_formulaG_le (f : Formula) (cell : Nat → E) :
    (formulaG f cell).natDegree ≤ formulaMaxGamma f := by
  unfold formulaG
  set M := formulaMaxGamma f
  have hlin : (linG f.lin cell).natDegree ≤ M :=
    (natDegree_linG_le f.lin cell).trans (mem_le_foldl_max _ 0 _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have hprod : ∀ p ∈ f.products, p.1.gamma + p.2.1.maxGamma + p.2.2.maxGamma ≤ M := fun p hp ↦
    mem_le_foldl_max _ 0 _ (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
  suffices ∀ (ps : List (Coeff × Lin × Lin)) (k : E[X]), k.natDegree ≤ M →
      (∀ p ∈ ps, p.1.gamma + p.2.1.maxGamma + p.2.2.maxGamma ≤ M) →
      (ps.foldl (fun acc (c, a, b) ↦ acc + coeffG c * linG a cell * linG b cell) k).natDegree ≤ M from
    this _ _ hlin hprod
  intro ps
  induction ps with
  | nil => intro k hk _; exact hk
  | cons p ps ih =>
    intro k hk hps
    rw [List.foldl_cons]
    refine ih _ (natDegree_add_le_of_degree_le hk ?_) (fun q hq ↦ hps q (List.mem_cons_of_mem _ hq))
    exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_coeffG_le _) (natDegree_linG_le _ cell))
      (natDegree_linG_le _ cell)).trans (hps p (List.mem_cons_self ..))

end Pi2.Piop

end
