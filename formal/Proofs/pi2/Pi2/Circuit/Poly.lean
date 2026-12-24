module

public import Spec.Pi2.Compile.Builder
public import Common.FieldLaws
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-!
# π2's circuit: what a built polynomial evaluates to

`crates/leanvm/rec/src/circuit/layout.rs`'s `PolyBuilder` (`Spec.Pi2.Compile.PolyBuilder`) keeps one coefficient a
key and XORs equal terms together. In characteristic two that is their sum, so a built polynomial evaluates to the sum
of every term ever added (`build_eval`, `sem_linear`, `sem_quadratic`, `sem_add`): the formulas of the compiler's
regions mean what their construction says, whatever cancels.
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM.Parameters Spec.Pi2 Spec.Pi2.Compile

/-- One term's value: a linear term's (its key's second cell `linearKey`) or a quadratic term's. -/
def termValue (cells : Nat → K) (t : (Nat × Nat) × UInt64) : K :=
  K.ofLane t.2 * (if t.1.2 = linearKey then cells t.1.1 else cells t.1.1 * cells t.1.2)

/-- **A builder's value**: the sum of its terms. -/
def _root_.Spec.Pi2.Compile.PolyBuilder.sem (p : PolyBuilder) (cells : Nat → K) : K := (p.terms.map (termValue cells)).sum

/-- The word of lane `1` is `1`. -/
theorem ofLane_one : K.ofLane 1 = 1 := rfl

theorem ofLane_xor (a b : UInt64) : K.ofLane (a ^^^ b) = K.ofLane a + K.ofLane b := rfl

theorem sem_insertTerm (cells : Nat → K) (key : Nat × Nat) (k : UInt64) (l : List ((Nat × Nat) × UInt64)) :
    ((PolyBuilder.insertTerm key k l).map (termValue cells)).sum =
      termValue cells (key, k) + (l.map (termValue cells)).sum := by
  induction l with
  | nil => simp [PolyBuilder.insertTerm]
  | cons t rest ih =>
    obtain ⟨key', v⟩ := t
    unfold PolyBuilder.insertTerm
    by_cases h : (key' == key) = true
    · have h' : key' = key := by simpa using h
      subst h'
      simp only [h, ↓reduceIte]
      simp only [List.map_cons, List.sum_cons, termValue, ofLane_xor, add_mul]
      abel
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      split
      · simp [List.map_cons, List.sum_cons]
      · simp only [List.map_cons, List.sum_cons, ih]
        abel

/-- The empty polynomial means `0`. -/
@[simp] theorem sem_empty (cells : Nat → K) : (PolyBuilder.mk []).sem cells = 0 := rfl

/-- `add_linear`. -/
@[simp] theorem sem_linear (p : PolyBuilder) (cells : Nat → K) (c : Nat) (k : UInt64) :
    (p.linear c k).sem cells = p.sem cells + K.ofLane k * cells c := by
  unfold PolyBuilder.linear PolyBuilder.sem
  rw [sem_insertTerm]
  simp [termValue, add_comm]

/-- `add_quadratic`, its cells not the linear marker. -/
theorem sem_quadratic (p : PolyBuilder) (cells : Nat → K) (a b : Nat) (k : UInt64) (h : max a b ≠ linearKey) :
    (p.quadratic a b k).sem cells = p.sem cells + K.ofLane k * (cells a * cells b) := by
  unfold PolyBuilder.quadratic PolyBuilder.sem
  rw [sem_insertTerm]
  simp only [termValue, h, ↓reduceIte, add_comm]
  congr 2
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, max_eq_right hab]
  · rw [min_eq_right hab, max_eq_left hab, mul_comm]

/-- `add`: another builder's terms. -/
@[simp] theorem sem_add (p q : PolyBuilder) (cells : Nat → K) :
    (p.add q).sem cells = p.sem cells + q.sem cells := by
  unfold PolyBuilder.add PolyBuilder.sem
  obtain ⟨tp⟩ := p
  obtain ⟨tq⟩ := q
  simp only
  induction tq generalizing tp with
  | nil => simp
  | cons t rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, sem_insertTerm]
    abel

/-- A fold adding `f x` is the initial value plus the sum of the `f x`. -/
theorem foldl_add_eq {α : Type} (f : α → K) (l : List α) (init : K) :
    l.foldl (fun acc x ↦ acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x rest ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]

/-- A sum over a `filterMap` is a sum over the list, dropped entries counting `0`. -/
theorem sum_filterMap {α β : Type} (f : α → Option β) (g : β → K) (h : α → K)
    (hf : ∀ x, (f x).elim 0 g = h x) (l : List α) : ((l.filterMap f).map g).sum = (l.map h).sum := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    rw [List.filterMap_cons, List.map_cons, List.sum_cons, ← hf x]
    cases f x with
    | none => rw [ih]; simp
    | some y => rw [List.map_cons, List.sum_cons, ih]; rfl

/-- **A built polynomial evaluates to the builder's value** (`PolyBuilder::build`): the zero terms dropped, the
linear and quadratic terms parted. -/
theorem build_eval (p : PolyBuilder) (cells : Nat → K) : p.build.eval cells = p.sem cells := by
  unfold Spec.Pi2.Layout.Poly.eval PolyBuilder.build PolyBuilder.sem
  simp only
  rw [foldl_add_eq (fun (x : Nat × Nat × K) ↦ x.2.2 * (cells x.1 * cells x.2.1)),
    foldl_add_eq (fun (x : Nat × K) ↦ x.2 * cells x.1)]
  simp only [zero_add]
  -- Both parts as sums over the terms.
  have hlin := sum_filterMap (fun ((a, b), k) ↦ if k == 0 || b != linearKey then none else some (a, K.ofLane k))
    (fun (x : Nat × K) ↦ x.2 * cells x.1) (fun t ↦ if t.1.2 = linearKey then termValue cells t else 0)
    (fun t ↦ by
      obtain ⟨⟨a, b⟩, k⟩ := t
      by_cases hk : k = 0
      · subst hk
        by_cases hb : b = linearKey
        · simp only [BEq.rfl, hb, bne_self_eq_false, Bool.or_false, ↓reduceIte, Option.elim_none, termValue,
              zero_eq_mul]; exact Or.inl rfl
        · simp [hb]
      · by_cases hb : b = linearKey <;> simp [hk, hb, termValue]) p.terms
  have hquad := sum_filterMap
    (fun ((a, b), k) ↦ if k == 0 || b == linearKey then none else some (a, b, K.ofLane k))
    (fun (x : Nat × Nat × K) ↦ x.2.2 * (cells x.1 * cells x.2.1))
    (fun t ↦ if t.1.2 = linearKey then 0 else termValue cells t)
    (fun t ↦ by
      obtain ⟨⟨a, b⟩, k⟩ := t
      by_cases hk : k = 0
      · subst hk
        by_cases hb : b = linearKey
        · simp [hb]
        · simp only [BEq.rfl, Bool.true_or, ↓reduceIte, Option.elim_none, hb, termValue, zero_eq_mul, mul_eq_zero]; exact Or.inl rfl
      · by_cases hb : b = linearKey <;> simp [hk, hb, termValue]) p.terms
  rw [hlin, hquad, ← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro t _
  split <;> simp

end Pi2.Circuit

end
