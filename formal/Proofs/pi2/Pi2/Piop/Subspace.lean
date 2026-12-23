module

public import Pi2.Piop.Basic

/-!
# Subspace polynomials and the coset sums

`crates/leanvm/rec/src/pi2/circuit.rs` (`vanishing`, `coset_constants`) and `pi2/verifier.rs` (`at_t`'s runs,
`IndicatorRun`): from vectors `g_0, …, g_(s−1)` of a field of characteristic two, the steps `e_j = Z_j(g_j)` and the
subspace polynomials `Z_0(x) = x`, `Z_(j+1)(x) = Z_j(x) (Z_j(x) + e_j)` (`subZ`, `stepsOf`). With the span listed as
the Rust lists it (`spanList`: each vector doubles the list, `Spec.Pi2.spanPoints`):

* `Z_s` is additive (`subZ_add`) and `Z_s(x) = Π_(u ∈ span) (x + u)` (`subZ_stepsOf`);
* the nonzero points of the span multiply to `Π e_j` (`prod_tail_spanList`);
* **the coset sum** (`sum_inv_spanList`): `Σ_(u ∈ span) 1/(X + u) = (Π e_j) / Z_s(X)` when `Z_s(X) ≠ 0`, what an
  indicator run computes in `dim` products instead of `2^dim` inversions.

The span of a basis of positions under an additive map is the span of the images (`map_spanPoints`), and a ring map
carries the steps and the span (`map_subZ`, `map_stepsOf`, `map_spanList`).
-/

@[expose] public section

namespace Pi2.Piop

section Generic

variable {F : Type} [Field F]

/-- One step of a subspace polynomial: `Z ↦ Z (Z + e)`. -/
def zStep (z e : F) : F := z * (z + e)

/-- **The subspace polynomial** of the steps `e`, at `x`: `Z_0(x) = x`, `Z_(j+1)(x) = Z_j(x) (Z_j(x) + e_j)`. -/
def subZ (e : List F) (x : F) : F := e.foldl zStep x

/-- **The steps of vectors** `g`: `e_j = Z_j(g_j)`, `Z_j` the subspace polynomial of the steps before. -/
def stepsOf (g : List F) : List F := g.foldl (fun steps b ↦ steps ++ [subZ steps b]) []

/-- **The span of `g`**, listed as the Rust lists it: `[0]`, each vector doubling the list. -/
def spanList (g : List F) : List F := g.foldl (fun pts b ↦ pts ++ pts.map (· + b)) [0]

@[simp] theorem subZ_nil (x : F) : subZ [] x = x := rfl

theorem subZ_cons (k : F) (e : List F) (x : F) : subZ (k :: e) x = subZ e (x * (x + k)) := rfl

theorem subZ_append (e : List F) (k x : F) : subZ (e ++ [k]) x = subZ e x * (subZ e x + k) := by
  simp only [subZ, List.foldl_append, List.foldl_cons, List.foldl_nil, zStep]

theorem subZ_zero (e : List F) : subZ e 0 = 0 := by
  induction e with
  | nil => rfl
  | cons k e ih => rw [subZ_cons, zero_mul, ih]

theorem stepsOf_nil : stepsOf ([] : List F) = [] := rfl

theorem stepsOf_append (g : List F) (b : F) : stepsOf (g ++ [b]) = stepsOf g ++ [subZ (stepsOf g) b] := by
  simp only [stepsOf, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem length_stepsOf (g : List F) : (stepsOf g).length = g.length := by
  induction g using List.reverseRecOn with
  | nil => rfl
  | append_singleton g b ih => rw [stepsOf_append, List.length_append, ih, List.length_append]; rfl

theorem spanList_nil : spanList ([] : List F) = [0] := rfl

theorem spanList_append (g : List F) (b : F) : spanList (g ++ [b]) = spanList g ++ (spanList g).map (· + b) := by
  simp only [spanList, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem length_spanList (g : List F) : (spanList g).length = 2 ^ g.length := by
  induction g using List.reverseRecOn with
  | nil => rfl
  | append_singleton g b ih =>
    rw [spanList_append, List.length_append, List.length_map, ih, List.length_append, List.length_singleton,
      pow_succ]
    ring

/-- The span starts at `0`. -/
theorem spanList_eq_cons (g : List F) : spanList g = 0 :: (spanList g).tail := by
  induction g using List.reverseRecOn with
  | nil => rfl
  | append_singleton g b ih => rw [spanList_append, ih]; rfl

/-! ## Ring maps -/

theorem map_subZ {G : Type} [Field G] (f : F →+* G) (e : List F) :
    ∀ x, f (subZ e x) = subZ (e.map f) (f x) := by
  induction e with
  | nil => intro; rfl
  | cons k e ih => intro x; rw [subZ_cons, ih, List.map_cons, subZ_cons, map_mul, map_add]

theorem map_stepsOf {G : Type} [Field G] (f : F →+* G) (g : List F) : (stepsOf g).map f = stepsOf (g.map f) := by
  induction g using List.reverseRecOn with
  | nil => rfl
  | append_singleton g b ih =>
    simp only [stepsOf_append, List.map_append, List.map_singleton]
    rw [ih, map_subZ, ih]

theorem map_spanList {G : Type} [Field G] (f : F →+* G) (g : List F) :
    (spanList g).map f = spanList (g.map f) := by
  induction g using List.reverseRecOn with
  | nil => simp only [List.map_nil, spanList_nil, List.map_cons, map_zero]
  | append_singleton g b ih =>
    simp only [spanList_append, List.map_append, List.map_singleton, List.map_map]
    rw [← ih, List.map_map]
    congr 1
    apply List.map_congr_left
    intro u _
    simp [map_add]

/-! ## The span of positions -/

theorem spanPoints_append (basis : List Nat) (b : Nat) :
    Spec.Pi2.spanPoints (basis ++ [b]) = Spec.Pi2.spanPoints basis ++ (Spec.Pi2.spanPoints basis).map (· ^^^ b) := by
  simp only [Spec.Pi2.spanPoints, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **The span of a basis of positions under an additive map** is the span of the images. -/
theorem map_spanPoints (G : Nat → F) (h0 : G 0 = 0) (hx : ∀ a b, G (a ^^^ b) = G a + G b) (basis : List Nat) :
    (Spec.Pi2.spanPoints basis).map G = spanList (basis.map G) := by
  induction basis using List.reverseRecOn with
  | nil => simp [Spec.Pi2.spanPoints, spanList_nil, h0]
  | append_singleton basis b ih =>
    simp only [spanPoints_append, spanList_append, List.map_append, List.map_singleton, List.map_map]
    rw [← ih, List.map_map]
    congr 1
    apply List.map_congr_left
    intro u _
    simp [hx]

/-- The steps the Rust computes for a basis (`blockRuns`' `steps`) are `stepsOf` of the images. -/
theorem stepsOf_map (γ : Nat → F) (basis : List Nat) :
    basis.foldl (fun steps b ↦ steps ++ [steps.foldl (fun z kap ↦ z * (z + kap)) (γ b)]) [] =
      stepsOf (basis.map γ) := by
  rw [stepsOf, List.foldl_map]
  rfl

/-- The Rust's form of a step, `z² + e z` (`vanishing`). -/
theorem foldl_vanishing (e : List F) (x : F) : e.foldl (fun z ej ↦ z * z + ej * z) x = subZ e x := by
  have : (fun z ej : F ↦ z * z + ej * z) = zStep := by funext z ej; unfold zStep; ring
  rw [this]
  rfl

/-! ## In characteristic two -/

variable [CharP F 2]

/-- **A subspace polynomial is additive.** -/
theorem subZ_add (e : List F) (x y : F) : subZ e (x + y) = subZ e x + subZ e y := by
  induction e generalizing x y with
  | nil => rfl
  | cons k e ih =>
    rw [subZ_cons, subZ_cons, subZ_cons, ← ih]
    congr 1
    have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
    linear_combination (x * y) * h2

/-- **The subspace polynomial is the product over the span**: `Z_s(x) = Π_(u ∈ span) (x + u)`. -/
theorem subZ_stepsOf (g : List F) : ∀ x, subZ (stepsOf g) x = ((spanList g).map (x + ·)).prod := by
  induction g using List.reverseRecOn with
  | nil => intro x; simp [stepsOf_nil, spanList_nil]
  | append_singleton g b ih =>
    intro x
    rw [stepsOf_append, subZ_append, spanList_append, List.map_append, List.prod_append, List.map_map, ← subZ_add,
      ih x, ih (x + b)]
    congr 1
    apply congrArg
    apply List.map_congr_left
    intro u _
    simp only [Function.comp]
    ring

/-- **The nonzero points of the span multiply to the steps' product.** -/
theorem prod_tail_spanList (g : List F) : (spanList g).tail.prod = (stepsOf g).prod := by
  induction g using List.reverseRecOn with
  | nil => rfl
  | append_singleton g b ih =>
    obtain ⟨L, hL⟩ : ∃ L, spanList g = 0 :: L := ⟨_, spanList_eq_cons g⟩
    have hz := subZ_stepsOf g b
    rw [hL] at ih hz
    rw [spanList_append, hL, stepsOf_append, List.prod_append, List.prod_singleton, ← ih, hz]
    simp only [List.cons_append, List.tail_cons, List.prod_append, List.map_cons, List.prod_cons]
    congr 2
    · ring
    · apply congrArg
      apply List.map_congr_left
      intro u _
      ring

/-- **The coset sum** (an indicator run): `Σ_(u ∈ span) 1/(X + u) = (Π e_j) / Z_s(X)` when `Z_s(X) ≠ 0`. -/
theorem sum_inv_spanList (g : List F) :
    ∀ X, subZ (stepsOf g) X ≠ 0 →
      ((spanList g).map fun u ↦ (X + u)⁻¹).sum = (stepsOf g).prod / subZ (stepsOf g) X := by
  induction g using List.reverseRecOn with
  | nil => intro X _; simp [stepsOf_nil, spanList_nil]
  | append_singleton g b ih =>
    intro X h
    rw [stepsOf_append, subZ_append] at h ⊢
    have hZ : subZ (stepsOf g) X ≠ 0 := left_ne_zero_of_mul h
    have hZ2 : subZ (stepsOf g) X + subZ (stepsOf g) b ≠ 0 := right_ne_zero_of_mul h
    have hXb : subZ (stepsOf g) (X + b) ≠ 0 := by rwa [subZ_add]
    rw [spanList_append, List.map_append, List.sum_append, List.map_map, ih X hZ]
    have e2 : ((spanList g).map ((fun u ↦ (X + u)⁻¹) ∘ (· + b))).sum
        = ((spanList g).map fun u ↦ (X + b + u)⁻¹).sum := by
      congr 1
      apply List.map_congr_left
      intro u _
      simp only [Function.comp]
      ring_nf
    rw [e2, ih (X + b) hXb, subZ_add, List.prod_append, List.prod_singleton]
    have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
    field_simp
    linear_combination (stepsOf g).prod * subZ (stepsOf g) X * h2

end Generic

/-- info: 'Pi2.Piop.sum_inv_spanList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.sum_inv_spanList

/-- info: 'Pi2.Piop.subZ_stepsOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.subZ_stepsOf

/-- info: 'Pi2.Piop.prod_tail_spanList' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.prod_tail_spanList

end Pi2.Piop

end
