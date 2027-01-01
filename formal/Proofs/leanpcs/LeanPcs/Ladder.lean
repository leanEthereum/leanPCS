module

public import Spec.LeanPcs.Verifier

/-!
# The levels of a valid shape

Facts about `Spec.LeanPcs.ladder` that the proofs of leanPCS share, checked once for the 68 valid shapes
by the kernel (`ladder_facts`).
-/

@[expose] public section

namespace LeanPcs

open Spec.LeanPcs LeanVM.Parameters

/-- **What the levels of a valid shape satisfy.** -/
structure LadderFacts (shape : Shape) (levels : List Level) : Prop where
  /-- There are two to six levels. -/
  two_le_length : 2 ≤ levels.length
  length_le : levels.length ≤ 6
  /-- The pairs `(ℓ_i, ν_i)` are leanPCS's ladder shape. -/
  shape_eq : levels.map (fun level ↦ (level.whir.fold, level.whir.logInvRate)) =
    Spec.LeanPcs.ladderShape shape.n shape.logInvRate
  /-- Every level folds `5` to `6` variables, queries `1` to `345` positions and grinds at most
  `16` bits before a fold challenge. -/
  level_bounds : ∀ level ∈ levels, 5 ≤ level.whir.fold ∧ level.whir.fold ≤ 6 ∧
    1 ≤ level.whir.queries ∧ level.whir.queries ≤ 345 ∧ level.foldGrindingBits ≤ 16
  /-- The first level has the shape's rate and folds the `2^6` lanes. -/
  first : ∀ level ∈ levels.head?, level.whir.logInvRate = shape.logInvRate ∧
    level.whir.fold = LeanVM.Parameters.Whir.initialFold
  /-- The later levels fold `subsequentFold` (five) variables. -/
  rest : ∀ level ∈ levels.tail, level.whir.fold = subsequentFold
  /-- The folds leave `1` to `5` variables. -/
  sum_fold : (levels.map (·.whir.fold)).sum + 1 ≤ shape.n ∧
    shape.n ≤ (levels.map (·.whir.fold)).sum + 5

instance (shape : Shape) (levels : List Level) : Decidable (LadderFacts shape levels) :=
  decidable_of_iff (2 ≤ levels.length ∧ levels.length ≤ 6 ∧
    levels.map (fun level ↦ (level.whir.fold, level.whir.logInvRate)) =
      Spec.LeanPcs.ladderShape shape.n shape.logInvRate ∧
    (∀ level ∈ levels, 5 ≤ level.whir.fold ∧ level.whir.fold ≤ 6 ∧
      1 ≤ level.whir.queries ∧ level.whir.queries ≤ 345 ∧ level.foldGrindingBits ≤ 16) ∧
    (∀ level ∈ levels.head?, level.whir.logInvRate = shape.logInvRate ∧
      level.whir.fold = LeanVM.Parameters.Whir.initialFold) ∧
    (∀ level ∈ levels.tail, level.whir.fold = subsequentFold) ∧
    ((levels.map (·.whir.fold)).sum + 1 ≤ shape.n ∧
      shape.n ≤ (levels.map (·.whir.fold)).sum + 5))
    ⟨fun ⟨a, b, c, d, e, f, g⟩ ↦ ⟨a, b, c, d, e, f, g⟩,
      fun ⟨a, b, c, d, e, f, g⟩ ↦ ⟨a, b, c, d, e, f, g⟩⟩

/-- Whether the ladder of the shape `(n, logInvRate)` is `some` levels with `LadderFacts`. -/
def checkShape (n logInvRate : Nat) : Bool :=
  match Spec.LeanPcs.ladder n logInvRate with
  | some levels => decide (LadderFacts ⟨n, logInvRate⟩ levels)
  | none => false

theorem checkShape_all :
    (List.range' 16 17).all (fun n ↦ (List.range' 1 4).all (checkShape n)) = true := by
  decide +kernel

/-- **The ladder of a valid shape is `some levels`, and `levels` satisfies `LadderFacts`.** -/
theorem ladder_facts {shape : Shape} (h : shape.Valid) :
    ∃ levels, Spec.LeanPcs.ladder shape.n shape.logInvRate = some levels ∧ LadderFacts shape levels := by
  obtain ⟨n, r⟩ := shape
  obtain ⟨h1, h2, h3, h4⟩ := h
  dsimp only at h1 h2 h3 h4
  unfold minVariables at h1
  unfold maxVariables at h2
  have hc := List.all_eq_true.1 checkShape_all n (List.mem_range'_1.2 (by omega))
  have hc := List.all_eq_true.1 hc r (List.mem_range'_1.2 (by omega))
  unfold checkShape at hc
  split at hc
  next levels hl =>
    exact ⟨levels, hl, of_decide_eq_true hc⟩
  · exact absurd hc (by simp)

/-- A shape with levels is valid. -/
theorem valid_of_ladder {n logInvRate : Nat} {levels : List Level}
    (h : Spec.LeanPcs.ladder n logInvRate = some levels) : Shape.Valid ⟨n, logInvRate⟩ := by
  unfold Spec.LeanPcs.ladder at h
  split at h
  · assumption
  · exact absurd h (by simp)

end LeanPcs
