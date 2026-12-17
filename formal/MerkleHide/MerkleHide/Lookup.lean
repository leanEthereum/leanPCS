-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-H). The lazily sampled permutation's lookups and fresh draws are leanerVM's
-- (`mumbai`, 6175f1a0, MIT OR Apache-2.0: `Statement/RandomPermutation.lean`).
import MerkleHide.Defs

/-!
# Lookups through the chains, and fresh draws avoiding fewer states

* `forwardLookup`, `inverseLookup` through `E ++ chains R ++ E₀` agree with those through `E ++ chains univ ++ E₀`
  at a state no chain of a leaf outside `R` has as input (resp. output): `forwardLookup_chains`,
  `inverseLookup_chains`.
* `uniformAvoiding l` is at most `uniformAvoiding l'` at a state outside `l'` when `l ⊆ l'`
  (`prEvent_uniformAvoiding_le`): a draw avoiding fewer states is less likely at each one it may give.
-/

open OracleComp OracleSpec Common
open scoped ENNReal

namespace MerkleHide

variable {S : Type} [DecidableEq S]

theorem forwardLookup_append (l₁ l₂ : PermutationEdges S) (x : S) :
    forwardLookup (l₁ ++ l₂) x = (forwardLookup l₁ x).or (forwardLookup l₂ x) := by
  induction l₁ with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨a, b⟩ := a
    simp only [List.cons_append, forwardLookup]
    split_ifs
    · rfl
    · exact ih

theorem inverseLookup_append (l₁ l₂ : PermutationEdges S) (y : S) :
    inverseLookup (l₁ ++ l₂) y = (inverseLookup l₁ y).or (inverseLookup l₂ y) := by
  induction l₁ with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨a, b⟩ := a
    simp only [List.cons_append, inverseLookup]
    split_ifs
    · rfl
    · exact ih

theorem forwardLookup_eq_none {l : PermutationEdges S} {x : S} (h : ∀ q ∈ l, q.1 ≠ x) :
    forwardLookup l x = none := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨a, b⟩ := a
    have hax : a ≠ x := h _ List.mem_cons_self
    simp only [forwardLookup, hax, ite_false]
    exact ih fun q hq ↦ h q (List.mem_cons_of_mem _ hq)

theorem inverseLookup_eq_none {l : PermutationEdges S} {y : S} (h : ∀ q ∈ l, q.2 ≠ y) :
    inverseLookup l y = none := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨a, b⟩ := a
    have hbx : b ≠ y := h _ List.mem_cons_self
    simp only [inverseLookup, hbx, ite_false]
    exact ih fun q hq ↦ h q (List.mem_cons_of_mem _ hq)

/-- Lookups through a filtered `flatMap` agree with lookups through the whole one, at an input none of the
dropped blocks has. -/
theorem forwardLookup_filter_flatMap {ι : Type} (rs : List ι) (P : ι → Bool) (e : ι → PermutationEdges S)
    (x : S) (h : ∀ i ∈ rs, P i = false → ∀ q ∈ e i, q.1 ≠ x) :
    forwardLookup ((rs.filter P).flatMap e) x = forwardLookup (rs.flatMap e) x := by
  induction rs with
  | nil => rfl
  | cons i rs ih =>
    have ih' := ih fun j hj ↦ h j (List.mem_cons_of_mem _ hj)
    cases hP : P i
    · rw [List.filter_cons_of_neg (by simp [hP]), List.flatMap_cons, forwardLookup_append,
        forwardLookup_eq_none (h i List.mem_cons_self hP), Option.none_or, ih']
    · rw [List.filter_cons_of_pos hP, List.flatMap_cons, List.flatMap_cons, forwardLookup_append,
        forwardLookup_append, ih']

theorem inverseLookup_filter_flatMap {ι : Type} (rs : List ι) (P : ι → Bool) (e : ι → PermutationEdges S)
    (y : S) (h : ∀ i ∈ rs, P i = false → ∀ q ∈ e i, q.2 ≠ y) :
    inverseLookup ((rs.filter P).flatMap e) y = inverseLookup (rs.flatMap e) y := by
  induction rs with
  | nil => rfl
  | cons i rs ih =>
    have ih' := ih fun j hj ↦ h j (List.mem_cons_of_mem _ hj)
    cases hP : P i
    · rw [List.filter_cons_of_neg (by simp [hP]), List.flatMap_cons, inverseLookup_append,
        inverseLookup_eq_none (h i List.mem_cons_self hP), Option.none_or, ih']
    · rw [List.filter_cons_of_pos hP, List.flatMap_cons, List.flatMap_cons, inverseLookup_append,
        inverseLookup_append, ih']

variable {Row Dg : Type} {N L : ℕ}

omit [DecidableEq S] in
theorem Chain.mem_edges (c : Chain S Row Dg L) (r : Row) (y : Fin (L + 1) → S) (q : S × S) :
    q ∈ c.edges r y ↔ ∃ k, q = (c.inp r y k, y k) := by
  simp [Chain.edges, eq_comm]

omit [DecidableEq S] in
theorem Chain.mem_chains (c : Chain S Row Dg L) (row : Fin N → Row) (ys : Ys N L S) (R : Finset (Fin N))
    (q : S × S) : q ∈ c.chains row ys R ↔ ∃ i ∈ R, ∃ k, q = (c.inp (row i) (ys i) k, ys i k) := by
  simp only [Chain.chains, List.mem_flatMap, List.mem_filter, List.mem_reverse, List.mem_finRange, true_and,
    decide_eq_true_eq, Chain.mem_edges]

omit [DecidableEq S] in
/-- `chains` filters the leaves. -/
theorem Chain.chains_eq (c : Chain S Row Dg L) (row : Fin N → Row) (ys : Ys N L S) (R : Finset (Fin N)) :
    c.chains row ys R =
      (((List.finRange N).reverse.filter fun i ↦ decide (i ∈ R))).flatMap fun i ↦ c.edges (row i) (ys i) := rfl

/-- **Forward lookups through the revealed chains** agree with those through every chain, at an input of no
unrevealed chain. -/
theorem forwardLookup_chains (c : Chain S Row Dg L) (row : Fin N → Row) (ys : Ys N L S) (R : Finset (Fin N))
    (E E₀ : PermutationEdges S) (x : S) (hx : ∀ i ∉ R, ∀ k, c.inp (row i) (ys i) k ≠ x) :
    forwardLookup (E ++ (c.chains row ys R ++ E₀)) x =
      forwardLookup (E ++ (c.chains row ys Finset.univ ++ E₀)) x := by
  rw [forwardLookup_append, forwardLookup_append E, forwardLookup_append, forwardLookup_append (c.chains _ _ _)]
  congr 2
  rw [Chain.chains_eq, Chain.chains_eq,
    forwardLookup_filter_flatMap _ _ _ x fun i _ hi q hq ↦ ?_]
  · rw [List.filter_eq_self.2 fun i _ ↦ by simp]
  · obtain ⟨k, rfl⟩ := (c.mem_edges _ _ q).1 hq
    exact hx i (by simpa using hi) k

/-- **Inverse lookups through the revealed chains** agree with those through every chain, at an output of no
unrevealed chain. -/
theorem inverseLookup_chains (c : Chain S Row Dg L) (row : Fin N → Row) (ys : Ys N L S) (R : Finset (Fin N))
    (E E₀ : PermutationEdges S) (y : S) (hy : ∀ i ∉ R, ∀ k, ys i k ≠ y) :
    inverseLookup (E ++ (c.chains row ys R ++ E₀)) y =
      inverseLookup (E ++ (c.chains row ys Finset.univ ++ E₀)) y := by
  rw [inverseLookup_append, inverseLookup_append E, inverseLookup_append, inverseLookup_append (c.chains _ _ _)]
  congr 2
  rw [Chain.chains_eq, Chain.chains_eq,
    inverseLookup_filter_flatMap _ _ _ y fun i _ hi q hq ↦ ?_]
  · rw [List.filter_eq_self.2 fun i _ ↦ by simp]
  · obtain ⟨k, rfl⟩ := (c.mem_edges _ _ q).1 hq
    exact hy i (by simpa using hi) k

/-! ### Fresh draws -/

variable [Fintype S] [SampleableType S]

theorem prEvent_uniformAvoiding_of_not_mem (l : List S) (z : S) (hz : z ∉ l) :
    Pr{let y ← uniformAvoiding l}[y = z] = (Fintype.card {y // y ∉ l} : ℝ≥0∞)⁻¹ := by
  have h : ∃ y, y ∉ l := ⟨z, hz⟩
  rw [uniformAvoiding, dite_eq_left_of_eq_true (eq_true h)]
  have : Nonempty {x // x ∉ l} := ⟨⟨z, hz⟩⟩
  rw [show z = Subtype.val (⟨z, hz⟩ : {y // y ∉ l}) from rfl, prEvent_map_injective _ Subtype.val_injective]
  convert (@SampleableType.prEvent_uniformSample_eq_singleton _ (SampleableType.subtype S (· ∉ l)) _ ⟨z, hz⟩)

theorem prEvent_uniformAvoiding_of_mem (l : List S) (z : S) (hz : z ∈ l) (h : ∃ y, y ∉ l) :
    Pr{let y ← uniformAvoiding l}[y = z] = 0 := by
  rw [uniformAvoiding, dite_eq_left_of_eq_true (eq_true h)]
  refine (prEvent_eq_zero_iff _ _).2 fun y hy hyz ↦ ?_
  rw [support_map] at hy
  obtain ⟨⟨w, hw⟩, -, rfl⟩ := hy
  subst hyz; exact hw hz

theorem uniformAvoiding_of_forall_mem (l : List S) (h : ¬ ∃ y, y ∉ l) :
    uniformAvoiding l = ($ᵗ S : ProbComp S) := by
  rw [uniformAvoiding, dite_eq_right_of_eq_false (eq_false h)]

/-- **A draw avoiding fewer states is less likely at each state outside the larger list**, and at each state of
the smaller list's complement that the larger list has only through `B`. -/
theorem prEvent_uniformAvoiding_le (l l' : List S) (B : S → Prop) (hsub : ∀ z ∈ l, z ∈ l')
    (hdiff : ∀ z ∈ l', z ∉ l → B z) (z : S) (hz : ¬ B z) :
    Pr{let y ← uniformAvoiding l}[y = z] ≤ Pr{let y ← uniformAvoiding l'}[y = z] := by
  by_cases hl : ∃ y, y ∉ l
  · by_cases hzl : z ∈ l
    · rw [prEvent_uniformAvoiding_of_mem l z hzl hl]; exact zero_le
    · have hzl' : z ∉ l' := fun h ↦ hz (hdiff z h hzl)
      rw [prEvent_uniformAvoiding_of_not_mem l z hzl, prEvent_uniformAvoiding_of_not_mem l' z hzl']
      refine ENNReal.inv_le_inv.2 (Nat.cast_le.2 (Fintype.card_le_of_injective
        (fun y : {y // y ∉ l'} ↦ (⟨y.1, fun h ↦ y.2 (hsub _ h)⟩ : {y // y ∉ l})) fun a b h ↦ ?_))
      exact Subtype.ext (by simpa using congrArg Subtype.val h)
  · have hl' : ¬ ∃ y, y ∉ l' := fun ⟨y, hy⟩ ↦ hl ⟨y, fun h ↦ hy (hsub y h)⟩
    rw [uniformAvoiding_of_forall_mem l hl, uniformAvoiding_of_forall_mem l' hl']

end MerkleHide
