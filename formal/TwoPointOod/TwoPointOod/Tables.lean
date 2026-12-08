/-
Part of this repository. MIT OR Apache-2.0; see AGENTS.md.

Hypercube tables as candidates. The multilinear extension `mle` of a table on `{0,1}^n` is affine
in every coordinate (`mle_affine`) and interpolates the table (`mle_boolPt`), so distinct tables
are distinct functions (`mle_injective`) and a finite set of tables registers as an envelope of the
same size (`SZero.registerTables`) whose ambiguity is the tables' (`tableEnvelope_ambiguity`).
Tables with entries in a subfield are tables with entries in `F`. This is the standard multilinear
extension, not CompPoly's `CMlPolynomialEval`/`evalMle`; identifying the two (vector layout, bit
order) is left to the caller. New here; Mathlib only.
-/
import TwoPointOod.Semantic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

set_option linter.unusedSectionVars false

namespace TwoPointOod
noncomputable section
open scoped BigOperators Classical

section Tables
variable {F : Type*} [Field F]

/-- Lagrange factor of the Boolean hypercube in one coordinate. -/
def boolFactor (b : Bool) (x : F) : F := if b then x else 1 - x

/-- Multilinear extension of a hypercube table. -/
def mle {n : ℕ} (t : (Fin n → Bool) → F) (z : Fin n → F) : F :=
  ∑ b : Fin n → Bool, t b * ∏ i, boolFactor (b i) (z i)

/-- Embedding of a Boolean point. -/
def boolPt {n : ℕ} (β : Fin n → Bool) : Fin n → F := fun i => if β i then 1 else 0

theorem boolFactor_affine (b : Bool) (x : F) :
    boolFactor b x = boolFactor b 0 + x * (boolFactor b 1 - boolFactor b 0) := by
  cases b <;> simp [boolFactor]; ring

theorem prod_update {n : ℕ} (b : Fin n → Bool) (z : Fin n → F) (j : Fin n) (x : F) :
    ∏ i, boolFactor (b i) (Function.update z j x i) =
      boolFactor (b j) x * ∏ i ∈ Finset.univ.erase j, boolFactor (b i) (z i) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  congr 1
  · simp
  · apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

theorem mle_affine {n : ℕ} (t : (Fin n → Bool) → F) : CoordinateAffine (mle t) := by
  intro z j x
  simp only [mle, prod_update]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [boolFactor_affine (b j) x]
  ring

theorem prod_boolPt {n : ℕ} (b β : Fin n → Bool) :
    ∏ i, boolFactor (b i) (boolPt (F := F) β i) = if b = β then 1 else 0 := by
  split_ifs with h
  · subst h
    apply Finset.prod_eq_one
    intro i _
    cases hb : b i <;> simp [boolFactor, boolPt, hb]
  · obtain ⟨i, hi⟩ : ∃ i, b i ≠ β i := by
      by_contra hc
      exact h (funext fun i => not_not.mp (fun hne => hc ⟨i, hne⟩))
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hb : b i <;> cases hβ : β i <;> simp_all [boolFactor, boolPt]

theorem mle_boolPt {n : ℕ} (t : (Fin n → Bool) → F) (β : Fin n → Bool) :
    mle t (boolPt β) = t β := by
  simp [mle, prod_boolPt]

theorem mle_injective {n : ℕ} : Function.Injective (mle (F := F) (n := n)) := by
  intro t t' h
  funext β
  rw [← mle_boolPt t β, ← mle_boolPt t' β, h]

/-- Envelope of distinct candidate functions given by distinct tables. -/
def tableEnvelope {n : ℕ} (T : Finset ((Fin n → Bool) → F)) : Finset ((Fin n → F) → F) :=
  T.map ⟨mle, mle_injective⟩

theorem tableEnvelope_card {n : ℕ} (T : Finset ((Fin n → Bool) → F)) :
    (tableEnvelope T).card = T.card := by
  simp [tableEnvelope]

theorem tableEnvelope_affine {n : ℕ} (T : Finset ((Fin n → Bool) → F)) :
    ∀ g ∈ tableEnvelope T, CoordinateAffine g := by
  intro g hg
  simp only [tableEnvelope, Finset.mem_map, Function.Embedding.coeFn_mk] at hg
  obtain ⟨t, -, rfl⟩ := hg
  exact mle_affine t

/-- Ambiguity over tables equals ambiguity over the registered functions. -/
theorem tableEnvelope_ambiguity {n : ℕ} (T : Finset ((Fin n → Bool) → F))
    (z₀ z₁ : Fin n → F) :
    (∃ g ∈ tableEnvelope T, ∃ h ∈ tableEnvelope T, g ≠ h ∧ g z₀ = h z₀ ∧ g z₁ = h z₁) ↔
      (∃ t ∈ T, ∃ t' ∈ T, t ≠ t' ∧ mle t z₀ = mle t' z₀ ∧ mle t z₁ = mle t' z₁) := by
  simp only [tableEnvelope, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, _, ⟨t', ht', rfl⟩, hne, h0, h1⟩
    exact ⟨t, ht, t', ht', fun h => hne (h ▸ rfl), h0, h1⟩
  · rintro ⟨t, ht, t', ht', hne, h0, h1⟩
    exact ⟨_, ⟨t, ht, rfl⟩, _, ⟨t', ht', rfl⟩, fun h => hne (mle_injective h), h0, h1⟩

end Tables

section Registration
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {N L : ℕ}
  {R : Type*} [Fintype R] [DecidableEq R] (arity : R → ℕ)

/-- Registering a set of at most `L` distinct hypercube tables is a valid
nonanticipating semantic registration. -/
theorem SZero.registerTables (s : SWorld F R N L) (r : R) (hn : 1 ≤ arity r)
    (hN : arity r ≤ N) (T : Finset ((Fin (arity r) → Bool) → F)) (hT : T.card ≤ L)
    (hf : s r = none) :
    SZero arity s (sput s r (SFrame.birth (arity r) hn hN (tableEnvelope T)
      (by rw [tableEnvelope_card]; exact hT) (tableEnvelope_affine T))) :=
  SZero.register s r hn hN _ _ _ hf

end Registration


/-! ## Axiom checks -/

/-- info: 'TwoPointOod.mle_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.mle_affine

/-- info: 'TwoPointOod.mle_boolPt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.mle_boolPt

/-- info: 'TwoPointOod.mle_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.mle_injective

/-- info: 'TwoPointOod.tableEnvelope_ambiguity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.tableEnvelope_ambiguity

/-- info: 'TwoPointOod.SZero.registerTables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.SZero.registerTables

end
end TwoPointOod
