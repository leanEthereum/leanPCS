-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Membership.Zk.Compose.Reveal.Lagrange
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic

/-!
# The theorem on tables: the witness's columns over the half-domain

The half-domain `D ⊂ K` (`T'`), the columns `u, v : K → K` read on `D`, their interpolants
`ũ(z) = Σ_{y ∈ D} u(y) L_y(z)` (`interpOn`). The padding rows' cells sit at `t_i` and `t_i + 1`, all `2N` distinct
(`Distinct`) and in `D`; the witness is any pair of tables `u₀, v₀` (its values at the padding cells are overwritten,
`fill`): `u(t_i) = x_i`, `u(t_i + 1) = e_i + c_i + x_i c_i`, `v(t_i) = e_i`, `v(t_i + 1) = c_i`
(`Spec.Membership.columnsOf`).

* `interp_fill`: `ũ(z)` is the rest of the table's part plus `padU`; so `(ũ(s), ṽ(s + 1), ũ(s + 1) + ṽ(s))` is
  `revealedPad` with `w` the rest's part (`revealedTable_eq`).
* `padS_injective`: distinct cells make the `padS(t_i)` distinct (`padS(t) = padS(t')` iff `t' ∈ {t, t + 1}`).
* **`revealedUniform_table`**: with any `LagrangeAt` weights; **`revealedUniform_lagrange`**: with the Lagrange basis
  of an additive subgroup `D ∋ 1` (`lagrangeW`), every hypothesis on the weights discharged.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Membership.Zk.Compose

open LeanVM.Parameters

section Fill

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The interpolant of the table `u` on `D` at `z`: `Σ_{y ∈ D} u(y) L_y(z)`. -/
noncomputable def interpOn (L : K → E → E) (D : Finset K) (u : K → K) (z : E) : E :=
  ∑ y ∈ D, algebraMap K E (u y) * L y z

/-- **The padding cells are `2N` distinct points**: `t` injective and `t_i + 1 ≠ t_j`. -/
structure Distinct (t : ι → K) : Prop where
  inj : Function.Injective t
  succ_ne : ∀ i j, t i + 1 ≠ t j

/-- The table `u₀` with the padding cells overwritten: `t_i ↦ a_i`, `t_i + 1 ↦ b_i`. -/
noncomputable def fill (t : ι → K) (u₀ : K → K) (a b : ι → K) (y : K) : K := by
  classical exact
    if h : ∃ i, t i = y then a h.choose else if h' : ∃ i, t i + 1 = y then b h'.choose else u₀ y

/-- The filled table takes `a i` at `t i`. -/
theorem fill_at {t : ι → K} (ht : Distinct t) (u₀ : K → K) (a b : ι → K) (i : ι) :
    fill t u₀ a b (t i) = a i := by
  have h : ∃ j, t j = t i := ⟨i, rfl⟩
  unfold fill
  split_ifs
  exact congrArg a (ht.inj (Exists.choose_spec h))

/-- The filled table takes `b i` at `t i + 1`. -/
theorem fill_at_succ {t : ι → K} (ht : Distinct t) (u₀ : K → K) (a b : ι → K) (i : ι) :
    fill t u₀ a b (t i + 1) = b i := by
  have h0 : ¬ ∃ j, t j = t i + 1 := fun ⟨j, hj⟩ ↦ ht.succ_ne i j hj.symm
  have h : ∃ j, t j + 1 = t i + 1 := ⟨i, rfl⟩
  unfold fill
  split_ifs
  exact congrArg b (ht.inj (add_right_cancel (Exists.choose_spec h)))

/-- Off the padding points, the filled table is `u₀`. -/
theorem fill_off {t : ι → K} (u₀ : K → K) (a b : ι → K) {y : K} (h1 : ∀ i, t i ≠ y)
    (h2 : ∀ i, t i + 1 ≠ y) : fill t u₀ a b y = u₀ y := by
  have h1' : ¬ ∃ i, t i = y := fun ⟨i, hi⟩ ↦ h1 i hi
  have h2' : ¬ ∃ i, t i + 1 = y := fun ⟨i, hi⟩ ↦ h2 i hi
  unfold fill
  split_ifs
  rfl

/-- The padding cells. -/
def padCells (t : ι → K) : Finset K := Finset.univ.image t ∪ Finset.univ.image fun i ↦ t i + 1

/-- **`ũ(z)` = the rest of the table's part + the padding rows' part.** -/
theorem interp_fill (L : K → E → E) {D : Finset K} {t : ι → K} (ht : Distinct t)
    (hD : ∀ i, t i ∈ D ∧ t i + 1 ∈ D) (u₀ : K → K) (a b : ι → K) (z : E) :
    interpOn L D (fill t u₀ a b) z =
      interpOn L (D \ padCells t) u₀ z +
        ∑ i, (algebraMap K E (a i) * L (t i) z + algebraMap K E (b i) * L (t i + 1) z) := by
  have hsub : padCells t ⊆ D := by
    intro y hy
    rcases Finset.mem_union.1 hy with hy | hy <;> obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    · exact (hD i).1
    · exact (hD i).2
  unfold interpOn
  rw [← Finset.sum_sdiff hsub]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hy' := (Finset.mem_sdiff.1 hy).2
    rw [fill_off u₀ a b (fun i h ↦ hy' (Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, h⟩)))
      (fun i h ↦ hy' (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, h⟩)))]
  · have hdisj : Disjoint (Finset.univ.image t) (Finset.univ.image fun i ↦ t i + 1) := by
      rw [Finset.disjoint_left]
      intro y hy hy'
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hy'
      exact ht.succ_ne j i hj
    rw [padCells, Finset.sum_union hdisj, Finset.sum_image (fun i _ j _ h ↦ ht.inj h),
      Finset.sum_image (fun i _ j _ h ↦ ht.inj (add_right_cancel h)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fill_at ht, fill_at_succ ht]

/-- The revealed values of the tables (v5c): `(ũ(s), ṽ(s + 1), ũ(s + 1) + ṽ(s))` with the padding rows' words
written in (`u(t_i) = x_i`, `u(t_i + 1) = e_i + c_i + x_i c_i`, `v(t_i) = e_i`, `v(t_i + 1) = c_i`). -/
noncomputable def revealedTable (L : K → E → E) (D : Finset K) (s : E) (t : ι → K) (u₀ v₀ : K → K)
    (x c e : ι → K) : E × E × E :=
  (interpOn L D (fill t u₀ x fun i ↦ e i + c i + x i * c i) s, interpOn L D (fill t v₀ e c) (s + 1),
    interpOn L D (fill t u₀ x fun i ↦ e i + c i + x i * c i) (s + 1) + interpOn L D (fill t v₀ e c) s)

/-- **The tables' revealed values are `revealedPad`**, `w` the rest of the tables' part. -/
theorem revealedTable_eq (L : K → E → E) {D : Finset K} (s : E) {t : ι → K} (ht : Distinct t)
    (hD : ∀ i, t i ∈ D ∧ t i + 1 ∈ D) (u₀ v₀ : K → K) (x c e : ι → K) :
    revealedTable L D s t u₀ v₀ x c e =
      revealedPad L s t (interpOn L (D \ padCells t) u₀ s, interpOn L (D \ padCells t) v₀ (s + 1),
        interpOn L (D \ padCells t) u₀ (s + 1) + interpOn L (D \ padCells t) v₀ s) x c e := by
  simp only [revealedTable, revealedPad, padU, padV, interp_fill L ht hD]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only [add_assoc]
  abel

end Fill

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Distinct cells make the `padS(t_i)` distinct** (`padS(t) + padS(t') = (t + t')(t + t' + 1)`). -/
theorem padS_injective {t : ι → K} (ht : Distinct t) : Function.Injective fun i ↦ padS (t i) := by
  intro i j h
  simp only [padS] at h
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have : (t i + t j) * (t i + t j + 1) = 0 := by linear_combination h + (t i * t j + t j ^ 2 + t j) * h2
  rcases mul_eq_zero.1 this with h0 | h0
  · apply ht.inj
    linear_combination h0 - t j * h2
  · exact absurd (by linear_combination h0 - t j * h2) (ht.succ_ne i j)

/-- **`revealedUniform` on tables**: for `N ≥ 6` distinct padding cells in `D`, `Pr[x ∈ Bad t] ≤ |K|^17/|K|^N`,
and for every `s ∉ K`, every weights `L` with `LagrangeAt L κ s t`, every `x ∉ Bad t` and every witness tables
`u₀, v₀`, the revealed `(ũ(s), ṽ(s + 1), ũ(s + 1) + ṽ(s))` is exactly uniform on `E³` over the `c`- and `e`-words. -/
theorem revealedUniform_table {D : Finset K} {t : ι → K} (ht : Distinct t) (hD : ∀ i, t i ∈ D ∧ t i + 1 ∈ D)
    (hN : 6 ≤ Fintype.card ι) :
    (uniformPmf (ι → K)).toOuterMeasure (Bad t) ≤
        (Fintype.card K : ENNReal) ^ 17 / (Fintype.card K : ENNReal) ^ Fintype.card ι ∧
      ∀ s : E, s ∉ Set.range (algebraMap K E) → ∀ (L : K → E → E) (κ : E), LagrangeAt L κ s t →
        ∀ x ∉ Bad t, ∀ u₀ v₀ : K → K,
          PMF.map (fun ce : (ι → K) × (ι → K) ↦ revealedTable L D s t u₀ v₀ x ce.1 ce.2)
              (uniformPmf _) = uniformPmf (E × E × E) := by
  obtain ⟨hbad, hunif⟩ := revealedUniform t (padS_injective ht) hN
  refine ⟨hbad, fun s hs L κ hL x hx u₀ v₀ ↦ ?_⟩
  simp only [revealedTable_eq L s ht hD]
  exact hunif s hs L κ hL x hx _

/-- **`revealedUniform` with the Lagrange basis** of an additive subgroup `D ∋ 1` (`T'`): no hypothesis on the
weights is left. -/
theorem revealedUniform_lagrange {D : Finset K} (hDadd : AddClosed D) (h1 : (1 : K) ∈ D) {t : ι → K}
    (ht : Distinct t) (htD : ∀ i, t i ∈ D) (hN : 6 ≤ Fintype.card ι) :
    (uniformPmf (ι → K)).toOuterMeasure (Bad t) ≤
        (Fintype.card K : ENNReal) ^ 17 / (Fintype.card K : ENNReal) ^ Fintype.card ι ∧
      ∀ s : E, s ∉ Set.range (algebraMap K E) → ∀ x ∉ Bad t, ∀ u₀ v₀ : K → K,
          PMF.map (fun ce : (ι → K) × (ι → K) ↦ revealedTable (lagrangeW D) D s t u₀ v₀ x ce.1 ce.2)
              (uniformPmf _) = uniformPmf (E × E × E) := by
  obtain ⟨hbad, hunif⟩ := revealedUniform_table ht (fun i ↦ ⟨htD i, hDadd.add _ (htD i) _ h1⟩) hN
  exact ⟨hbad, fun s hs x hx u₀ v₀ ↦
    hunif s hs (lagrangeW D) _ (lagrangeAt_lagrangeW hDadd h1 htD hs) x hx u₀ v₀⟩

/-- info: 'Membership.Zk.Compose.revealedUniform_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms revealedUniform_table

/-- info: 'Membership.Zk.Compose.revealedUniform_lagrange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms revealedUniform_lagrange

end Membership.Zk.Compose

end
