module

public import Membership.Zk.W.Conds
public import PcsUse.Zk.Layouts
public import Membership.Zk.W.Basic
public import LeanPcs.Zk.Masked.AlgInterface
import LeanPcs.Field
import LeanPcs.Zk.FirstMessage
import LeanPcs.Zk.Alg.Bad
import LeanPcs.Zk.Alg.Cancel

/-!
# `W`'s masks set the out-of-domain value and the first round message

As `LeanPcs.Zk.Alg.Bad` (`exists_masks_oodValue`) and `FirstMessage.lean`
(`exists_masks_firstCoeff`), with the masks on the first `2^12` cells of the halves `h = 0` of
lane `0` (a data lane) and lane `1` (the partner lane of group `0`, in `D`), where `W`'s pruned
layout has masks: stage 3 alone sets the out-of-domain answer, and the two lanes set the first
round message's constant coefficient while keeping it.
-/

@[expose] public section

namespace Membership.Zk.W

open LeanPcs Spec.LeanPcs Spec.Field LeanPcs.Protocol Spec.Verifier LeanPcs.Protocol.EndToEnd
open LeanPcs.Protocol.Whir LeanPcs.Protocol.Whir.Complete LeanPcs LeanPcs.Zk Spec.LeanPcs.Zk LeanPcs.ZkAlg
open Spec.Prover (prodRound)

variable {e : ℕ}

/-- The lanes `0` and `1` are in `L`, and the cells below `2^12` of their halves `h = 0` are
masked. -/
theorem wSupp_lane01 {x : Fin e → Bool} (hx : bitsToNat x < 2 ^ runBits) :
    wSupp x false (Fin.cons false fun _ ↦ false : Fin 6 → Bool) = true ∧
      wSupp x false (Fin.cons true fun _ ↦ false : Fin 6 → Bool) = true := by
  have h0 : bitsToNat (fun _ : Fin 5 ↦ false) = 0 := by simp [bitsToNat]
  refine ⟨?_, ?_⟩ <;> simp [wSupp, inL, inG, gG, gD, h0, hx]

/-- The coordinates of a point of `K`-free coordinates. -/
private theorem out_of_K {z : List E} {n : ℕ} (hz : z.length = n) (hzK : ∀ x ∈ z, inK x = false)
    (k : Fin n) : z.getD k 0 ∉ Set.range (algebraMap K E) :=
  notMem_range_of_inK_eq_false (hzK _ (by
    rw [List.getD_eq_getElem _ _ (by rw [hz]; exact k.isLt)]
    exact List.getElem_mem _))

/-- Tables on the first `2^12` cells reach every value at the cell coordinates of a point with no
coordinate in `K`. -/
theorem exists_low_value (he : runBits ≤ e) (zf : Fin (e + 7) → E)
    (hout : ∀ k, zf k ∉ Set.range (algebraMap K E)) (v : E) :
    ∃ A : (Fin runBits → Bool) → K, mleK (lowExt runBits he A) (zLo zf) = v :=
  lowExt_surjective he (zLo zf) (b₁ := 0) (b₂ := 1) (by decide) (hout _) (hout _)
    (fun _ _ ↦ ne_one_of_notMem (hout _)) v

/-- **`W`'s masks reach every out-of-domain value.** For an out-of-domain point `z` with no
coordinate in `K`, and every `v`, the table of zero data and some masks `pruneW ρ` takes the value
`v` at `z`. -/
theorem exists_masks_oodValue_W (he : runBits ≤ e) (z : List E) (hz : z.length = e + 7)
    (hzK : ∀ x ∈ z, inK x = false) (v : E) :
    ∃ ρ : Vector K (2 ^ (e + 5 + 2)),
      multilinearEval ((table (Vector.replicate _ 0) (pruneW ρ)).toList.map ofK) z = v := by
  classical
  set zf : Fin (e + 7) → E := fun k ↦ z.getD k 0 with hzf
  have hout : ∀ k, zf k ∉ Set.range (algebraMap K E) := out_of_K hz hzK
  have hne1 : ∀ k, 1 - zf k ≠ 0 := fun k h ↦
    hout k ⟨1, by rw [map_one]; exact (sub_eq_zero.mp h)⟩
  set c : E := eqb (zf hC) false * cubeEq (fun b ↦ zf (laneC b)) (fun _ ↦ false) with hc
  have hc0 : c ≠ 0 := by
    refine mul_ne_zero (hne1 _) (Finset.prod_ne_zero_iff.mpr fun b _ ↦ ?_)
    simpa using hne1 (laneC b)
  obtain ⟨A', hA⟩ := exists_low_value he zf hout (v / c)
  set A := lowExt runBits he A'
  have hM : ∀ x h u, ¬ (h = true ∧ u 0 = false) → wSupp x h u = false →
      (if h = false ∧ u = (fun _ ↦ false) then A x else 0) = 0 := by
    intro x h u _ hs
    split_ifs with h1
    · by_contra hA0
      have hx := lt_of_lowExt_ne_zero (h := he) (A := A') hA0
      have h0 : (fun _ : Fin 6 ↦ false) = (Fin.cons false fun _ ↦ false : Fin 6 → Bool) := by
        funext b; refine Fin.cases ?_ (fun _ ↦ ?_) b <;> rfl
      rw [h1.1, h1.2, h0, (wSupp_lane01 hx).1] at hs
      exact absurd hs (by decide)
    · rfl
  obtain ⟨ρ, hρ⟩ := exists_masks_W (e := e) (fun x h u ↦
    if h = false ∧ u = (fun _ ↦ false) then A x else 0) hM
  refine ⟨ρ, ?_⟩
  have hcell : ∀ x h u, cell (table (Vector.replicate (2 ^ (e + 5)) 0) (pruneW ρ)) x h u =
      if h = false ∧ u = (fun _ ↦ false) then A x else 0 := fun x h u ↦ by
    rw [cell_table]
    split_ifs with h1 h2 h2
    · exact absurd h1.1 (by simp [h2.1])
    · exact dcell_replicate_zero x _
    · rw [hρ x h u h1]; simp only [h2, and_self, ↓reduceIte]
    · rw [hρ x h u h1]; simp only [h2, ↓reduceIte]
  rw [← ofFn_getD z hz]
  refine (multilinearEval_toList (n := e + 7) _ zf).trans ?_
  rw [eval_cells', sum_bool]
  have htrue : ∀ u, (fun x ↦ cell (table (Vector.replicate (2 ^ (e + 5)) 0) (pruneW ρ)) x true u) =
      fun _ ↦ 0 := fun u ↦ funext fun x ↦ by rw [hcell]; simp
  simp only [htrue, mleK_zero, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single (fun _ ↦ false) (fun u _ hu ↦ ?_) (by simp)]
  · have hfalse : (fun x ↦ cell (table (Vector.replicate (2 ^ (e + 5)) 0) (pruneW ρ)) x false
        (fun _ ↦ false)) = A := funext fun x ↦ by rw [hcell]; simp
    rw [hfalse]
    show eqb (zf hC) false * (cubeEq (fun b ↦ zf (laneC b)) (fun _ ↦ false) *
      mleK A (zLo zf)) = v
    rw [hA, ← mul_assoc, ← hc, mul_div_cancel₀ _ hc0]
  · have hz0 : (fun x ↦ cell (table (Vector.replicate (2 ^ (e + 5)) 0) (pruneW ρ)) x false u) =
        fun _ ↦ 0 := funext fun x ↦ by rw [hcell]; simp [hu]
    rw [hz0, mleK_zero, mul_zero]

/-- **`W`'s masks set the first round message and keep the committed value**, for data of
`2^(e+5)` words: `A` on the lane `0` gives the coefficient, `B` on the lane `1` cancels its value at
the out-of-domain point, both on their first `2^12` cells. -/
theorem exists_masks_firstCoeff_W (he : runBits ≤ e) (p : Vector E (e + 5)) (z : List E)
    (hz : z.length = e + 7) (hzK : ∀ x ∈ z, inK x = false) (ε : E) (hε : ε ≠ 0) (c : E) :
    ∃ ρ : Vector K (2 ^ (e + 5 + 2)),
      multilinearEval ((table (Vector.replicate _ 0) (pruneW ρ)).toList.map ofK) z = 0 ∧
        (prodRound (LeanPcs.Zk.level0Fold ε (point p).toList z
          (table (Vector.replicate _ 0) (pruneW ρ)) [])).headD 0 = c := by
  set zf : Fin (e + 7) → E := fun k ↦ z.getD k 0 with hzf
  have hout : ∀ k, zf k ∉ Set.range (algebraMap K E) := out_of_K hz hzK
  have hne1 : ∀ k, 1 - zf k ≠ 0 := fun k h ↦
    hout k ⟨1, by rw [map_one]; exact (sub_eq_zero.mp h)⟩
  have hne0 : ∀ k, zf k ≠ 0 := fun k h ↦ hout k ⟨0, by rw [map_zero]; exact h.symm⟩
  have hD : cubeEq (αB fun b ↦ zf (laneC b)) (fun _ ↦ false) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun b _ ↦ by simpa [αB] using hne1 (laneC b.succ)
  generalize hDdef : cubeEq (αB fun b ↦ zf (laneC b)) (fun _ ↦ false) = D at hD
  have hcA : (1 - zf hC) * ((1 - zf (laneC 0)) * D) ≠ 0 :=
    mul_ne_zero (hne1 _) (mul_ne_zero (hne1 _) hD)
  have hcB : (1 - zf hC) * (zf (laneC 0) * D) ≠ 0 :=
    mul_ne_zero (hne1 _) (mul_ne_zero (hne0 _) hD)
  obtain ⟨A', hA⟩ := exists_low_value he zf hout (c / ε / ((1 - zf hC) * ((1 - zf (laneC 0)) * D)))
  obtain ⟨B', hB⟩ := exists_low_value he zf hout (c / ε / ((1 - zf hC) * (zf (laneC 0) * D)))
  set A := lowExt runBits he A'
  set B := lowExt runBits he B'
  have hA' : (1 - zf hC) * ((1 - zf (laneC 0)) * D) * mleK A (fun b ↦ zf (lo b)) = c / ε := by
    rw [show mleK A (fun b ↦ zf (lo b)) = _ from hA]; exact mul_div_cancel₀ _ hcA
  have hB' : (1 - zf hC) * (zf (laneC 0) * D) * mleK B (fun b ↦ zf (lo b)) = c / ε := by
    rw [show mleK B (fun b ↦ zf (lo b)) = _ from hB]; exact mul_div_cancel₀ _ hcB
  have hε' : ε * (c / ε) = c := mul_div_cancel₀ _ hε
  have hu : (Fin.cons false fun _ ↦ false : Fin 6 → Bool) ≠ Fin.cons true fun _ ↦ false :=
    fun h ↦ by
      have := congrFun h 0
      simp at this
  have hM : ∀ x h u, ¬ (h = true ∧ u 0 = false) → wSupp x h u = false →
      (if h = false ∧ u = (Fin.cons false fun _ ↦ false : Fin 6 → Bool) then A x
        else if h = false ∧ u = (Fin.cons true fun _ ↦ false : Fin 6 → Bool) then B x
        else 0) = 0 := by
    intro x h u _ hs
    split_ifs with h1 h2
    · by_contra hA0
      have hx := lt_of_lowExt_ne_zero (h := he) (A := A') hA0
      rw [h1.1, h1.2, (wSupp_lane01 hx).1] at hs
      exact absurd hs (by decide)
    · by_contra hB0
      have hx := lt_of_lowExt_ne_zero (h := he) (A := B') hB0
      rw [h2.1, h2.2, (wSupp_lane01 hx).2] at hs
      exact absurd hs (by decide)
    · rfl
  obtain ⟨ρ, hρ⟩ := exists_masks_W (e := e) (fun x h u ↦
    if h = false ∧ u = (Fin.cons false fun _ ↦ false : Fin 6 → Bool) then A x
    else if h = false ∧ u = (Fin.cons true fun _ ↦ false : Fin 6 → Bool) then B x else 0) hM
  have hcell : ∀ x h u, cell (table (Vector.replicate (2 ^ (e + 5)) 0) (pruneW ρ)) x h u =
        if h = false ∧ u = (Fin.cons false fun _ ↦ false : Fin 6 → Bool) then A x
      else if h = false ∧ u = (Fin.cons true fun _ ↦ false : Fin 6 → Bool) then B x
      else 0 := fun x h u ↦ by
    rw [cell_table]
    by_cases h1 : h = true ∧ u 0 = false
    · simp only [h1, and_self, ↓reduceIte]
      rw [dcell_replicate_zero]
      simp
    · simp only [h1, ↓reduceIte]
      exact hρ x h u h1
  have hev := tableEval_two_lanes _ A B hu hcell
  refine ⟨ρ, ?_, ?_⟩
  · rw [← ofFn_getD z hz]
    refine (multilinearEval_toList (n := e + 7) _ zf).trans ?_
    rw [hev, cubeEq_cons, cubeEq_cons, hDdef]
    simp only [eqb_true, eqb_false]
    linear_combination hA' + hB' + (c / ε) * LeanPcs.Field.two_eq_zero_E
  · rw [toList_point, ← ofFn_getD z hz]
    refine (headD_prodRound_level0 ε (pointFn p) zf _).trans ?_
    rw [hev, hev, linePoint_one_hC (pointFn p), pointFn_hC, linePoint_one_hC zf,
      linePoint_one_lo zf, cubeEq_linePoint_one zf, cubeEq_linePoint_one zf, hDdef]
    simp only [eqb_true, eqb_false, sub_self, sub_zero, zero_mul, mul_zero, zero_add, add_zero,
      one_mul]
    linear_combination ε * hA' + hε'

end Membership.Zk.W

end
