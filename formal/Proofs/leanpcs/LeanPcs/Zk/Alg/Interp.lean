module

public import LeanPcs.Zk.Alg.Conds
public import LeanPcs.Protocol.Whir.NovelSpan
import Mathlib.LinearAlgebra.Lagrange

/-!
# Lanes of `e` bits interpolate on at most `2^e` points

A lane of `e` bits is a polynomial of degree below `2^e` in the novel basis, and the novel basis
spans every polynomial of degree below `2^e` (`range_msgPoly`). Lagrange interpolation at at most
`2^e` points gives the lane over `E`, and a trace of `E` onto `K` that is `1` on some element
takes it to `K` without moving its values at points of `K`.
-/

open LeanPCS

@[expose] public section

namespace LeanPcs.ZkAlg

open Spec.Field LeanPcs.Zk Polynomial LeanPcs.Field

private theorem exists_trK_eq_one : ∃ θ : E, trK θ = 1 := by
  obtain ⟨x, hx⟩ := exists_trK_ne_zero
  refine ⟨(trK x)⁻¹ • x, ?_⟩
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hx]

/-- A lane of `e` bits at a point of `K`, as the sum of its coefficients against the novel basis
polynomials. -/
theorem laneEval_hatW_eq {e : ℕ} (he : e ≤ 64) (A : (Fin e → Bool) → K) (y : K) :
    laneEval (hatW e) A y =
      ∑ x, A x * (LeanPcs.Protocol.Whir.novel (LeanPcs.Protocol.Whir.bitsToNat x)).eval y := by
  rw [laneEval_eq]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [LeanPcs.Protocol.Whir.eval_novel, LeanPcs.Protocol.Whir.novelAt_bitsToNat he]
  simp [prodW, hatW]

/-- **Lanes of `e` bits take any values on a set of at most `2^e` points of `K`.** -/
theorem interp_of_card {e : ℕ} (he : e ≤ 64) (F : Finset K) (hF : F.card ≤ 2 ^ e) (Y : Set K)
    (hY : Y ⊆ F) :
    ∀ t : K → K, ∃ A : (Fin e → Bool) → K, ∀ y ∈ Y, laneEval (hatW e) A y = t y := by
  classical
  intro t
  have hinj : Set.InjOn (algebraMap K E) (F : Set K) :=
    fun a _ b _ h ↦ (algebraMap K E).injective h
  let p : E[X] := Lagrange.interpolate F (algebraMap K E) (fun y ↦ algebraMap K E (t y))
  have hp : p ∈ degreeLT E (2 ^ e) := by
    rw [mem_degreeLT]
    refine lt_of_lt_of_le (Lagrange.degree_interpolate_lt _ hinj) ?_
    exact_mod_cast hF
  rw [← LeanPcs.Protocol.Whir.range_msgPoly he] at hp
  obtain ⟨g, hg⟩ := hp
  obtain ⟨θ, hθ⟩ := exists_trK_eq_one
  refine ⟨fun x ↦ trK (θ * g x), fun y hy ↦ ?_⟩
  have hev : ∑ x, g x * algebraMap K E
      ((LeanPcs.Protocol.Whir.novel (LeanPcs.Protocol.Whir.bitsToNat x)).eval y) =
        algebraMap K E (t y) := by
    have := Lagrange.eval_interpolate_at_node (fun y ↦ algebraMap K E (t y)) hinj (hY hy)
    rw [← this, show Lagrange.interpolate F (algebraMap K E) (fun y ↦ algebraMap K E (t y)) = p
      from rfl, ← hg]
    simp only [LeanPcs.Protocol.Whir.msgPoly, LinearMap.coe_mk, AddHom.coe_mk, eval_finsetSum,
      eval_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [eval_map, eval₂_hom]
  apply (algebraMap K E).injective
  rw [laneEval_hatW_eq he]
  have : ∑ x, trK (θ * g x) * (LeanPcs.Protocol.Whir.novel (LeanPcs.Protocol.Whir.bitsToNat x)).eval y
      = trK (θ * ∑ x, g x * algebraMap K E
        ((LeanPcs.Protocol.Whir.novel (LeanPcs.Protocol.Whir.bitsToNat x)).eval y)) := by
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← mul_assoc, mul_comm _ (algebraMap K E _), ← Algebra.smul_def, map_smul, smul_eq_mul,
      mul_comm]
  rw [this, hev, mul_comm, ← Algebra.smul_def, map_smul, hθ, smul_eq_mul, mul_one]

end LeanPcs.ZkAlg

end
