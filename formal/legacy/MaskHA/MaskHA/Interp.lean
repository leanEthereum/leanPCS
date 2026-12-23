-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-C; `docs/ZK_PLAIN_WHIR.md` Lemma 3, stage 2). Built on leanerVM
-- `mumbai`'s (6175f1a0, MIT OR Apache-2.0) novel basis (`LeanVM/Protocol/Whir/NovelBasis.lean`: `range_msgPoly`).
import MaskHA.Construction

/-!
# (N0) holds outright: lanes of `e` bits interpolate on at most `2^e` points

Stage 2 prescribes each lane's `h = 0` half at the opened leaves' points. A lane of `e` bits is a polynomial of
degree `< 2^e` in the novel basis, and the novel basis spans every polynomial of degree `< 2^e` (mumbai's
`range_msgPoly`), so Lagrange interpolation at `≤ 2^e` points gives the lane over `E`; a trace (`trK θ = 1`) takes
it to `K` without moving its values at points of `K`.

* `interp_of_card`: on any `Y ⊆ F`, `F` a finite set of `≤ 2^e` points of `K`;
* `qset_interp` (`nq ≤ 2^e`) and `qset_insert_interp` (`nq + 1 ≤ 2^e`): the field `interp` of `NCondsAt` at the
  opened leaves' points, and with (V5)'s extra leaf.
-/

set_option linter.unusedSectionVars false

namespace MaskHA

open V5zCore ZkAlg LeanVM.Parameters LeanVM.Protocol Polynomial

noncomputable section

variable {e : ℕ}

theorem exists_trK_eq_one : ∃ θ : E, trK (K := K) θ = 1 := by
  obtain ⟨x, hx⟩ := exists_trK_ne_zero (K := K) (E := E)
  refine ⟨(trK (K := K) x)⁻¹ • x, ?_⟩
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hx]

theorem laneEval_eq_novel (he : e ≤ 64) (A : (Fin e → Bool) → K) (y : K) :
    laneEval (Wlo e) A y = ∑ x, A x * (LeanVM.Protocol.Whir.novel (nat x)).eval y := by
  rw [laneEval_eq]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [LeanVM.Protocol.Whir.eval_novel, LeanVM.Protocol.Whir.novelAt_bitsToNat he]
  rfl

/-- **(N0) from a count**: lanes of `e` bits take any values on a set of at most `2^e` points of `K`. -/
theorem interp_of_card (he : e ≤ 64) (F : Finset K) (hF : F.card ≤ 2 ^ e) (Y : Set K) (hY : Y ⊆ F) :
    ∀ t : K → K, ∃ A : (Fin e → Bool) → K, ∀ y ∈ Y, laneEval (Wlo e) A y = t y := by
  classical
  intro t
  have hinj : Set.InjOn (algebraMap K E) (F : Set K) := fun a _ b _ h ↦ (algebraMap K E).injective h
  let p : E[X] := Lagrange.interpolate F (algebraMap K E) (fun y ↦ algebraMap K E (t y))
  have hp : p ∈ degreeLT E (2 ^ e) := by
    rw [mem_degreeLT]
    refine lt_of_lt_of_le (Lagrange.degree_interpolate_lt _ hinj) ?_
    exact_mod_cast hF
  rw [← LeanVM.Protocol.Whir.range_msgPoly he] at hp
  obtain ⟨g, hg⟩ := hp
  obtain ⟨θ, hθ⟩ := exists_trK_eq_one
  refine ⟨fun x ↦ trK (K := K) (θ * g x), fun y hy ↦ ?_⟩
  have hev : ∑ x, g x * algebraMap K E ((LeanVM.Protocol.Whir.novel (nat x)).eval y) = algebraMap K E (t y) := by
    have := Lagrange.eval_interpolate_at_node (fun y ↦ algebraMap K E (t y)) hinj (hY hy)
    rw [← this, show Lagrange.interpolate F (algebraMap K E) (fun y ↦ algebraMap K E (t y)) = p from rfl, ← hg]
    simp only [LeanVM.Protocol.Whir.msgPoly, LinearMap.coe_mk, AddHom.coe_mk, eval_finsetSum, eval_smul,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [eval_map, eval₂_hom]
  apply (algebraMap K E).injective
  rw [laneEval_eq_novel (by omega)]
  have : ∑ x, trK (K := K) (θ * g x) * (LeanVM.Protocol.Whir.novel (nat x)).eval y =
      trK (K := K) (θ * ∑ x, g x * algebraMap K E ((LeanVM.Protocol.Whir.novel (nat x)).eval y)) := by
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← mul_assoc, mul_comm _ (algebraMap K E _), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  rw [this, hev, mul_comm, ← Algebra.smul_def, map_smul, hθ, smul_eq_mul, mul_one]

/-- **(N0) at the opened leaves** when there are at most `2^e` of them. -/
theorem qset_interp (he : e ≤ 64) {m nq : ℕ} (c : OpenCoins (e + 7) m nq) (hnq : nq ≤ 2 ^ e) :
    ∀ t : K → K, ∃ A : (Fin e → Bool) → K, ∀ y ∈ Qset c, laneEval (Wlo e) A y = t y := by
  classical
  refine interp_of_card he (Finset.univ.image fun j ↦ K.ofBits (c.Q j))
    ((Finset.card_image_le).trans (by simpa using hnq)) _ ?_
  rintro _ ⟨j, rfl⟩
  simp

/-- **(N0) at the opened leaves and (V5)'s extra leaf** when there are at most `2^e` of them. -/
theorem qset_insert_interp (he : e ≤ 64) {m nq : ℕ} (c : OpenCoins (e + 7) m nq) (π : ℕ)
    (hnq : nq + 1 ≤ 2 ^ e) :
    ∀ t : K → K, ∃ A : (Fin e → Bool) → K, ∀ y ∈ Qset c ∪ {K.ofBits π}, laneEval (Wlo e) A y = t y := by
  classical
  refine interp_of_card he (insert (K.ofBits π) (Finset.univ.image fun j ↦ K.ofBits (c.Q j)))
    ((Finset.card_insert_le _ _).trans (by
      have := (Finset.card_image_le (s := (Finset.univ : Finset (Fin nq))) (f := fun j ↦ K.ofBits (c.Q j)))
      simp only [Finset.card_univ, Fintype.card_fin] at this
      omega)) _ ?_
  rintro y (⟨j, rfl⟩ | hy)
  · simp
  · rw [Set.mem_singleton_iff] at hy
    simp [hy]

end

end MaskHA
