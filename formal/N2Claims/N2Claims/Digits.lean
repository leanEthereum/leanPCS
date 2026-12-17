-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-E; `docs/membership/V5Z.md` §2 "Claims").
import MaskBad.ClaimPoints

/-!
# The digits `w_k = (X² + X)^{∘k}` are linearized, with coefficients and roots in `K`

v5z's claim points take their in-lane coordinates from `s`'s digits `w_k(s)`, `w_0 = s`, `w_{k+1} = w_k² + w_k`
(`PcsQuotient.digitsOf`), as `p_k = w_k(s) / (1 + w_k(s))`. Over abstract `K ⊂ E` (`[E : K] = 3`, characteristic 2):

* `w_k` is additive (`wIter_add`: `x ↦ x² + x` is) and commutes with the Frobenius of `E/K` (`wIter_frob`: its
  coefficients are in `𝔽₂ ⊂ K`);
* **its roots lie in `K`** (`wIter_ker`), for every `k`: `w_{k+1}(x) = w_k(x² + x)`, so `x² + x ∈ K` by induction, and
  `x² + x ∈ K` forces `x ∈ K` (`MaskBad.inK_of_linearized` for `x ↦ x² + x`, whose roots `0, 1` are in `K`);
* so `w_k(s) ∈ K` only when `s ∈ K` (`wIter_notK`), and the same for `p_k`, the Möbius map `w ↦ w/(1 + w)` having
  its coefficients in `K` (`inK_of_coord`); `p_k ≠ 1` always (`coord_ne_one`).

These are the three properties `MaskBad.n2_of_linearized` asks of the coordinate maps, proved of the maps the
verifier computes (`PcsQuotient5.wAt5`); no property of mumbai's `normVanishingAt` (a map on `K`) is needed.
-/

set_option linter.unusedSectionVars false

namespace N2Claims

open MaskBad ZkAlg V5zCore

section Abstract

variable {K E : Type*} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E] [CubicOver K E] [CharP E 2]

/-- One step `x ↦ x² + x`. -/
def step (x : E) : E := x * x + x

/-- **`w_k = (X² + X)^{∘k}`**. -/
def wIter (k : ℕ) (x : E) : E := step^[k] x

theorem one_add_eq_zero_iff {x : E} : 1 + x = 0 ↔ x = 1 := by
  constructor
  · intro h
    calc x = x + (1 + 1) := by rw [CharTwo.add_self_eq_zero, add_zero]
      _ = (1 + x) + 1 := by ring
      _ = 1 := by rw [h, zero_add]
  · rintro rfl
    exact CharTwo.add_self_eq_zero 1

theorem step_add (x y : E) : step (x + y) = step x + step y := by
  unfold step
  have h : (x + y) * (x + y) + (x + y) = x * x + x + (y * y + y) + (x * y + x * y) := by ring
  rw [h, CharTwo.add_self_eq_zero, add_zero]

theorem step_frob (x : E) : step (frob K E x) = frob K E (step x) := by
  simp only [step, map_add, map_mul]

theorem step_ker {x : E} (h : step x = 0) : InK K x := by
  unfold step at h
  have h' : x * (1 + x) = 0 := by rw [← h]; ring
  rcases mul_eq_zero.1 h' with h0 | h1
  · exact ⟨0, by rw [h0, map_zero]⟩
  · exact ⟨1, by rw [one_add_eq_zero_iff.1 h1, map_one]⟩

theorem wIter_zero (x : E) : wIter 0 x = x := rfl

theorem wIter_succ (k : ℕ) (x : E) : wIter (k + 1) x = wIter k x * wIter k x + wIter k x := by
  unfold wIter
  rw [Function.iterate_succ_apply']
  rfl

theorem wIter_succ' (k : ℕ) (x : E) : wIter (k + 1) x = wIter k (step x) := by
  unfold wIter
  rw [Function.iterate_succ_apply]

/-- `w_k` is additive. -/
theorem wIter_add (k : ℕ) (x y : E) : wIter k (x + y) = wIter k x + wIter k y := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih => rw [wIter_succ', wIter_succ', wIter_succ', step_add, ih]

/-- `w_k` commutes with the Frobenius of `E/K`. -/
theorem wIter_frob (k : ℕ) (x : E) : wIter k (frob K E x) = frob K E (wIter k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [wIter_succ', wIter_succ', step_frob, ih]

/-- `x² + x ∈ K` only for `x ∈ K` (`[E : K] = 3` is odd). -/
theorem inK_of_step {x : E} (h : InK K (step x)) : InK K x :=
  inK_of_linearized step_add step_frob (fun _ ↦ step_ker) h

/-- **`w_k`'s roots lie in `K`.** -/
theorem wIter_ker (k : ℕ) {x : E} (h : wIter k x = 0) : InK K x := by
  induction k generalizing x with
  | zero => exact ⟨0, by rw [map_zero]; exact h.symm⟩
  | succ k ih =>
    rw [wIter_succ'] at h
    exact inK_of_step (ih h)

/-- **`w_k(s) ∈ K` only when `s ∈ K`.** -/
theorem inK_of_wIter (k : ℕ) {s : E} (h : InK K (wIter k s)) : InK K s :=
  inK_of_linearized (wIter_add k) (wIter_frob k) (fun _ ↦ wIter_ker k) h

/-- The coordinate `w / (1 + w)` of a digit. -/
def coord (w : E) : E := w * (1 + w)⁻¹

/-- `w / (1 + w) ≠ 1`. -/
theorem coord_ne_one (w : E) : coord w ≠ 1 := by
  unfold coord
  by_cases h : 1 + w = 0
  · rw [h, inv_zero, mul_zero]; exact zero_ne_one
  · intro he
    have hw : w = 1 + w := (mul_inv_eq_one₀ h).1 he
    have : (1 : E) = 0 := by linear_combination -hw
    exact one_ne_zero this

/-- `w / (1 + w) ∈ K` only when `w ∈ K`. -/
theorem inK_of_coord {w : E} (hp : InK K (coord w)) : InK K w := by
  by_cases h : 1 + w = 0
  · exact ⟨1, by rw [one_add_eq_zero_iff.1 h, map_one]⟩
  obtain ⟨a, ha⟩ := hp
  have hpw : coord w * (1 + w) = w := by rw [coord, mul_assoc, inv_mul_cancel₀ h, mul_one]
  have hp1 : 1 + coord w ≠ 0 := fun h' ↦ coord_ne_one w (one_add_eq_zero_iff.1 h')
  have hw : w = coord w * (1 + coord w)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hp1]
    linear_combination -hpw + w * coord w * (CharTwo.two_eq_zero (R := E))
  refine ⟨a * (1 + a)⁻¹, ?_⟩
  rw [map_mul, map_inv₀, map_add, map_one, ha, ← hw]

/-- **The coordinate of digit `k` lies outside `K` when `s` does.** -/
theorem coord_wIter_notK (k : ℕ) {s : E} (hs : ¬ InK K s) : ¬ InK K (coord (wIter k s)) :=
  fun h ↦ hs (inK_of_wIter k (inK_of_coord h))

end Abstract

end N2Claims
