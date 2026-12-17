-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` WP-Q): the honest algebra's pieces (`Iface.lean`) assembled into
-- `HonestClaims5` (`Defs.lean`), with `Kc5`'s `copyCheck_true` (`formal/Kc5`).
import Completeness5.Iface
import Kc5.Rounds

/-!
# The honest tables satisfy the claims

**`honestClaims5_of`**: from the algebra's pieces (`IndexIface`, `HonestIface`, `ScalarIface`, `ValsIface`, the three
readings), `HonestClaims5 A badS` for any `A` inside every `badAlpha stmt`, `badS α` the degenerate `s`
(`degenerate5` at the honest `next_u, next_v`). The copy claim: the identity at `s` (`Kc5.Consistent5`, then
`Kc5.copyCheck_true`) is `s Z'(s) q(s) + D(s) P(s) + s rest(s) = 0`, so `ζ q(s) + D P(s) = s rest(s)` (characteristic
2, `ζ = Z'(s) s`), which `T`'s reading (`ReadTIface`) scales into the claim's value.
-/

open Polynomial
open LeanVM.Parameters LeanVM.Protocol
open PcsQuotient PcsQuotient.Domain

set_option autoImplicit false

attribute [local irreducible] PcsQuotient.membershipBuilder

namespace PcsQuotient5.C5

/-- **The degenerate `s`** at `α ∉ A`: a vanishing denominator of the reduction, at the honest `next_u, next_v`
(none at `α ∈ A`, where the run is already counted degenerate). -/
noncomputable def badS (A : Finset E) (α : E) : Finset E :=
  if α ∈ A then ∅ else
  Finset.univ.filter fun s ↦
    degenerate5 23 α s ((Kc5.mapE sigmaU5).eval s) ((Kc5.mapE sigmaV5).eval s) = true

theorem hc5_logRows : hc5.logRows = 22 := rfl

theorem cellVars_hc5 : cellVars hc5.logRows = 24 := rfl

/-- The reduction's denominators at `s`. -/
def denoms5 (α s nU nV : E) : List E :=
  (List.range 23).map (fun k ↦ 1 + wAt5 s 23 k) ++
    [1 + wAt5 s 23 23 * s,
      wAt5 s 23 23 * s + (α + s) * (α + nU) * ((α + s + ofK (point (2 ^ 23))) * (α + nV))] ++
    pinPoints5.map (fun p ↦ s + ofK p)

/-- **Off the degenerate `s`**, every denominator, `s` and `w₂₃(s)` are nonzero. -/
theorem nondeg_of {α s nU nV : E} (h : degenerate5 23 α s nU nV = false) :
    (∀ x ∈ denoms5 α s nU nV, x ≠ 0) ∧ s ≠ 0 ∧ wAt5 s 23 23 ≠ 0 := by
  unfold degenerate5 at h
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, List.any_eq_false] at h
  exact ⟨fun x hx h0 ↦ h.1.1 x hx (decide_eq_true h0), h.1.2, h.2⟩

/-- Off the degenerate `s`, the coordinates are defined. -/
theorem coordsOK_of {α s nU nV : E} (h : degenerate5 23 α s nU nV = false) : CoordsOK s := fun k hk ↦
  (nondeg_of h).1 _ (by simp only [denoms5, List.mem_append, List.mem_map, List.mem_range]; exact Or.inl (Or.inl ⟨k, hk, rfl⟩))

/-- Off the degenerate `s`, `1 + ζ ≠ 0` and `ζ + D ≠ 0`. -/
theorem denoms_of {α s nU nV : E} (h : degenerate5 23 α s nU nV = false) :
    1 + wAt5 s 23 23 * s ≠ 0 ∧
      wAt5 s 23 23 * s + (α + s) * (α + nU) * ((α + s + ofK (point (2 ^ 23))) * (α + nV)) ≠ 0 :=
  ⟨(nondeg_of h).1 _ (by simp [denoms5]), (nondeg_of h).1 _ (by simp [denoms5])⟩

/-- Off the degenerate `s`, `s` is off the pins' points. -/
theorem pins_of {α s nU nV : E} (h : degenerate5 23 α s nU nV = false) : ∀ p ∈ pinPoints5, s + ofK p ≠ 0 :=
  fun p hp ↦ (nondeg_of h).1 _ (by simp only [denoms5, List.mem_append, List.mem_map]; exact Or.inr ⟨p, hp, rfl⟩)

/-- **The copy claim's value is `T`'s reading**, from the identity at `s`: with `ζ q + D P = s rest`. -/
theorem copy_value_eq (ε N ζ D s q P rest : E) (h : s * ((ζ * s⁻¹) * q) + D * P + s * rest = 0) (hs : s ≠ 0) :
    ε * N * (1 + ζ)⁻¹ * (ζ + D)⁻¹ * (ζ * q + D * P) = ε * N * (1 + ζ)⁻¹ * s * rest * (ζ + D)⁻¹ := by
  have e : ζ * q + D * P = s * rest := by
    have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
    have : s * (ζ * s⁻¹ * q) = ζ * q := by field_simp
    rw [this] at h
    linear_combination h - (s * rest) * h2
  rw [e]
  ring

/-- `q(s) = A₀(s) + ζ A₁(s)`, `ζ = Z'(s) s`. -/
theorem qPoly_eval {s z : E} (hz : z = (Kc5.mapE (Kc5.vT' P5)).eval s) (R : Kc5.TMsg E) :
    (Kc5.qPoly P5 R).eval s = R.A₀.eval s + z * s * R.A₁.eval s := by
  unfold Kc5.qPoly Kc5.zeta
  rw [eval_add, eval_mul, eval_mul, eval_X, ← hz]

/-- `P(s) = B₀(s) + ζ B₁(s)`. -/
theorem xhPoly_eval {s z : E} (hz : z = (Kc5.mapE (Kc5.vT' P5)).eval s) (R : Kc5.TMsg E) :
    (Kc5.xhPoly P5 R).eval s = R.B₀.eval s + z * s * R.B₁.eval s := by
  unfold Kc5.xhPoly Kc5.zeta
  rw [eval_add, eval_mul, eval_mul, eval_X, ← hz]

/-- **The copy claim holds of `T`** at a non-degenerate `s`, from the identity (`Kc5.Consistent5`) and the readings. -/
theorem copy_claim (hS : ScalarIface) (hT : ReadTIface) (I : Kc5.Index P5) (hIu : I.sigmaU = sigmaU5)
    (hIv : I.sigmaV = sigmaV5) (stmt : Statement) (w : Secret) (coins : V5zCore.Coins5) (α : E) (a b0 : Array E)
    (b : E) (ha : a.size = 2 ^ 24) (hb0 : b0.size = 2 ^ 23)
    (hcons : Kc5.Consistent5 y3 I (Kc5Deployed.stmtOf stmt) (gOf w coins) (msgOf a b0 b) α) (s : E)
    (hnd : degenerate5 23 α s ((Kc5.mapE sigmaU5).eval s) ((Kc5.mapE sigmaV5).eval s) = false) :
    let nU := (Kc5.mapE sigmaU5).eval s
    let nV := (Kc5.mapE sigmaV5).eval s
    let z := wAt5 s 23 23
    let zeta := z * s
    let gamma : E := ofK (point (2 ^ 23))
    let dd := (α + s) * (α + nU) * ((α + s + gamma) * (α + nV))
    let vals := Kc5.trueVals (gOf w coins) s
    tableEval (honestT coins (tdOf a b0 b)) (MaskKer.point 24 (coords5 s 23) limbCoordinates.1.1
        limbCoordinates.1.2 (zeta * (1 + zeta)⁻¹) (dd * (zeta + dd)⁻¹)) =
      limbCoordinates.2 * normAll5 s 23 * (1 + zeta)⁻¹ * s *
        restAt5 y3 α s gamma nU nV (z * pinnedAt5 stmt s (vals 0)) (rowsNextAt5 s 23) vals * (zeta + dd)⁻¹ := by
  intro nU nV z zeta gamma dd vals
  obtain ⟨hpin, hrows, hz, hγ⟩ := hS
  have hco := coordsOK_of hnd
  obtain ⟨h1z, hzD⟩ := denoms_of hnd
  have hs0 : s ≠ 0 := (nondeg_of hnd).2.1
  have hpins := pins_of hnd
  have hcopy : Kc5.copyCheck y3 P5 (Kc5Deployed.stmtOf stmt) (msgOf a b0 b) α s vals
      ((Kc5.mapE I.sigmaU).eval s) ((Kc5.mapE I.sigmaV).eval s) := by
    rw [Kc5.copyCheck_true]
    unfold Kc5.ConsistentAt5
    rw [hcons, eval_zero]
  rw [hIu, hIv] at hcopy
  unfold Kc5.copyCheck at hcopy
  simp only at hcopy
  rw [← hγ] at hcopy
  rw [hT coins a b0 b ha hb0 s zeta dd hco h1z hzD]
  unfold restAt5
  simp only
  rw [hpin stmt s _ hpins, hrows s]
  rw [qPoly_eval (hz s), xhPoly_eval (hz s), ← hz s] at hcopy
  refine copy_value_eq _ _ _ _ s _ _ _ ?_ hs0
  rw [show wAt5 s 23 23 * s * s⁻¹ = wAt5 s 23 23 by field_simp]
  linear_combination hcopy

/-- **The honest tables satisfy the claims off the degenerate challenges.** -/
theorem honestClaims5_of (hI : IndexIface) (hH : HonestIface) (hS : ScalarIface) (hV : ValsIface)
    (hW : ReadWIface) (hX : ReadIndexIface) (hT : ReadTIface) (A : Finset E)
    (hA : ∀ stmt α, α ∉ A → α ∉ badAlpha stmt) : HonestClaims5 A (badS A) := by
  obtain ⟨I, hIu, hIv⟩ := hI
  intro stmt w hrel coins α hα
  obtain ⟨a, b0, b, hdt, ha, hb0, hcons⟩ := hH stmt w hrel coins α (hA stmt α hα)
  refine ⟨tdOf a b0 b, hdt, fun s hs c0 c23 r ↦ ?_⟩
  have hnd : degenerate5 23 α s ((Kc5.mapE sigmaU5).eval s) ((Kc5.mapE sigmaV5).eval s) = false :=
    Bool.eq_false_iff.mpr fun h ↦ hs (by simp only [badS, hα, ite_false]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hco := coordsOK_of hnd
  have hW' := hW w coins s c0 c23 hco
  have hX' := hX w coins s r hco
  rw [hV w coins s] at hW' hX' ⊢
  rw [hc5_logRows]
  exact ⟨_, claimsAt5_eq 22 stmt α s c0 c23 r _ _ _ hnd, hW', hX',
    copy_claim hS hT I hIu hIv stmt w coins α a b0 b ha hb0 (hcons I hIu hIv) s hnd⟩

end PcsQuotient5.C5
