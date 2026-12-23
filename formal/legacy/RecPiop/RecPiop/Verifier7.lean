-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. The arithmetic of `pi2::verifier::reduce` (π2v7) at the
-- claim on `Q`, `docs/night/rlcvp.md` §1: its field algebra, over any field of characteristic two.
import Mathlib

/-!
# π2v7's verifier at `t`: the claim on `Q` is the identity (field algebra)

The verifier computes (`rlcvp.md` §1) `P_v(t) = v_0 + w_m A/B`, `c(α) = C_n/C_d`, `c_h = (α + t)(α + σ')`,
`Y_1 = c_h + t w_m`, `Y_2 = c_h + t w_m²`, `z_0 = t w_m/Y_1`, `z_1 = t w_m²/Y_2`,
`num_1 = C_n w_m c_h B + t C_d (v_0 (α + σ') B + ((v_0 + κ') B + w_m A)(α + t))` (`= R t B C_d`) and `Q`'s claim's
value `scale · t · c_h · num_1 / (w_m Y_1 Y_2 B C_d)`. **`claim7_iff`**: with the nonzero checks, the value is `scale · (t/w_m) ·`
the slots' combination at `(z_0, z_1)` (`H`, `q`'s digits, `G`) exactly when `c_h² H + t w_m c_h (q_0 + w_m q_1) + t² w_m³ G
= t c_h R`, `R = c (w_m/t) c_h + v_0 (α + σ') + (P_v(t) + κ')(α + t)`: `RecPiop.Circuit.QClaim7`'s equation, which
`iPoly7_eval_eq` identifies with `I(t) = 0`.
-/

namespace RecPiop

variable {F : Type} [Field F] [CharP F 2]

/-- `c_h`. -/
def ch7 (α σ' t : F) : F := (α + t) * (α + σ')

/-- `num_1`. -/
def num17 (Cn Cd A B wm t α σ' κ' v0 : F) : F :=
  Cn * wm * ch7 α σ' t * B + t * Cd * (v0 * (α + σ') * B + ((v0 + κ') * B + wm * A) * (α + t))

/-- `R`, with `P_v(t) = v_0 + w_m A/B` and `c = C_n/C_d`. -/
noncomputable def R7 (Cn Cd A B wm t α σ' κ' v0 : F) : F :=
  Cn / Cd * (wm / t) * ch7 α σ' t + v0 * (α + σ') + ((v0 + wm * A / B) + κ') * (α + t)

/-- `Q`'s claim's value. -/
noncomputable def value7 (scale Cn Cd A B wm t α σ' κ' v0 : F) : F :=
  scale * t * ch7 α σ' t * num17 Cn Cd A B wm t α σ' κ' v0 *
    (wm * (ch7 α σ' t + t * wm) * (ch7 α σ' t + t * (wm * wm)) * B * Cd)⁻¹

theorem num17_eq {Cn Cd A B wm t α σ' κ' v0 : F} (ht : t ≠ 0) (hB : B ≠ 0) (hCd : Cd ≠ 0) :
    num17 Cn Cd A B wm t α σ' κ' v0 = R7 Cn Cd A B wm t α σ' κ' v0 * t * B * Cd := by
  unfold num17 R7
  field_simp
  ring

/-- `1 + x/Y = c/Y` when `Y = c + x` (characteristic two). -/
theorem one_add_div {c x Y : F} (hY : Y = c + x) (hY0 : Y ≠ 0) : 1 + x * Y⁻¹ = c * Y⁻¹ := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have : c = Y + x := by rw [hY]; linear_combination (-x) * h2
  conv_rhs => rw [this, add_mul, mul_inv_cancel₀ hY0]

/-- **The claim on `Q` is the identity.** -/
theorem claim7_iff {scale Cn Cd A B wm t α σ' κ' v0 H q0 q1 G : F} (hscale : scale ≠ 0) (ht : t ≠ 0)
    (hw : wm ≠ 0) (hB : B ≠ 0) (hCd : Cd ≠ 0) (hch : ch7 α σ' t ≠ 0)
    (hY1 : ch7 α σ' t + t * wm ≠ 0) (hY2 : ch7 α σ' t + t * (wm * wm) ≠ 0) :
    value7 scale Cn Cd A B wm t α σ' κ' v0 =
        scale * (t * wm⁻¹) *
          ((1 + t * wm * (ch7 α σ' t + t * wm)⁻¹) * (1 + t * (wm * wm) * (ch7 α σ' t + t * (wm * wm))⁻¹) * H +
            t * wm * (ch7 α σ' t + t * wm)⁻¹ * (1 + t * (wm * wm) * (ch7 α σ' t + t * (wm * wm))⁻¹) * q0 +
            (1 + t * wm * (ch7 α σ' t + t * wm)⁻¹) * (t * (wm * wm) * (ch7 α σ' t + t * (wm * wm))⁻¹) * q1 +
            t * wm * (ch7 α σ' t + t * wm)⁻¹ * (t * (wm * wm) * (ch7 α σ' t + t * (wm * wm))⁻¹) * G) ↔
      ch7 α σ' t ^ 2 * H + t * wm * ch7 α σ' t * (q0 + wm * q1) + t ^ 2 * wm ^ 3 * G =
        t * ch7 α σ' t * R7 Cn Cd A B wm t α σ' κ' v0 := by
  generalize hcdef : ch7 α σ' t = c at *
  generalize hY1d : c + t * wm = Y1 at *
  generalize hY2d : c + t * (wm * wm) = Y2 at *
  rw [one_add_div hY1d.symm hY1, one_add_div hY2d.symm hY2]
  unfold value7
  rw [hcdef, hY1d, hY2d, num17_eq ht hB hCd]
  set R := R7 Cn Cd A B wm t α σ' κ' v0
  have hk : scale * t / (wm * (Y1 * Y2)) ≠ 0 :=
    div_ne_zero (mul_ne_zero hscale ht) (mul_ne_zero hw (mul_ne_zero hY1 hY2))
  have hV : scale * t * c * (R * t * B * Cd) * (wm * Y1 * Y2 * B * Cd)⁻¹ =
      scale * t / (wm * (Y1 * Y2)) * (t * c * R) := by
    field_simp
  have hS : scale * (t * wm⁻¹) * (c * Y1⁻¹ * (c * Y2⁻¹) * H + t * wm * Y1⁻¹ * (c * Y2⁻¹) * q0 +
      c * Y1⁻¹ * (t * (wm * wm) * Y2⁻¹) * q1 + t * wm * Y1⁻¹ * (t * (wm * wm) * Y2⁻¹) * G) =
      scale * t / (wm * (Y1 * Y2)) * (c ^ 2 * H + t * wm * c * (q0 + wm * q1) + t ^ 2 * wm ^ 3 * G) := by
    field_simp
    ring
  rw [hV, hS]
  exact (mul_right_inj' hk).trans eq_comm

end RecPiop

/-- info: 'RecPiop.claim7_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecPiop.claim7_iff
