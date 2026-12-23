-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. The form follows `Numbers.lean`.
import RecPiop.Rounds7
import RecPiop.Numbers

/-!
# π2v7's errors in bits, at π2's shape

At `N = 2^24` positions, at most `128` ports (`Σ_j d_j ≤ 4`: the four four-limb ports), rows of `2^r ≤ 16`, `|F| = 2^192`
and the candidate lists of `W` and `Q` (leanPCS's sharp lists `L_W = 825`, `L_Q = 277`; the previous PCS's
`9,952`, `3,564`), ListChainU's factors times `piop7`'s errors are, as `Q/ε` at `Q = 2^64` before the `2^-64`:

| round | leanPCS lists | previous PCS lists |
|---|---|---|
| copy argument `(α, γ)`, `(2N + 2 nP − 1 + Σ d_j)/|F|` over `L_W` | 157 | 153 |
| `t`, `(4N + 1)/|F|` over `L_W L_Q` | **148** | 140 |
| `ρ`, `2^r/|F|` over `L_W L_Q` | 170 | 162 |

(the doc's table, `rlcvp.md` §3: 157.3, 148.2, 170.3).
-/

set_option linter.unusedSectionVars false

namespace RecPiop

open Finset
open scoped ENNReal

variable {F : Type} [Field F] [CharP F 2] [DecidableEq F] [Fintype F]

/-- **The copy argument `(α, γ)`, over `W`'s list: `(2N + 2 nP − 1 + Σ d_j)/|F|`.** -/
theorem bits_copy7 (G : Circuit F) (hN : G.logN = 24) (d : ℕ → ℕ) (LW k : ℕ) (hnP : G.nP ≤ 128)
    (hd : ∑ j ∈ range G.nP, d j ≤ 4) (hF : Fintype.card F = 2 ^ 192)
    (hk : LW * (2 * 2 ^ 24 + 2 * 128 + 4) * 2 ^ k ≤ 2 ^ 192) :
    (LW : ℝ≥0∞) * err7 G d 0 ≤ 1 / 2 ^ k := by
  unfold err7
  rw [ite_eq_left rfl, hF, N_of_logN hN]
  refine mul_div_le_inv_pow (by positivity) (le_trans ?_ hk)
  refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)
  omega

/-- **`I` at `t`, over `W`'s and `Q`'s lists: `(4N + 1)/|F|`.** -/
theorem bits_t7 (G : Circuit F) (hN : G.logN = 24) (d : ℕ → ℕ) (L k : ℕ) (hF : Fintype.card F = 2 ^ 192)
    (hk : L * (4 * 2 ^ 24 + 1) * 2 ^ k ≤ 2 ^ 192) : (L : ℝ≥0∞) * err7 G d 1 ≤ 1 / 2 ^ k := by
  unfold err7
  rw [ite_eq_right (by decide : (1 : ℕ) ≠ 0), ite_eq_left rfl, hF, N_of_logN hN]
  exact mul_div_le_inv_pow (by positivity) hk

/-- **`W`'s fold and the setup's pair at `ρ`: `2^r/|F|`**, `r ≤ 4`. -/
theorem bits_rho7 (G : Circuit F) (hW : G.logW ≤ 4) (d : ℕ → ℕ) (L k : ℕ) (hF : Fintype.card F = 2 ^ 192)
    (hk : L * 16 * 2 ^ k ≤ 2 ^ 192) : (L : ℝ≥0∞) * err7 G d 2 ≤ 1 / 2 ^ k := by
  unfold err7
  rw [ite_eq_right (by decide : (2 : ℕ) ≠ 0), ite_eq_right (by decide : (2 : ℕ) ≠ 1), hF]
  refine mul_div_le_inv_pow (by positivity) (le_trans ?_ hk)
  refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)
  calc 2 ^ G.logW ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hW
    _ = 16 := by norm_num

theorem copy7_leanpcs (G : Circuit F) (hN : G.logN = 24) (d : ℕ → ℕ) (hnP : G.nP ≤ 128)
    (hd : ∑ j ∈ range G.nP, d j ≤ 4) (hF : Fintype.card F = 2 ^ 192) :
    (825 : ℝ≥0∞) * err7 G d 0 ≤ 1 / 2 ^ 157 :=
  bits_copy7 G hN d 825 157 hnP hd hF (by norm_num)

theorem t7_leanpcs (G : Circuit F) (hN : G.logN = 24) (d : ℕ → ℕ) (hF : Fintype.card F = 2 ^ 192) :
    ((825 * 277 : ℕ) : ℝ≥0∞) * err7 G d 1 ≤ 1 / 2 ^ 148 :=
  bits_t7 G hN d _ 148 hF (by norm_num)

theorem rho7_leanpcs (G : Circuit F) (hW : G.logW ≤ 4) (d : ℕ → ℕ) (hF : Fintype.card F = 2 ^ 192) :
    ((825 * 277 : ℕ) : ℝ≥0∞) * err7 G d 2 ≤ 1 / 2 ^ 170 :=
  bits_rho7 G hW d _ 170 hF (by norm_num)

theorem copy7_prev (G : Circuit F) (hN : G.logN = 24) (d : ℕ → ℕ) (hnP : G.nP ≤ 128)
    (hd : ∑ j ∈ range G.nP, d j ≤ 4) (hF : Fintype.card F = 2 ^ 192) :
    (9952 : ℝ≥0∞) * err7 G d 0 ≤ 1 / 2 ^ 153 :=
  bits_copy7 G hN d 9952 153 hnP hd hF (by norm_num)

theorem t7_prev (G : Circuit F) (hN : G.logN = 24) (d : ℕ → ℕ) (hF : Fintype.card F = 2 ^ 192) :
    ((9952 * 3564 : ℕ) : ℝ≥0∞) * err7 G d 1 ≤ 1 / 2 ^ 140 :=
  bits_t7 G hN d _ 140 hF (by norm_num)

theorem rho7_prev (G : Circuit F) (hW : G.logW ≤ 4) (d : ℕ → ℕ) (hF : Fintype.card F = 2 ^ 192) :
    ((9952 * 3564 : ℕ) : ℝ≥0∞) * err7 G d 2 ≤ 1 / 2 ^ 162 :=
  bits_rho7 G hW d _ 162 hF (by norm_num)

/-! ## The axioms -/

/-- info: 'RecPiop.Circuit.lcOK_of_iPoly7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Circuit.lcOK_of_iPoly7

/-- info: 'RecPiop.Circuit.card_lcOK_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Circuit.card_lcOK_le

/-- info: 'RecPiop.piop7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms piop7

/-- info: 'RecPiop.t7_leanpcs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms t7_leanpcs

end RecPiop
