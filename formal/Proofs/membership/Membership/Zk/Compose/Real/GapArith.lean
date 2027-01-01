-- New here: the deployed prover's step's error from its reports' bounds, in closed form.
module

public import Membership.Zk.Compose.Real.FlagsStops
public import Membership.Zk.Compose.Real.FlagsSn
public import Membership.Zk.Compose.Real.BadAt

/-!
# The deployed prover's step in closed form

The deployed prover's reports are bounded by the second report's union (`atError`, `BadAt.lean`) and by the masked
prover's three flags in the random-oracle model, each with the transfer's `(N + 2^90)² / 2^508`: `gapSum N`, the sum
the assembly of `DeployedBad` reaches. **`gapSum_le`**: it is within `gapError N`
(`21 / 2^128 + (N + 2^35) / 2^167 + (N + 2^90)² / 2^398`): the honest prover's own degenerate challenges a proof
(the stopped openings' refusals, `2 · 6 / 2^128`, and `s ∈ sNear`, `2^67 / 2^192`), `2^-167` a call (`α ∈ alphaBad`,
`t = 1` by the union), and squares.

* `lazyError_le_layout`: a membership layout's Merkle-lazy error within `layoutError`;
* `refusalErrorZk_le`: leanPCS's refusals in closed form.
-/

open LeanPCS

@[expose] public section

open Security

namespace Membership.Zk.Compose

open LeanPcs LeanPcs.Zk.Masked Spec.Membership
open LeanPcs.Zk (m2Error natCast_div_two_pow)
open Membership.Zk.W (wZkLayout)
open Membership.Zk.T (tZkLayout)
open scoped ENNReal

/-! ## The terms -/

/-- **A membership layout's Merkle-lazy error** is within `layoutError`. -/
theorem lazyError_le_layout {L : ZkLayout} (h : MembershipErrors L) (Q : Nat) :
    (lazyError L Q : ℝ) ≤ 1 / 2 ^ 187 + ((Q : ℝ) + 2 ^ 35) / 2 ^ 189 := by
  have h1 := steps_le h Q
  have h2 := wordsError_nonneg (L := L) Q
  have h4 : (lazyError L Q : ℚ) ≤ layoutError Q := by linarith
  have h5 : ((lazyError L Q : ℚ) : ℝ) ≤ ((layoutError Q : ℚ) : ℝ) := by exact_mod_cast h4
  refine h5.trans (le_of_eq ?_)
  unfold layoutError
  push_cast
  ring

theorem lazyError_w_le (Q : Nat) : (lazyError wZkLayout Q : ℝ) ≤ 1 / 2 ^ 187 + ((Q : ℝ) + 2 ^ 35) / 2 ^ 189 :=
  lazyError_le_layout Membership.Zk.W.w_layoutReq.2.2.2.2 Q

theorem lazyError_t_le (Q : Nat) : (lazyError tZkLayout Q : ℝ) ≤ 1 / 2 ^ 187 + ((Q : ℝ) + 2 ^ 35) / 2 ^ 189 :=
  lazyError_le_layout Membership.Zk.T.t_layoutReq.2.2.2.2 Q

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 400 in
/-- **`refusalErrorZk` in closed form.** -/
theorem refusalErrorZk_le (Q : Nat) :
    (refusalErrorZk Q : ℝ) ≤ 6 / 2 ^ 128 + 1 / 2 ^ 150 + (Q : ℝ) / 2 ^ 189 := by
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  unfold refusalErrorZk m2Error
  push_cast
  have h1 : (Q : ℝ) / 2 ^ 191 + (Q : ℝ) / 2 ^ 309 ≤ (Q : ℝ) / 2 ^ 189 := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have e : ((Q : ℝ) + 2 ^ 34) / 2 ^ 191 + ((Q : ℝ) + 2 ^ 36) / 2 ^ 309 =
      ((Q : ℝ) / 2 ^ 191 + (Q : ℝ) / 2 ^ 309) + (2 ^ 34 / 2 ^ 191 + 2 ^ 36 / 2 ^ 309) := by ring
  have h2 : (2 : ℝ) ^ 34 / 2 ^ 191 + 2 ^ 36 / 2 ^ 309 + 1 / 2 ^ 200 + 1 / 2 ^ 200 ≤ 1 / 2 ^ 150 := by norm_num
  linarith

/-! ## The sum -/

/-- **The reports' bounds**, as the assembly of `DeployedBad` reaches them at `N` calls of the first phase and the
decision: the second report's union, the three flags' bounds in the random-oracle model, and three transfers. -/
noncomputable def gapSum (N : Nat) : ℝ≥0∞ :=
  ENNReal.ofReal (atError N) +
    (commitBoundF (tDataVars - 4 + Spec.Frame.logInvRate) (tCutCalls N) +
      (((tCutCalls N + 2 ^ 33 + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512 + ((2 ^ 67 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 192)) +
        ENNReal.ofReal (lazyError tZkLayout (tCutCalls N + 2))) +
    ENNReal.ofReal ((refusalErrorZk (N + envCalls) : ℝ) + (lazyError wZkLayout (N + envCalls) : ℝ)) +
    ENNReal.ofReal ((refusalErrorZk (N + envCalls) : ℝ) + (lazyError tZkLayout (N + envCalls) : ℝ)) +
    3 * (((N + 2 ^ 90 : ℕ) ^ 2 : ℝ≥0∞) / 2 ^ 508)

/-- Two bounds by `ofReal`s of nonnegative reals add up. -/
theorem add_le_ofReal {A B : ℝ≥0∞} {a b : ℝ} (hA : A ≤ ENNReal.ofReal a) (hB : B ≤ ENNReal.ofReal b) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : A + B ≤ ENNReal.ofReal (a + b) :=
  (add_le_add hA hB).trans (ENNReal.ofReal_add ha hb).symm.le

theorem tCutCalls_le (N : Nat) : (tCutCalls N : ℝ) ≤ (N : ℝ) + 2 ^ 25 := by
  have : tCutCalls N ≤ N + 2 ^ 25 := by
    unfold tCutCalls indexCommitCalls wCommitCallsD labelBlocks
    omega
  exact_mod_cast this

/-- A square of a shifted count within the bound's square. -/
theorem sq_shift_le {u c : ℝ} (hu : 0 ≤ u) (hc0 : 0 ≤ c) (hc : c ≤ 2 ^ 91) : (u + c) ^ 2 ≤ 4 * (u + 2 ^ 90) ^ 2 := by
  have h1 : u + c ≤ 2 * (u + 2 ^ 90) := by linarith
  have h2 : 0 ≤ u + c := by linarith
  nlinarith [mul_le_mul h1 h1 h2 (by linarith)]

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 2000 in
/-- **The reports' bounds sum to at most `gapError`.** -/
theorem gapSum_le (N : Nat) : gapSum N ≤ ENNReal.ofReal (gapError N) := by
  set u : ℝ := (N : ℝ) with hu_def
  have hu : 0 ≤ u := Nat.cast_nonneg N
  have hT := tCutCalls_le N
  have hT0 : (0 : ℝ) ≤ tCutCalls N := Nat.cast_nonneg _
  have lz : ∀ {L : ZkLayout}, MembershipErrors L → ∀ Q : Nat, (0 : ℝ) ≤ (lazyError L Q : ℝ) := fun _ Q ↦ by
    exact_mod_cast lazyError_nonneg Q
  have lw := lz Membership.Zk.W.w_layoutReq.2.2.2.2
  have lt := lz Membership.Zk.T.t_layoutReq.2.2.2.2
  have rz : ∀ Q : Nat, (0 : ℝ) ≤ (refusalErrorZk Q : ℝ) := fun Q ↦ by exact_mod_cast refusalErrorZk_nonneg Q
  have az : (0 : ℝ) ≤ (atError N : ℝ) := by unfold atError; positivity
  have c6 := commitBoundF_le (h := tDataVars - 4 + Spec.Frame.logInvRate) (.inr rfl) (tCutCalls N)
  have c7 : ((2 ^ 67 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 192) = ENNReal.ofReal (2 ^ 67 / 2 ^ 192) := by
    rw [mul_one_div, natCast_div_two_pow]
    norm_num
  have c8 : ((tCutCalls N + 2 ^ 33 + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512 =
      ENNReal.ofReal (((tCutCalls N + 2 ^ 33 + 1 : ℕ) : ℝ) / 2 ^ 512) := natCast_div_two_pow _ _
  have c11 : 3 * (((N + 2 ^ 90 : ℕ) ^ 2 : ℝ≥0∞) / 2 ^ 508) = ENNReal.ofReal (3 * ((u + 2 ^ 90) ^ 2 / 2 ^ 508)) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ← Nat.cast_pow, natCast_div_two_pow]
    push_cast
    rw [hu_def]
    norm_num
  unfold gapSum
  rw [c7, c8, c11]
  -- the terms' nonnegativity, which `positivity` reads below
  have l8' := lt (tCutCalls N + 2)
  have l9' := lw (N + envCalls)
  have l10' := lt (N + envCalls)
  have r9' := rz (N + envCalls)
  refine (add_le_ofReal (add_le_ofReal (add_le_ofReal (add_le_ofReal le_rfl
    (add_le_ofReal (add_le_ofReal c6 (add_le_ofReal le_rfl le_rfl ?_ ?_) ?_ ?_) le_rfl ?_ ?_) ?_ ?_) le_rfl ?_ ?_)
    le_rfl ?_ ?_) le_rfl ?_ ?_).trans
    ?main
  case main =>
    refine ENNReal.ofReal_le_ofReal ?_
    -- the closed forms
    have e1 : (atError N : ℝ) = (u + 2 ^ 33) * (2 ^ 24 + 7) / 2 ^ 192 + (u + 2 ^ 33) ^ 2 / 2 ^ 505 := by
      unfold atError Security.Membership.proofCalls
      push_cast
      ring
    have l8 := lazyError_t_le (tCutCalls N + 2)
    have l9 := lazyError_w_le (N + envCalls)
    have l10 := lazyError_t_le (N + envCalls)
    have r9 := refusalErrorZk_le (N + envCalls)
    have hE : ((N + envCalls : ℕ) : ℝ) = u + 2 ^ 33 := by unfold envCalls; push_cast; ring
    have hT2 : ((tCutCalls N + 2 : ℕ) : ℝ) = (tCutCalls N : ℝ) + 2 := by push_cast; ring
    rw [hE] at l9 l10 r9
    rw [hT2] at l8
    rw [e1]
    unfold gapError
    push_cast
    -- the squares
    have q1 : (u + 2 ^ 33) ^ 2 ≤ 4 * (u + 2 ^ 90) ^ 2 := sq_shift_le hu (by norm_num) (by norm_num)
    have hsq : 0 ≤ (u + 2 ^ 90) ^ 2 := sq_nonneg _
    -- the capacity collision of `s`'s call
    have hcap : ((tCutCalls N : ℝ) + 2 ^ 33 + 1) / 2 ^ 512 ≤ (u + 2 ^ 35) / 2 ^ 480 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hT, hu]
    linarith [q1, hsq, l8, l9, l10, r9, hT, hu, hcap]
  all_goals positivity

end Membership.Zk.Compose

end
