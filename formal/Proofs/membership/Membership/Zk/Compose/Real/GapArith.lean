-- New here: the deployed prover's step's error from its reports' bounds, in closed form.
module

public import Membership.Zk.Compose.Real.FlagsStops
public import Membership.Zk.Compose.Real.FlagsW1T1Sn
public import Membership.Zk.Compose.Real.BadAt

/-!
# The deployed prover's step in closed form

The deployed prover's reports are bounded by the second report's union (`atError`, `BadAt.lean`) and by the masked
prover's five flags in the random-oracle model, each with the transfer's `(N + 2^90)² / 2^508`: `gapSum N`, the sum
the assembly of `DeployedBad` reaches. **`gapSum_le`**: it is within `gapError N`
(`168 / 2^128 + (N + 2^35) / 2^167 + (N + 2^90)² / 2^398`): the honest prover's own degenerate challenges a proof,
`2^-168` a call (`α ∈ alphaBad`, `t = 1` by the union), and squares.

* `lazyError_le_layout`: a membership layout's Merkle-lazy error within `layoutError`;
* `commitBoundF_t_le`: `T`'s commitment of two attempts, a chain challenge after it, in closed form for every `N`.
-/

@[expose] public section

open Security

namespace Membership.Zk.Compose

open LeanPcs LeanPcs.Zk.Masked Spec.Membership
open LeanPcs.Zk (attemptBound attemptBound_le_sharp attemptErrorSharp m2Error natCast_div_two_pow refuseError)
open Membership.Zk.W (wZkLayout)
open Membership.Zk.T (tZkLayout)
open scoped ENNReal

/-! ## The terms -/

/-- **A membership layout's Merkle-lazy error** is within `layoutError`. -/
theorem lazyError_le_layout {L : ZkLayout} (h : MembershipErrors L) (Q : Nat) :
    (lazyError L Q : ℝ) ≤ 1 / 2 ^ 154 + ((Q : ℝ) + 2 ^ 35) / 2 ^ 189 := by
  have h1 := steps_le h Q
  have h2 := wordsError_nonneg (L := L) Q
  have h3 : (0 : ℚ) ≤ refuseError Q := by unfold refuseError; positivity
  have h4 : (lazyError L Q : ℚ) ≤ layoutError Q := by linarith
  have h5 : ((lazyError L Q : ℚ) : ℝ) ≤ ((layoutError Q : ℚ) : ℝ) := by exact_mod_cast h4
  refine h5.trans (le_of_eq ?_)
  unfold layoutError
  push_cast
  ring

theorem lazyError_w_le (Q : Nat) : (lazyError wZkLayout Q : ℝ) ≤ 1 / 2 ^ 154 + ((Q : ℝ) + 2 ^ 35) / 2 ^ 189 :=
  lazyError_le_layout Membership.Zk.W.w_layoutReq.2.2.2.2 Q

theorem lazyError_t_le (Q : Nat) : (lazyError tZkLayout Q : ℝ) ≤ 1 / 2 ^ 154 + ((Q : ℝ) + 2 ^ 35) / 2 ^ 189 :=
  lazyError_le_layout Membership.Zk.T.t_layoutReq.2.2.2.2 Q

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 2000 in
/-- **`refusalErrorZk` in closed form.** -/
theorem refusalErrorZk_le (Q : Nat) :
    (refusalErrorZk Q : ℝ) ≤ 38 / 2 ^ 128 + 1 / 2 ^ 150 + (Q : ℝ) / 2 ^ 189 + ((Q : ℝ) + 2 ^ 90) ^ 2 / 2 ^ 1599 := by
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have e : (refusalErrorZk Q : ℝ) = (32 / 2 ^ 128 + ((Q : ℝ) + 2 ^ 40) / 2 ^ 200) + 6 / 2 ^ 128 +
      (((Q : ℝ) + 2 ^ 34) / 2 ^ 191 + ((Q : ℝ) + 2 ^ 36) / 2 ^ 309) + 1 / 2 ^ 200 + 1 / 2 ^ 200 +
      ((Q : ℝ) + 2 ^ 82) ^ 2 / 2 ^ 1600 := by
    unfold refusalErrorZk srcNodupError m2Error
    push_cast
    ring
  rw [e]
  have hsq : ((Q : ℝ) + 2 ^ 82) ^ 2 ≤ ((Q : ℝ) + 2 ^ 90) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hsq' : ((Q : ℝ) + 2 ^ 82) ^ 2 / 2 ^ 1600 ≤ ((Q : ℝ) + 2 ^ 90) ^ 2 / 2 ^ 1599 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ((Q : ℝ) + 2 ^ 90)]
  have hlin : ((Q : ℝ) + 2 ^ 40) / 2 ^ 200 + (((Q : ℝ) + 2 ^ 34) / 2 ^ 191 + ((Q : ℝ) + 2 ^ 36) / 2 ^ 309) +
      1 / 2 ^ 200 + 1 / 2 ^ 200 ≤ 1 / 2 ^ 150 + (Q : ℝ) / 2 ^ 189 := by
    have : ((Q : ℝ) + 2 ^ 40) / 2 ^ 200 + (((Q : ℝ) + 2 ^ 34) / 2 ^ 191 + ((Q : ℝ) + 2 ^ 36) / 2 ^ 309) +
        1 / 2 ^ 200 + 1 / 2 ^ 200 =
        (Q : ℝ) * (1 / 2 ^ 200 + 1 / 2 ^ 191 + 1 / 2 ^ 309) +
          (2 ^ 40 / 2 ^ 200 + 2 ^ 34 / 2 ^ 191 + 2 ^ 36 / 2 ^ 309 + 2 / 2 ^ 200) := by ring
    rw [this]
    have h1 : (Q : ℝ) * (1 / 2 ^ 200 + 1 / 2 ^ 191 + 1 / 2 ^ 309) ≤ (Q : ℝ) / 2 ^ 189 := by
      rw [div_eq_mul_one_div (Q : ℝ)]
      exact mul_le_mul_of_nonneg_left (by norm_num) hQ
    have h2 : (2 : ℝ) ^ 40 / 2 ^ 200 + 2 ^ 34 / 2 ^ 191 + 2 ^ 36 / 2 ^ 309 + 2 / 2 ^ 200 ≤ 1 / 2 ^ 150 := by
      norm_num
    linarith
  linarith

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 700 in
/-- **`T`'s commitment of two attempts, then a chain challenge, in closed form** for every `N`: the out-of-domain
coordinates `28 / 2^128`, the freshness terms, and the second attempt's product. -/
theorem commitBoundF_t_le (N : Nat) :
    commitBoundF tDataVars (tDataVars - 4 + Spec.Frame.logInvRate) N ≤
      ENNReal.ofReal (29 / 2 ^ 128 + (N : ℝ) / 2 ^ 300 + (N : ℝ) ^ 2 / 2 ^ 600) := by
  have hh : tDataVars - 4 + Spec.Frame.logInvRate = 23 := rfl
  have hn : tDataVars = 26 := rfl
  rw [hh, hn]
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  -- the freshness terms beyond `attemptBound`, in `ℝ`
  set D : ℕ → ℝ := fun M ↦ ((3 * M + 2 * 2 ^ 23 + 2 : ℕ) : ℝ) / 2 ^ 320 + 1 / 2 ^ 192 with hD
  have e : ∀ M, attemptBoundF 26 23 M = attemptBound 26 23 M + ENNReal.ofReal (D M) := by
    intro M
    have c1 : (1 : ℝ≥0∞) / 2 ^ 192 = ENNReal.ofReal (1 / 2 ^ 192) := by simp
    rw [hD]
    dsimp only
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ← natCast_div_two_pow, ← c1]
    unfold attemptBoundF attemptBound
    ring
  have a : ∀ M, attemptBound 26 23 M ≤ ENNReal.ofReal (attemptErrorSharp 26 M) := fun _ ↦
    attemptBound_le_sharp (by norm_num) (by norm_num)
  have s0 : ∀ M, 0 ≤ attemptErrorSharp 26 M := fun M ↦ by unfold attemptErrorSharp; positivity
  have d0 : ∀ M : ℕ, (0 : ℝ) ≤ D M := fun M ↦ by rw [hD]; positivity
  unfold commitBoundF
  rw [e, e]
  set N' := N + 2 ^ 32
  calc attemptBound 26 23 N + ENNReal.ofReal (D N) +
        attemptBound 26 23 N * (attemptBound 26 23 N' + ENNReal.ofReal (D N') + attemptBound 26 23 N')
      ≤ ENNReal.ofReal (attemptErrorSharp 26 N) + ENNReal.ofReal (D N) +
          ENNReal.ofReal (attemptErrorSharp 26 N) * (ENNReal.ofReal (attemptErrorSharp 26 N') +
            ENNReal.ofReal (D N') + ENNReal.ofReal (attemptErrorSharp 26 N')) := by
        gcongr <;> exact a _
    _ = ENNReal.ofReal (attemptErrorSharp 26 N + D N +
          attemptErrorSharp 26 N * (attemptErrorSharp 26 N' + D N' + attemptErrorSharp 26 N')) := by
        rw [← ENNReal.ofReal_add (s0 _) (d0 _), ← ENNReal.ofReal_add (s0 _) (d0 _),
          ← ENNReal.ofReal_add (add_nonneg (s0 _) (d0 _)) (s0 _),
          ← ENNReal.ofReal_mul (s0 _), ← ENNReal.ofReal_add (add_nonneg (s0 _) (d0 _))
            (mul_nonneg (s0 _) (add_nonneg (add_nonneg (s0 _) (d0 _)) (s0 _)))]
    _ ≤ ENNReal.ofReal (29 / 2 ^ 128 + (N : ℝ) / 2 ^ 300 + (N : ℝ) ^ 2 / 2 ^ 600) := by
        refine ENNReal.ofReal_le_ofReal ?_
        unfold attemptErrorSharp
        simp only [N', hD]
        push_cast
        set u : ℝ := (N : ℝ)
        have hA : ((26 : ℝ) + 2) / 2 ^ 128 + (94 * u + 2 ^ 37) / 2 ^ 320 ≤ 29 / 2 ^ 128 + 94 * u / 2 ^ 320 := by
          have : (2 : ℝ) ^ 37 / 2 ^ 320 ≤ 1 / 2 ^ 128 := by norm_num
          have e2 : ((26 : ℝ) + 2) / 2 ^ 128 + (94 * u + 2 ^ 37) / 2 ^ 320 =
              28 / 2 ^ 128 + 94 * u / 2 ^ 320 + 2 ^ 37 / 2 ^ 320 := by ring
          rw [e2]
          linarith
        have hB : ((26 : ℝ) + 2) / 2 ^ 128 + (94 * (u + 2 ^ 32) + 2 ^ 37) / 2 ^ 320 +
            ((3 * (u + 2 ^ 32) + 2 * 2 ^ 23 + 2) / 2 ^ 320 + 1 / 2 ^ 192) +
            (((26 : ℝ) + 2) / 2 ^ 128 + (94 * (u + 2 ^ 32) + 2 ^ 37) / 2 ^ 320) ≤
              57 / 2 ^ 128 + 191 * u / 2 ^ 320 := by
          have e2 : ((26 : ℝ) + 2) / 2 ^ 128 + (94 * (u + 2 ^ 32) + 2 ^ 37) / 2 ^ 320 +
              ((3 * (u + 2 ^ 32) + 2 * 2 ^ 23 + 2) / 2 ^ 320 + 1 / 2 ^ 192) +
              (((26 : ℝ) + 2) / 2 ^ 128 + (94 * (u + 2 ^ 32) + 2 ^ 37) / 2 ^ 320) =
              56 / 2 ^ 128 + 191 * u / 2 ^ 320 +
                ((191 * 2 ^ 32 + 2 ^ 38 + 2 * 2 ^ 23 + 2) / 2 ^ 320 + 1 / 2 ^ 192) := by
            ring
          rw [e2]
          have : ((191 : ℝ) * 2 ^ 32 + 2 ^ 38 + 2 * 2 ^ 23 + 2) / 2 ^ 320 + 1 / 2 ^ 192 ≤ 1 / 2 ^ 128 := by norm_num
          linarith
        have hP := mul_le_mul hA hB (by positivity) (by positivity)
        have eP : (29 / 2 ^ 128 + 94 * u / 2 ^ 320) * (57 / 2 ^ 128 + 191 * u / 2 ^ 320) =
            29 * 57 / 2 ^ 256 + (29 * 191 + 94 * 57) * u / 2 ^ 448 + 94 * 191 * u ^ 2 / 2 ^ 640 := by ring
        rw [eP] at hP
        have hC : (3 * u + 2 * 2 ^ 23 + 2) / 2 ^ 320 + 1 / 2 ^ 192 ≤ 1 / 2 ^ 191 + u / 2 ^ 318 := by
          have e3 : (3 * u + 2 * 2 ^ 23 + 2) / 2 ^ 320 + 1 / 2 ^ 192 =
              3 * u / 2 ^ 320 + ((2 * 2 ^ 23 + 2) / 2 ^ 320 + 1 / 2 ^ 192) := by ring
          rw [e3]
          have h1 : ((2 : ℝ) * 2 ^ 23 + 2) / 2 ^ 320 + 1 / 2 ^ 192 ≤ 1 / 2 ^ 191 := by norm_num
          have h2 : 3 * u / 2 ^ 320 ≤ u / 2 ^ 318 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          linarith
        have hu1 : (29 * 191 + 94 * 57) * u / 2 ^ 448 ≤ u / 2 ^ 301 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have hu2 : 94 * 191 * u ^ 2 / 2 ^ 640 ≤ u ^ 2 / 2 ^ 600 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_nonneg u]
        have hu3 : 94 * u / 2 ^ 320 + u / 2 ^ 318 + u / 2 ^ 301 ≤ u / 2 ^ 300 := by
          rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity),
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have hfin : (28 : ℝ) / 2 ^ 128 + 2 ^ 37 / 2 ^ 320 + 1 / 2 ^ 191 + 29 * 57 / 2 ^ 256 ≤ 29 / 2 ^ 128 := by
          norm_num
        have e4 : ((26 : ℝ) + 2) / 2 ^ 128 + (94 * u + 2 ^ 37) / 2 ^ 320 =
            28 / 2 ^ 128 + 94 * u / 2 ^ 320 + 2 ^ 37 / 2 ^ 320 := by ring
        linarith [hP, hC, hu1, hu2, hu3, hfin, e4]

/-! ## The sum -/

/-- **The reports' bounds**, as the assembly of `DeployedBad` reaches them at `N` calls of the first phase and the
decision: the second report's union, the five flags' bounds in the random-oracle model, and five transfers. -/
noncomputable def gapSum (N : Nat) : ℝ≥0∞ :=
  ENNReal.ofReal (atError N) +
    (ENNReal.ofReal (attemptErrorSharp wDataVars (N + indexCommitCalls)) +
      ENNReal.ofReal (lazyError wZkLayout (N + indexCommitCalls))) +
    (ENNReal.ofReal (attemptErrorSharp tDataVars (tCutCalls N)) + ENNReal.ofReal (lazyError tZkLayout (tCutCalls N))) +
    (commitBoundF tDataVars (tDataVars - 4 + Spec.Frame.logInvRate) (tCutCalls N) +
      (((tCutCalls N + 2 ^ 33 + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512 + ((2 ^ 67 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 192)) +
        ENNReal.ofReal (lazyError tZkLayout (tCutCalls N + 2))) +
    ENNReal.ofReal ((refusalErrorZk (N + envCalls) : ℝ) + (lazyError wZkLayout (N + envCalls) : ℝ)) +
    ENNReal.ofReal ((refusalErrorZk (N + envCalls) : ℝ) + 2 / 2 ^ 192 + (lazyError tZkLayout (N + envCalls) : ℝ)) +
    5 * (((N + 2 ^ 90 : ℕ) ^ 2 : ℝ≥0∞) / 2 ^ 508)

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
  have sz : ∀ n M, (0 : ℝ) ≤ attemptErrorSharp n M := fun n M ↦ by unfold attemptErrorSharp; positivity
  have c6 := commitBoundF_t_le (tCutCalls N)
  have c7 : ((2 ^ 67 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 192) = ENNReal.ofReal (2 ^ 67 / 2 ^ 192) := by
    rw [mul_one_div, natCast_div_two_pow]
    norm_num
  have c8 : ((tCutCalls N + 2 ^ 33 + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512 =
      ENNReal.ofReal (((tCutCalls N + 2 ^ 33 + 1 : ℕ) : ℝ) / 2 ^ 512) := natCast_div_two_pow _ _
  have c11 : 5 * (((N + 2 ^ 90 : ℕ) ^ 2 : ℝ≥0∞) / 2 ^ 508) = ENNReal.ofReal (5 * ((u + 2 ^ 90) ^ 2 / 2 ^ 508)) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ← Nat.cast_pow, natCast_div_two_pow]
    push_cast
    rw [hu_def]
    norm_num
  unfold gapSum
  rw [c7, c8, c11]
  -- the terms' nonnegativity, which `positivity` reads below
  have l3' := lw (N + indexCommitCalls)
  have l5' := lt (tCutCalls N)
  have l8' := lt (tCutCalls N + 2)
  have l9' := lw (N + envCalls)
  have l10' := lt (N + envCalls)
  have r9' := rz (N + envCalls)
  have s2 := sz wDataVars (N + indexCommitCalls)
  have s4 := sz tDataVars (tCutCalls N)
  refine (add_le_ofReal (add_le_ofReal (add_le_ofReal (add_le_ofReal (add_le_ofReal (add_le_ofReal le_rfl
    (add_le_ofReal le_rfl le_rfl ?_ ?_) ?_ ?_) (add_le_ofReal le_rfl le_rfl ?_ ?_) ?_ ?_)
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
    have e2 : attemptErrorSharp wDataVars (N + indexCommitCalls) =
        26 / 2 ^ 128 + (94 * (u + (5 * 2 ^ 19 + 24)) + 2 ^ 37) / 2 ^ 320 := by
      unfold attemptErrorSharp indexCommitCalls wDataVars logRows
      push_cast
      ring
    have e4 : attemptErrorSharp tDataVars (tCutCalls N) =
        28 / 2 ^ 128 + (94 * (tCutCalls N : ℝ) + 2 ^ 37) / 2 ^ 320 := by
      unfold attemptErrorSharp tDataVars logRows
      push_cast
      ring
    have l3 := lazyError_w_le (N + indexCommitCalls)
    have l5 := lazyError_t_le (tCutCalls N)
    have l8 := lazyError_t_le (tCutCalls N + 2)
    have l9 := lazyError_w_le (N + envCalls)
    have l10 := lazyError_t_le (N + envCalls)
    have r9 := refusalErrorZk_le (N + envCalls)
    have hE : ((N + envCalls : ℕ) : ℝ) = u + 2 ^ 33 := by unfold envCalls; push_cast; ring
    have hI : ((N + indexCommitCalls : ℕ) : ℝ) = u + (5 * 2 ^ 19 + 24) := by unfold indexCommitCalls; push_cast; ring
    have hT2 : ((tCutCalls N + 2 : ℕ) : ℝ) = (tCutCalls N : ℝ) + 2 := by push_cast; ring
    rw [hE] at l9 l10 r9
    rw [hI] at l3
    rw [hT2] at l8
    rw [e1, e2, e4]
    unfold gapError
    push_cast
    -- the squares
    have q1 : (u + 2 ^ 33) ^ 2 ≤ 4 * (u + 2 ^ 90) ^ 2 := sq_shift_le hu (by norm_num) (by norm_num)
    have q2 : (u + 2 ^ 33 + 2 ^ 90) ^ 2 ≤ 4 * (u + 2 ^ 90) ^ 2 := by
      have := sq_shift_le hu (c := 2 ^ 33 + 2 ^ 90) (by norm_num) (by norm_num)
      rwa [← add_assoc] at this
    have q3 : (tCutCalls N : ℝ) ^ 2 ≤ 4 * (u + 2 ^ 90) ^ 2 := by
      have h := sq_shift_le hu (c := 2 ^ 25) (by norm_num) (by norm_num)
      have : (tCutCalls N : ℝ) ^ 2 ≤ (u + 2 ^ 25) ^ 2 := pow_le_pow_left₀ hT0 hT 2
      linarith
    have hsq : 0 ≤ (u + 2 ^ 90) ^ 2 := sq_nonneg _
    -- the capacity collision of `s`'s call
    have hcap : ((tCutCalls N : ℝ) + 2 ^ 33 + 1) / 2 ^ 512 ≤ (u + 2 ^ 35) / 2 ^ 480 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hT, hu]
    linarith [q1, q2, q3, hsq, l3, l5, l8, l9, l10, r9, hT, hu, hcap]
  all_goals positivity

end Membership.Zk.Compose

end
