-- New here: membership's simulation-extractability.
module

public import Membership.Se.Main

/-!
# Membership v5e's simulation-extractability

**`simExtractable_holds`**: `Security.Membership.SimExtractable` for knowledge soundness's extractor
(`Soundness.membershipExtractor`) and membership's simulator (`simulator`). An adversary of at most `Q` calls and `k`
requests for simulated proofs wins with probability at most what its reduction (`reduction`) breaks knowledge
soundness in the simulator's world with (`se_le_ideal`), at most `ksBound (Q + c) + (Q + c + 2^22)² / 2^508` for its
`Q + c` calls (`idealExperiment_le`), `c` the setup's `5 · 2^19 + 24` when `k ≥ 1`, none when `k = 0` (no proof
asked, no setup run again): within `seBound k Q`.
-/

@[expose] public section

open Security

namespace Membership.Se

open Security.Membership (SeQuery seBound ksBound proofCalls)

/-- Fewer queries allowed. -/
theorem allQueries_mono {Q : Type} {A : Q → Type} {α : Type} {G G' : Q → Prop} (h : ∀ q, G q → G' q) :
    ∀ {c : Rpm.Free Q A α}, c.AllQueries G → c.AllQueries G'
  | .pure _, _ => trivial
  | .query q _, hc => ⟨h q hc.1, fun r ↦ allQueries_mono h (hc.2 r)⟩

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
/-- More calls, a larger knowledge-soundness bound. -/
theorem ksBound_mono {Q Q' : Nat} (h : Q ≤ Q') : ksBound Q ≤ ksBound Q' := by
  have hg : ((Security.Membership.gameCalls Q : ℕ) : ℚ) ≤ (Security.Membership.gameCalls Q' : ℕ) := by
    have : Security.Membership.gameCalls Q ≤ Security.Membership.gameCalls Q' := by
      unfold Security.Membership.gameCalls; omega
    exact_mod_cast this
  have e1 := PcsUse.extractionBound_mono
    (show Security.Membership.setupCalls + Q + (2 ^ 9 + 3 * (2 ^ 15 - 2)) ≤
      Security.Membership.setupCalls + Q' + (2 ^ 9 + 3 * (2 ^ 15 - 2)) by omega)
  have e2 := PcsUse.extractionBound_mono
    (show Security.Membership.setupCalls + Q + Security.Membership.indexOpenCalls ≤
      Security.Membership.setupCalls + Q' + Security.Membership.indexOpenCalls by omega)
  have e3 := PcsUse.completenessBound_mono h
  unfold ksBound Security.Membership.chainTerm Security.Membership.stateTerm Security.Membership.frameTerm
    Security.Membership.openingsTerm Security.Membership.indexTerm Security.Membership.modelTerm
  gcongr

/-- Every query of an adversary that asks for no proof is allowed to the reduction that does not run the setup
again; every query is allowed to the one that does. -/
theorem allQueries_seGood {α : Type} (k : Nat) :
    ∀ {c : Rpm.Free SeQuery SeQuery.Answer α}, c.QueryCostAtMost SeQuery.proofCost k →
      c.AllQueries (SeGood (decide (k ≠ 0)))
  | .pure _, _ => trivial
  | .query q r, h => by
    refine ⟨?_, fun a ↦ ?_⟩
    · cases q with
      | model _ => trivial
      | simulate _ =>
        have := h.1
        simp only [SeQuery.proofCost] at this
        show decide (k ≠ 0) = true
        simp only [ne_eq, decide_eq_true_eq]
        omega
    · have h' := allQueries_seGood (k - SeQuery.proofCost q) (h.2 a)
      cases q with
      | model _ => simpa [SeQuery.proofCost] using h'
      | simulate _ =>
        refine allQueries_mono (fun q _ ↦ ?_) h'
        cases q with
        | model _ => trivial
        | simulate _ =>
          have h1 := h.1
          simp only [SeQuery.proofCost] at h1
          show decide (k ≠ 0) = true
          simp only [ne_eq, decide_eq_true_eq]
          omega

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1100 in
/-- **Membership v5e's simulation-extractability.** -/
theorem simExtractable_holds :
    Security.Membership.SimExtractable Soundness.membershipExtractor Membership.Zk.Compose.simulator := by
  intro adversary k Q hQ hk
  have hgood : ∀ index, (adversary index).AllQueries (SeGood (decide (k ≠ 0))) := fun index ↦
    allQueries_seGood k (hk index)
  refine (se_le_ideal adversary _ hgood).trans ((idealExperiment_le _ _ (reduction_budget hQ _)).trans ?_)
  unfold seBound
  by_cases hk0 : k = 0
  · subst hk0
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_mul,
      add_zero]
    have hT : ((Q : ℚ) + 2 ^ 22) ^ 2 / 2 ^ 508 ≤ ((Q : ℚ) + proofCalls) ^ 2 / 2 ^ 508 := by
      gcongr
      norm_num [proofCalls]
    linarith
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    simp only [ne_eq, hk0, not_false_eq_true, decide_true, ↓reduceIte]
    have hks := ksBound_mono (Q := Q + (5 * 2 ^ 19 + 24)) (Q' := Q + k * proofCalls) (by
      have : proofCalls ≤ k * proofCalls := Nat.le_mul_of_pos_left _ hk1
      unfold proofCalls at this ⊢
      omega)
    have hkq : (1 : ℚ) ≤ k := by exact_mod_cast hk1
    have hT : (((Q + (5 * 2 ^ 19 + 24) : ℕ) : ℚ) + 2 ^ 22) ^ 2 / 2 ^ 508 ≤
        ((Q : ℚ) + (k : ℚ) * proofCalls + proofCalls) ^ 2 / 2 ^ 508 := by
      unfold proofCalls
      push_cast
      gcongr ?_ ^ 2 / _
      nlinarith
    push_cast at *
    linarith

end Membership.Se

end
