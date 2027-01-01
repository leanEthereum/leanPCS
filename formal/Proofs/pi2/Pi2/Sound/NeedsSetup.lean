module

public import Pi2.Sound.End
public import PcsUse.Sponge
public import PcsUse.Multi
public import PcsUse.Chain
public import Pi2.Sound.Openings
import PcsUse.Honest
import PcsUse.Games
public import PcsUse.Complete
public import PcsUse.Prefix
import PcsUse.Basic
public import PcsUse.Cost

/-!
# The setup's honest words, extracted: the parts

A log's transcript with a bad step (`PcsUse.CapBad`) or a fresh answer in `PcsUse.stableBad` (`LogBad`); π2's setup's
shape at a fold (`setupShape0`, `setupShape_eq`); its commitment's and honest opening's counts (`setupCosts`: `2^22` and
`2^31` calls); and the setup's bound as the sum of the events' bounds (`setupBound_ge`).
-/

@[expose] public section

open Security

namespace Pi2.Sound

open Spec LeanVM.Parameters Spec.Pi2
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Security.Recursion (Setup Adversary)
open Spec LeanVM.Parameters Spec.Pi2
open Security.Recursion (Setup Adversary deployments instanceAt circuitAt)
open Security.Frame (recorded)
open PcsUse (Always CommitKnown)

/-! ## The two events -/

/-- **A log's transcript with a bad step or a fresh answer in `stableBad`.** -/
def LogBad (log : Rpm.Log) : Prop :=
  PcsUse.CapBad (LeanPcs.commitQueries log) ∨ PcsUse.FreshBad PcsUse.stableBad (LeanPcs.commitQueries log)

theorem not_logBad_nil : ¬ LogBad [] := by
  rintro (h | ⟨t, ht, -⟩)
  · exact h fun t ht ↦ by simp [LeanPcs.commitQueries] at ht
  · simp [LeanPcs.commitQueries] at ht

/-! ## The setups' log -/

/-- π2's setup's shape at a deployment whose circuits have `2^(foldLogN fold)` positions. -/
def setupShape0 (fold : Fold) : Spec.LeanPcs.Shape := ⟨foldLogN fold⟩

theorem setupShape_eq {fold : Fold} {C : Circuit} (hN : C.logN = foldLogN fold) : C.setupShape = setupShape0 fold := by
  simp only [Circuit.setupShape, stackVars, hN, minLogStack, setupShape0]
  cases fold <;> rfl

/-- An honest commitment's words not extracted, at a shape equal to another. -/
theorem Pr_commit_cast {s s0 : Spec.LeanPcs.Shape} (h : s = s0) (w : Vector K (2 ^ s.n)) (l : Rpm.Log)
    (E : PcsUse.Edges) :
    Pr{let r ← PcsUse.runFrom (recorded (Spec.LeanPcs.Prover.commit Rpm.queryPermutation s w)) E}[
        ∃ c, r.1.map (·.commitment) = some c ∧ LeanPcs.pcsExtractor s c (l ++ r.2) ≠ some w] ≤
      Pr{let r ← PcsUse.runFrom (recorded (Spec.LeanPcs.Prover.commit Rpm.queryPermutation s0 (h ▸ w))) E}[
        ∃ c, r.1.map (·.commitment) = some c ∧ LeanPcs.pcsExtractor s0 c (l ++ r.2) ≠ some (h ▸ w)] := by
  subst h
  exact le_rfl

/-! ## The setup's bound -/

/-- **π2's setup's commitment and honest opening**: at most `2^22` and `2^31` calls (`commitCost`, `openCost`: `2^23`
or `2^24` words at leanPCS's rate). -/
theorem setupCosts (fold : Fold) :
    LeanPcs.Zk.Masked.Calls.commitCost (setupShape0 fold) ≤ 2 ^ 22 ∧
      LeanPcs.Zk.Masked.Calls.openCost LeanVM.Prover.grindTries (setupShape0 fold) ≤ 2 ^ 31 := by
  cases fold <;> decide +kernel

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
/-- **The setup's bound, as the events' sum.** -/
theorem setupBound_ge (fold : Fold) (Q : ℕ) :
    (Security.LeanPcs.completenessBound (2 ^ 40 + 0) + Security.LeanPcs.extractionBound (2 ^ 40 + (2 ^ 22 + (0 + 2 ^
      31))) +
        ((setupShape0 fold).n : ℚ) / 2 ^ 192) +
      ((((2 ^ 41 + Q : ℕ) : ℚ) * ((2 * (2 ^ 41 + Q) : ℕ) : ℚ) / 2 ^ 512 + ((2 ^ 41 + Q : ℕ) : ℚ) ^ 2 / 2 ^ 508) +
        (((2 ^ 41 + Q : ℕ) : ℚ) * ((3 * (2 ^ 41 + Q) : ℕ) : ℚ) / 2 ^ 320 + ((2 ^ 41 + Q : ℕ) : ℚ) ^ 2 / 2 ^ 508)) ≤
      setupBound Q := by
  have hc : Security.LeanPcs.completenessBound (2 ^ 40 + 0) + Security.LeanPcs.extractionBound (2 ^ 40 + (2 ^ 22 + (0 +
    2 ^ 31))) +
      ((setupShape0 fold).n : ℚ) / 2 ^ 192 ≤ 1 / 2 ^ 119 := by
    cases fold <;> norm_num [Security.LeanPcs.completenessBound, Security.LeanPcs.extractionBound, setupShape0,
      foldLogN]
  have hq : (0 : ℚ) ≤ Q := Nat.cast_nonneg _
  set B : ℚ := ((2 ^ 41 + Q : ℕ) : ℚ) with hB
  have hB0 : 0 ≤ B := Nat.cast_nonneg _
  have hBA : B ≤ (Q : ℚ) + 2 ^ 42 := by rw [hB]; push_cast; linarith
  have hsq : B ^ 2 ≤ ((Q : ℚ) + 2 ^ 42) ^ 2 := pow_le_pow_left₀ hB0 hBA 2
  have e2 : (((2 * (2 ^ 41 + Q) : ℕ) : ℚ)) = 2 * B := by rw [hB]; push_cast; ring
  have e3 : (((3 * (2 ^ 41 + Q) : ℕ) : ℚ)) = 3 * B := by rw [hB]; push_cast; ring
  rw [e2, e3]
  unfold setupBound
  nlinarith [sq_nonneg B]

end Pi2.Sound

end
