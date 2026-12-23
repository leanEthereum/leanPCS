-- New here: the last step from the honest run's two bad events.
module

public import Membership.Zk.Compose.EndClose.Padding

/-!
# The last step

`EndClose` (`hybT2` to the ideal world, within `endError`) from two statements on the honest run of `hybT2` in the
two-oracle random-oracle model, each within `runError Q` (`2 · runError Q + 2^-126 = endError Q`):

* `HonestRunGood`: the run is good (`RunGood`: the openings' claimed values, the verifier's, are the data's, and `T`'s
  data exists), but rarely;
* `FreshS`: `s` is in `K` but rarely.

The chain (`endClose_of`): `hybT2_pr` (`hybT2` is `gameA`), `gameA_le` (`gameA` to `gameB`, the claimed values the
verifier's, off `HonestRunGood`'s event), `gameB_pr` (the padding words drawn after `s`), `gameLate_le` (the revealed
values of no cell, off `FreshS`'s event and `badX ≤ 2^-126`), `ideal_pr` (the simulator's game).
-/

@[expose] public section

set_option linter.unusedSectionVars false
-- The layouts are instances of leanPCS's development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace Membership.Zk.Compose

open OracleComp OracleSpec LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanPcs LeanPcs.Zk.Masked Spec.Membership
open Membership.Zk.W (wZkLayout)
open Membership.Zk.T (tZkLayout)
open scoped ENNReal

/-- **The error of each bad event of the honest run** at `Q` calls of the first phase and its decision. -/
def runError (Q : Nat) : Rat :=
  ((Q : Rat) + Security.Membership.proofCalls) / 2 ^ 122 +
    ((Q : Rat) + Security.Membership.proofCalls) ^ 2 / 2 ^ 198 + 1 / 2 ^ 127

theorem runError_nonneg (Q : Nat) : 0 ≤ runError Q := by unfold runError; positivity

/-- `endError` is two `runError`s and `2^-126`. -/
theorem endError_eq (Q : Nat) : endError Q = runError Q + runError Q + 1 / 2 ^ 126 := by
  unfold endError runError
  ring

/-- **The honest run of `hybT2` is good, but rarely.** After a first phase in scope of at most `Q` calls, with `W` and
`T` committed Merkle-lazily, the run of `hybT2` up to the verifier's claims (`preAWith wCommitLazy`) is good
(`RunGood`: the decision is constant, or the verifier accepts the honest stream, `T`'s data exists, and the values the
verifier's witness and copy claims claim are the data's at their points) except with probability `runError Q`.
Argued: off `α ∈ alphaBad` and the degenerate challenges `s, t` of `claimsAt`, the verifier recomputes the prover's
challenges, `T`'s data exists and satisfies F1's identity (`Completeness.consistentHonest`, given the evaluated
`wiringCheck`), and the claims hold of the data (`Completeness.Claims.holds_of_consistentAt`); each challenge is a
fresh answer of the indifferentiability simulator after a fresh planted root. -/
def HonestRunGood : Prop :=
  ∀ (start : OracleComp ESpec GoodStart) (Q : Nat), StartBudget start (fun s ↦ s.1.2.2) Q →
    Pr{let x ← runRom (simulateQ (lazyImpl plainBase) (preAWith wCommitLazy start))}[¬ RunGood x] ≤
      ENNReal.ofReal (runError Q)

/-- **`s` is in `K` but rarely.** After a first phase in scope of at most `Q` calls, with `W` and `T` committed
Merkle-lazily (`preL`), the decision is not constant and the challenge `s` drawn after `T`'s commitment is in `K`
(`SInK`) with probability at most `runError Q`. Argued: `s` is a fresh answer of the indifferentiability simulator
after `T`'s fresh planted root. -/
def FreshS : Prop :=
  ∀ (start : OracleComp ESpec GoodStart) (Q : Nat), StartBudget start (fun s ↦ s.1.2.2) Q →
    Pr{let y ← runRom (simulateQ (lazyImpl plainBase) (preL start))}[SInK y] ≤ ENNReal.ofReal (runError Q)

/-- Three hops, the middle one an equality. -/
theorem chain3 {a b c d s₁ s₂ x e₁ e₂ ex : ℝ≥0∞} (h₁ : a ≤ b + s₁) (h₂ : b = c) (h₃ : c ≤ d + s₂ + x)
    (hs₁ : s₁ ≤ e₁) (hs₂ : s₂ ≤ e₂) (hx : x ≤ ex) : a ≤ d + (e₁ + e₂ + ex) :=
  calc a ≤ b + s₁ := h₁
    _ = c + s₁ := by rw [h₂]
    _ ≤ d + s₂ + x + s₁ := by gcongr
    _ ≤ d + e₂ + ex + e₁ := by gcongr
    _ = d + (e₁ + e₂ + ex) := by ring

/-- The same hops the other way. -/
theorem chain3' {a b c d s₁ s₂ x e₁ e₂ ex : ℝ≥0∞} (h₁ : a ≤ b + s₂ + x) (h₂ : b = c) (h₃ : c ≤ d + s₁)
    (hs₁ : s₁ ≤ e₁) (hs₂ : s₂ ≤ e₂) (hx : x ≤ ex) : a ≤ d + (e₁ + e₂ + ex) :=
  calc a ≤ b + s₂ + x := h₁
    _ = c + s₂ + x := by rw [h₂]
    _ ≤ d + s₁ + s₂ + x := by gcongr
    _ ≤ d + e₁ + e₂ + ex := by gcongr
    _ = d + (e₁ + e₂ + ex) := by ring

/-- **The last step, from the honest run's two bad events**: `hybT2` and the ideal world are within `endError Q`. -/
theorem endClose_of (hgood : HonestRunGood) (hs : FreshS) : EndClose := by
  intro start Q hQ
  have h1 := hgood start Q hQ
  have h2 := hs start Q hQ
  have hr := runError_nonneg Q
  have hsum : ENNReal.ofReal (runError Q : ℝ) + ENNReal.ofReal (runError Q : ℝ) +
      ENNReal.ofReal ((1 / 2 ^ 126 : Rat) : ℝ) = ENNReal.ofReal (endError Q : ℝ) := by
    rw [ofReal_add_rat hr hr, ofReal_add_rat (add_nonneg hr hr) (by norm_num), endError_eq]
  rw [hybT2_pr, ideal_pr, ← hsum]
  exact ⟨chain3 (gameA_le start) (gameB_pr start) (gameLate_le witnessCells (fun _ ↦ #[]) start) h1 h2 badX_le,
    chain3' (gameLate_le (fun _ ↦ #[]) witnessCells start) (gameB_pr start).symm (gameB_le start) h1 h2 badX_le⟩

/-- **Membership's zero knowledge, one proof and with a pre-proof phase**, from the first step with a first phase and
the honest run's two bad events. -/
theorem zeroKnowledge_both_of_run (hreal : RealClosePre) (hgood : HonestRunGood) (hs : FreshS) :
    Security.Membership.ZeroKnowledge simulator ∧ Security.Membership.ZeroKnowledgePre simulator :=
  zeroKnowledge_both_of_steps hreal (endClose_of hgood hs)

/-- info: 'Membership.Zk.Compose.endClose_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms endClose_of

/--
info: 'Membership.Zk.Compose.zeroKnowledge_both_of_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms zeroKnowledge_both_of_run

end Membership.Zk.Compose

end
