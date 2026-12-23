-- New here: membership's last zero-knowledge step, assembled; `s`'s part proved.
module

public import Membership.Zk.Compose.EndClose.FreshSRun
public import Membership.Completeness.BadS

/-!
# The last step, assembled

`FreshS` is proved (`freshS`), so `EndClose` follows from `HonestRunGood` alone, and from `HonestAccepts`, which
follows from two named statements, on `α` and on the verifier's acceptance; `s`'s degenerate set at `α` is proved rare
(`pr_preA_sBad_le`).

* `endClose_of_good`, `endClose_of_challenges`, `endClose_of_accepts`, `zeroKnowledge_both_of_accepts`.
* `pr_preA_sBad_le`: `s` degenerate at `α` (`Completeness.SBad`) within `sError Q = (Q + 2^33) / 2^123`.
* `AlphaFresh`, `VerifierAccepts` (each within `halfError Q`): `honestAccepts_of`, `endClose_of_fresh`,
  `zeroKnowledge_both_of_fresh`.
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

/-- **The last step from `HonestRunGood`**, `FreshS` proved. -/
theorem endClose_of_good (h : HonestRunGood) : EndClose := endClose_of h freshS

/-- **The last step from the challenges' statement**, given the evaluated `wiringCheck`. -/
theorem endClose_of_challenges (hW : Membership.Completeness.wiringCheck = true) (h : HonestChallenges) :
    EndClose :=
  endClose_of_good (honestRunGood_of_challenges hW h)

section W

attribute [local instance] wZkLayout Membership.Zk.W.w_facts

/-- **The last step from `HonestAccepts`**, given the evaluated `wiringCheck`. -/
theorem endClose_of_accepts (hW : Membership.Completeness.wiringCheck = true) (h : HonestAccepts) : EndClose :=
  endClose_of_challenges hW (honestChallenges_of h)

/-- **Membership's zero knowledge, one proof and with a pre-proof phase**, from the first step with a first phase,
the evaluated `wiringCheck` and `HonestAccepts`. -/
theorem zeroKnowledge_both_of_accepts (hreal : RealClosePre) (hW : Membership.Completeness.wiringCheck = true)
    (h : HonestAccepts) :
    Security.Membership.ZeroKnowledge simulator ∧ Security.Membership.ZeroKnowledgePre simulator :=
  zeroKnowledge_both_of_steps hreal (endClose_of_accepts hW h)

/-! ## `s` degenerate at `α` -/

/-- A uniform coordinate is degenerate at `α` (`Completeness.SBad`) with probability at most
`(5 · 2^23 + 12) / 2^192`. -/
theorem prEvent_oodCoord_sBad_le (a : E) :
    Pr{let y ← $ᵗ Common.KState320}[Membership.Completeness.SBad a (oodCoord (state320Equiv.symm y))] ≤
      ((5 * 2 ^ 23 + 12 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 192) := by
  classical
  refine (prEvent_mono _ _ _ fun y hy ↦ (⟨oodCoord (state320Equiv.symm y),
    Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩), rfl⟩ :
      ∃ g ∈ (Finset.univ.filter (Membership.Completeness.SBad a)).toList,
        oodCoord (state320Equiv.symm y) = g)).trans ?_
  refine (Common.Interactive.prEvent_exists_mem_list_le _ _ (fun g y ↦ oodCoord (state320Equiv.symm y) = g)
    fun g _ ↦ prEvent_oodCoord_eq g).trans ?_
  gcongr
  rw [Finset.length_toList]
  exact Membership.Completeness.card_sBad_le a

/-- The error of `s`'s degenerate set: `(Q + 2^33) / 2^123`. -/
def sError (Q : Nat) : Rat := ((Q : Rat) + Security.Membership.proofCalls) / 2 ^ 123

/-- **`s` is degenerate at `α` but rarely, proved**: after a first phase in scope of at most `Q` calls, the decision
is not constant and `s` is degenerate at `α` with probability at most `sError Q`. -/
theorem pr_preA_sBad_le (start : OracleComp ESpec GoodStart) (Q : Nat) (hQ : StartBudget start (fun s ↦ s.1.2.2) Q) :
    Pr{let x ← runRom (simulateQ (lazyImpl plainBase) (preAWith wCommitLazy start))}[
      ¬ IsConst x.g ∧ Membership.Completeness.SBad x.m.alpha x.m.s] ≤ ENNReal.ofReal (sError Q) := by
  rw [pr_runRom]
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  by_cases hbig : 2 ^ 123 ≤ Q
  · refine (prEvent_le_one _).trans (ENNReal.one_le_ofReal.mpr ?_)
    have hQr : (2 : ℝ) ^ 123 ≤ Q := by exact_mod_cast hbig
    unfold sError Security.Membership.proofCalls
    push_cast
    linarith
  refine (pr_preA_s_le start Q hQ Membership.Completeness.SBad prEvent_oodCoord_sBad_le).trans ?_
  have hc : ((5 * 2 ^ 23 + 12 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 192) =
      ENNReal.ofReal (((5 * 2 ^ 23 + 12 : ℕ) : ℝ) / 2 ^ 192) := by
    rw [mul_one_div, natCast_div_two_pow]
  rw [hc]
  refine (add_le_add (commitBoundF_s_le (not_le.mp hbig)) le_rfl).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold sError Security.Membership.proofCalls
  push_cast
  linarith

/-! ## `α` and the verifier -/

/-- The error of each of `α`'s and the verifier's statements: `(Q + 2^33) / 2^124 + (Q + 2^33)^2 / 2^199 + 2^-128`. -/
def halfError (Q : Nat) : Rat :=
  ((Q : Rat) + Security.Membership.proofCalls) / 2 ^ 124 +
    ((Q : Rat) + Security.Membership.proofCalls) ^ 2 / 2 ^ 199 + 1 / 2 ^ 128

/-- `runError` is two `halfError`s and `sError`. -/
theorem runError_split (Q : Nat) : runError Q = halfError Q + sError Q + halfError Q := by
  unfold runError halfError sError
  ring

/-- **`α` is degenerate but rarely.** After a first phase in scope of at most `Q` calls, the decision is not constant
and `α` lies in `Completeness.alphaBadC` (the domain's points, the roots of `bPoly`, four more) with probability at most
`halfError Q`. Argued, not proved: `α` is the indifferentiability simulator's answer at the chain state that absorbs
`W`'s root, planted fresh after the first phase; between the planting and `α`'s call, the label's absorption calls
`π` at inputs the planting did not make, so `α`'s input is new and its answer uniform (`prEvent_oodCoord_eq`,
`card_alphaBadC_le`: `(2^24 + 6) / 2^192`), but with the planting's and the commitment's freshness errors (as
`commit_readyF_le` for `s`). -/
def AlphaFresh : Prop :=
  ∀ (start : OracleComp ESpec GoodStart) (Q : Nat), StartBudget start (fun s ↦ s.1.2.2) Q →
    Pr{let x ← runRom (simulateQ (lazyImpl plainBase) (preAWith wCommitLazy start))}[
      ¬ IsConst x.g ∧ x.m.alpha ∈ Membership.Completeness.alphaBadC] ≤ ENNReal.ofReal (halfError Q)

/-- **The verifier accepts the honest stream, off the degenerate challenges, but rarely not.** After a first phase in
scope of at most `Q` calls, the decision is not constant, `α ∉ alphaBadC`, `s` not degenerate at `α`, and the
verifier returns no claims with probability at most `halfError Q`. Argued, not proved: the verifier recomputes the
prover's `α` and `s` (the converse of `verifier_agrees`: its calls of `π` are the prover's, edges of the simulator),
so it returns `claimsAt` at the prover's challenges, which is `some` off `t = 1 + s` (`Completeness.claimsAt_none`);
`t` is the simulator's answer at the fresh chain state `s` leaves, so `t = 1 + s` with probability `2^-192` but with
freshness errors. -/
def VerifierAccepts : Prop :=
  ∀ (start : OracleComp ESpec GoodStart) (Q : Nat), StartBudget start (fun s ↦ s.1.2.2) Q →
    Pr{let x ← runRom (simulateQ (lazyImpl plainBase) (preAWith wCommitLazy start))}[
      ¬ IsConst x.g ∧ x.m.alpha ∉ Membership.Completeness.alphaBadC ∧
        ¬ Membership.Completeness.SBad x.m.alpha x.m.s ∧ x.r = none] ≤ ENNReal.ofReal (halfError Q)

/-- **`HonestAccepts` from `α`'s and the verifier's statements**, `s`'s part proved (`pr_preA_sBad_le`). -/
theorem honestAccepts_of (ha : AlphaFresh) (hv : VerifierAccepts) : HonestAccepts := by
  intro start Q hQ
  have hh : 0 ≤ halfError Q := by unfold halfError; positivity
  have hs : 0 ≤ sError Q := by unfold sError; positivity
  rw [runError_split, ← ofReal_add_rat (add_nonneg hh hs) hh, ← ofReal_add_rat hh hs]
  refine (prEvent_mono _ _ _ fun x hx ↦ ?_).trans ((prEvent_or_le _ _ _).trans
    (add_le_add ((prEvent_or_le _ _ _).trans (add_le_add (ha start Q hQ) (pr_preA_sBad_le start Q hQ)))
      (hv start Q hQ)))
  have hc : ¬ IsConst x.g := fun h ↦ hx (Or.inl h)
  by_cases hα : x.m.alpha ∈ Membership.Completeness.alphaBadC
  · exact Or.inl (Or.inl ⟨hc, hα⟩)
  by_cases hsb : Membership.Completeness.SBad x.m.alpha x.m.s
  · exact Or.inl (Or.inr ⟨hc, hsb⟩)
  refine Or.inr ⟨hc, hα, hsb, ?_⟩
  cases hr : x.r with
  | none => rfl
  | some _ =>
    exact absurd (Or.inr ⟨fun h ↦ hα (Finset.mem_union_left _ h), by rw [hr]; rfl⟩) hx

/-- **The last step from `α`'s and the verifier's statements**, given the evaluated `wiringCheck`. -/
theorem endClose_of_fresh (hW : Membership.Completeness.wiringCheck = true) (ha : AlphaFresh)
    (hv : VerifierAccepts) : EndClose :=
  endClose_of_accepts hW (honestAccepts_of ha hv)

/-- **Membership's zero knowledge, one proof and with a pre-proof phase**, from the first step with a first phase,
the evaluated `wiringCheck`, and `α`'s and the verifier's statements. -/
theorem zeroKnowledge_both_of_fresh (hreal : RealClosePre) (hW : Membership.Completeness.wiringCheck = true)
    (ha : AlphaFresh) (hv : VerifierAccepts) :
    Security.Membership.ZeroKnowledge simulator ∧ Security.Membership.ZeroKnowledgePre simulator :=
  zeroKnowledge_both_of_steps hreal (endClose_of_fresh hW ha hv)

end W

/-- info: 'Membership.Zk.Compose.freshS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms freshS

/-- info: 'Membership.Zk.Compose.pr_preA_s_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pr_preA_s_le

/-- info: 'Membership.Zk.Compose.pr_preA_sBad_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pr_preA_sBad_le

/-- info: 'Membership.Zk.Compose.endClose_of_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms endClose_of_good

/-- info: 'Membership.Zk.Compose.endClose_of_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms endClose_of_accepts

/-- info: 'Membership.Zk.Compose.honestAccepts_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms honestAccepts_of

/-- info: 'Membership.Zk.Compose.endClose_of_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms endClose_of_fresh

/--
info: 'Membership.Zk.Compose.zeroKnowledge_both_of_fresh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms zeroKnowledge_both_of_fresh

end Membership.Zk.Compose

end
