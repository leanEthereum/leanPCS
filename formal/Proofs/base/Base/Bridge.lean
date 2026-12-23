module

public import LeanVM.Protocol.ExperimentRpm

/-!
# The statement's experiments are VCVio's, for any experiment

`Security` states every game over the statement's model (`Rpm.Comp`, run by `Rpm.run`,
probabilities `Rpm.Pr` in `Rat`, budgets `Rpm.Free.QueryCostAtMost`); the proofs are in VCVio,
over `Common.RandomPermutationOracles`. leanVM's own bridges (`LeanVM.knowledgeSoundness_iff_vcv`,
`LeanPcs.extraction_iff_vcv`) cross for one experiment each. Here, once for every experiment:

* `forall_Pr_le_iff_vcv`: a security statement "every adversary within its budget makes the bad
  event happen with probability at most `bound Q`" is the same statement in VCVio, for an
  experiment that reads in VCVio as a VCVio experiment (up to a reading `read` of its outcomes),
  and budgets that read as VCVio's;
* `Recorded`: the common shape of the experiments, the adversary run with its queries recorded
  (`Rpm.recordQuery`) then a phase `post` on its output and transcript; and its VCVio form
  `RecordedVcv`, the adversary run with VCVio's log (`Common.loggedOracles`). `recorded_eq`: the
  first read in VCVio and run is the second, when `post` reads in VCVio as `postVcv` on the log
  read as the statement's transcript (`LeanVM.transcriptOfVcv`);
* `recorded_secure_iff_vcv`: for those experiments and the budget of permutation calls.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace Base.Bridge

open Common (RandomPermutationOracles OracleQueryLog)

/-! ## Any experiment -/

/-- **A security statement of the statement's model is VCVio's.** The experiment `exp` read in
VCVio and run is VCVio's `expVcv` on the adversary read in VCVio, its outcomes read by `read`
(`hexp`); the budgets agree (`hbudget`); the bound is nonnegative. Then "every adversary within
budget `Q` has the bad event with probability at most `bound Q`" holds in the statement's model
iff it holds in VCVio, for every VCVio adversary. -/
theorem forall_Pr_le_iff_vcv {α β γ : Type} (exp : Rpm.Comp α → Rpm.Comp β)
    (expVcv : OracleComp RandomPermutationOracles α → ProbComp γ) (read : γ → β)
    (hexp : ∀ adversary, Common.runWithRandomPermutation (Rpm.toOracleComp (exp adversary)) =
      read <$> expVcv (Rpm.toOracleComp adversary))
    (budget : Rpm.Comp α → ℕ → Prop) (budgetVcv : OracleComp RandomPermutationOracles α → ℕ → Prop)
    (hbudget : ∀ adversary Q, budget adversary Q ↔ budgetVcv (Rpm.toOracleComp adversary) Q)
    (bad : β → Prop) (bound : ℕ → ℚ) (hbound : ∀ Q, 0 ≤ bound Q) :
    (∀ adversary Q, budget adversary Q → Rpm.Pr (Rpm.run (exp adversary)) bad ≤ bound Q) ↔
      ∀ adversary Q, budgetVcv adversary Q →
        Pr{let z ← expVcv adversary}[bad (read z)] ≤ ENNReal.ofReal (bound Q) := by
  rw [← Rpm.forall_toOracleComp]
  refine forall_congr' fun adversary ↦ forall_congr' fun Q ↦ ?_
  rw [hbudget, Rpm.Pr_run_le_iff _ _ (hbound Q), hexp, prEvent_map]

/-- The statement's budget of permutation calls is VCVio's. -/
theorem budget_permutationCallCost_iff {α : Type} (adversary : Rpm.Comp α) (Q : ℕ) :
    adversary.QueryCostAtMost Rpm.permutationCallCost Q ↔
      Common.QueryCostAtMost (Rpm.toOracleComp adversary) Common.permutationCallCost Q :=
  Rpm.queryCostAtMost_permutationCallCost_iff adversary Q

/-! ## Recorded experiments -/

/-- **A recorded experiment** of the statement's model: the adversary run with its queries and
answers recorded, then `post` on its output and transcript. -/
def Recorded {α β : Type} (post : α → Rpm.Log → Rpm.Comp β) (adversary : Rpm.Comp α) :
    Rpm.Comp β := do
  let (output, transcript) ← (adversary.interp Rpm.recordQuery).run []
  post output transcript

/-- **A recorded experiment in VCVio**: the adversary run with VCVio's log, then `post` on its
output and log; the whole game run against the lazily sampled permutation. -/
noncomputable def RecordedVcv {α β : Type}
    (post : α → OracleQueryLog → OracleComp RandomPermutationOracles β)
    (adversary : OracleComp RandomPermutationOracles α) : ProbComp β :=
  Common.runWithRandomPermutation do
    let (output, log) ← (simulateQ Common.loggedOracles adversary).run []
    post output log

/-- `post` reads in VCVio as `postVcv`, on VCVio's log read as the statement's transcript. -/
def PostReadsInVcv {α β : Type} (post : α → Rpm.Log → Rpm.Comp β)
    (postVcv : α → OracleQueryLog → OracleComp RandomPermutationOracles β) : Prop :=
  ∀ output log, Rpm.toOracleComp (post output (LeanVM.transcriptOfVcv log)) = postVcv output log

/-- **A recorded experiment, read in VCVio and run, is its VCVio form.** -/
theorem recorded_eq {α β : Type} {post : α → Rpm.Log → Rpm.Comp β}
    {postVcv : α → OracleQueryLog → OracleComp RandomPermutationOracles β}
    (hpost : PostReadsInVcv post postVcv) (adversary : Rpm.Comp α) :
    Common.runWithRandomPermutation (Rpm.toOracleComp (Recorded post adversary)) =
      RecordedVcv postVcv (Rpm.toOracleComp adversary) := by
  rw [RecordedVcv]
  refine congrArg Common.runWithRandomPermutation ?_
  rw [Recorded, Rpm.toOracleComp_bind,
    LeanVM.toOracleComp_run_interp_recordQuery adversary [] [] rfl, bind_map_left]
  refine bind_congr fun p ↦ ?_
  exact hpost p.1 p.2

/-- **A recorded experiment's bound is VCVio's**, for one adversary. -/
theorem Pr_recorded_le_iff {α β : Type} {post : α → Rpm.Log → Rpm.Comp β}
    {postVcv : α → OracleQueryLog → OracleComp RandomPermutationOracles β}
    (hpost : PostReadsInVcv post postVcv) (adversary : Rpm.Comp α) (bad : β → Prop) {b : ℚ}
    (hb : 0 ≤ b) :
    Rpm.Pr (Rpm.run (Recorded post adversary)) bad ≤ b ↔
      Pr{let z ← RecordedVcv postVcv (Rpm.toOracleComp adversary)}[bad z] ≤ ENNReal.ofReal b := by
  rw [Rpm.Pr_run_le_iff _ _ hb, recorded_eq hpost]

/-- **A recorded experiment's security is VCVio's**, for adversaries within a budget of
permutation calls. -/
theorem recorded_secure_iff_vcv {α β : Type} {post : α → Rpm.Log → Rpm.Comp β}
    {postVcv : α → OracleQueryLog → OracleComp RandomPermutationOracles β}
    (hpost : PostReadsInVcv post postVcv) (bad : β → Prop) (bound : ℕ → ℚ)
    (hbound : ∀ Q, 0 ≤ bound Q) :
    (∀ (adversary : Rpm.Comp α) Q, adversary.QueryCostAtMost Rpm.permutationCallCost Q →
        Rpm.Pr (Rpm.run (Recorded post adversary)) bad ≤ bound Q) ↔
      ∀ (adversary : OracleComp RandomPermutationOracles α) Q,
        Common.QueryCostAtMost adversary Common.permutationCallCost Q →
          Pr{let z ← RecordedVcv postVcv adversary}[bad z] ≤ ENNReal.ofReal (bound Q) :=
  forall_Pr_le_iff_vcv (Recorded post) (RecordedVcv postVcv) id
    (fun adversary ↦ by rw [recorded_eq hpost, id_map]) _ _ budget_permutationCallCost_iff bad
    bound hbound

end Base.Bridge

/-- info: 'Base.Bridge.forall_Pr_le_iff_vcv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Base.Bridge.forall_Pr_le_iff_vcv

/-- info: 'Base.Bridge.recorded_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Base.Bridge.recorded_eq

/-- info: 'Base.Bridge.recorded_secure_iff_vcv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Base.Bridge.recorded_secure_iff_vcv
