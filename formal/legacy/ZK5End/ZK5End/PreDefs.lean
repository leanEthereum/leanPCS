-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here: zero knowledge of v5z with a pre-proof phase (the distinguisher's queries before the proof, the
-- statement and witness chosen after them), the experiments of `ZK5End.Defs` behind that phase.
import ZK5End.End

/-!
# Zero knowledge with a pre-proof phase: the definitions

`ZeroKnowledgeWith5` (`ZK5End.Defs`) is about one proof made from an **empty** permutation, the statement and the
witness fixed before `π` is sampled, the distinguisher's queries all after the proof. Here the distinguisher has two
phases:

* **the pre-proof phase** `A : PreAdv5 σ`, a computation of the model (coins, `π`, `π⁻¹`) returning its state
  `st : σ`, a statement and a witness, chosen adaptively after its queries;
* **the post-proof phase** `D st : Distinguisher5`, on the proof, against the same `π`.

The experiment checks the relation (a pair outside it gives `false` in both worlds, `Classical` decidability) and runs
the prover (real world) or the simulator (ideal world, its programmed oracle answering both phases, from its initial
state) between the two phases.

* `pcsExperiment5Pre pcs A D`, `realExperiment5Pre` (the deployed plain WHIR), `idealExperiment5Pre s₀ sim simOracle`;
* **`ZeroKnowledgeWith5Pre pcs s₀ sim simOracle ζ`**: for every pre-proof phase of at most `Qpre` calls of `π`,
  `π⁻¹` and every post-proof phase of at most `Q` calls, the two experiments' verdicts are within `ζ Qpre Q`, both
  ways. **`zeroKnowledgeWith5_of_pre`**: it gives `ZeroKnowledgeWith5 … (ζ 0)` (the pre-proof phase that only
  returns a fixed statement and witness).
* The hybrids `hyb5Pre simW simT` (`hyb5` behind the pre-proof phase) and the three steps `StepTPre`, `StepWPre`,
  `StepRevealPre`; **`zeroKnowledge_pre_of_steps`** is the chain.
-/

namespace V5z

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient PcsQuotient.Transcript PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open scoped ENNReal

noncomputable section

/-- **A pre-proof phase**: a computation of the model (coins, `π`, `π⁻¹`) returning the distinguisher's state, a
statement and a witness. -/
abbrev PreAdv5 (σ : Type) : Type := OracleComp RandomPermutationOracles (σ × Statement × Secret)

open Classical in
/-- **The experiment of v5z over the PCS `pcs`, with a pre-proof phase**: against the lazily sampled permutation,
the pre-proof phase `A`; if its statement and witness are in the relation, uniform `Coins5`, the honest prover's proof
(its two secret tables committed and opened by `pcs`), then the post-proof phase `D st` on it; `false` otherwise. -/
def pcsExperiment5Pre {Hd : Type} (pcs : PcsOps (OracleComp RandomPermutationOracles) Hd) {σ : Type}
    (A : PreAdv5 σ) (D : σ → Distinguisher5) : ProbComp Bool :=
  runWithRandomPermutation do
    let x ← A
    if Relation x.2.1 x.2.2 then do
      let coins ← sampleCoins5
      D x.1 (← proveWithPcs5 queryPermutation pcs nonceFuel circuit5 x.2.1 (cells5 x.2.2) (RunCoins.ofCoins5 coins))
    else pure false

/-- **The deployed v5z prover's experiment with a pre-proof phase**: plain WHIR (`realPcs`). -/
def realExperiment5Pre {σ : Type} (A : PreAdv5 σ) (D : σ → Distinguisher5) : ProbComp Bool :=
  pcsExperiment5Pre (realPcs queryPermutation nonceFuel) A D

open Classical in
/-- **The ideal experiment of a simulator with a pre-proof phase**: from the simulator's initial state, the pre-proof
phase against the simulator's oracle; if its statement and witness are in the relation, the simulator's proof of the
statement, then the post-proof phase against the simulator's oracle; `false` otherwise. -/
def idealExperiment5Pre {S : Type} (s₀ : S) (sim : Statement → StateT S ProbComp (Option Proof5))
    (simOracle : QueryImpl RandomPermutationOracles (StateT S ProbComp)) {σ : Type} (A : PreAdv5 σ)
    (D : σ → Distinguisher5) : ProbComp Bool :=
  (do
    let x ← simulateQ simOracle A
    if Relation x.2.1 x.2.2 then do
      let proof ← sim x.2.1
      simulateQ simOracle (D x.1 proof)
    else pure false).run' s₀

/-- **Statistical zero knowledge of v5z over the PCS `pcs` with a pre-proof phase**, in the programmable
random-permutation model: for every pre-proof phase `A` of at most `Qpre` calls of `π`, `π⁻¹` (its statement and
witness chosen after them) and every post-proof phase `D` of at most `Q` calls, the real and the ideal verdicts differ
by at most `ζ Qpre Q`, both ways. One proof; the distinguisher's queries before and after it. -/
def ZeroKnowledgeWith5Pre {Hd : Type} (pcs : PcsOps (OracleComp RandomPermutationOracles) Hd) {S : Type} (s₀ : S)
    (sim : Statement → StateT S ProbComp (Option Proof5))
    (simOracle : QueryImpl RandomPermutationOracles (StateT S ProbComp)) (ζ : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ {σ : Type} (A : PreAdv5 σ) (D : σ → Distinguisher5) (Qpre Q : ℕ),
    QueryCostAtMost A permutationCallCost Qpre → (∀ st proof, QueryCostAtMost (D st proof) permutationCallCost Q) →
    Pr{let b ← pcsExperiment5Pre pcs A D}[b = true] ≤
        Pr{let b ← idealExperiment5Pre s₀ sim simOracle A D}[b = true] + ζ Qpre Q ∧
      Pr{let b ← idealExperiment5Pre s₀ sim simOracle A D}[b = true] ≤
        Pr{let b ← pcsExperiment5Pre pcs A D}[b = true] + ζ Qpre Q

/-- **The pre-proof statement contains the one-proof statement**: the pre-proof phase that makes no call and returns
a fixed statement and witness of the relation is `ZeroKnowledgeWith5`'s experiment, at `Qpre = 0`. -/
theorem zeroKnowledgeWith5_of_pre {Hd : Type} {pcs : PcsOps (OracleComp RandomPermutationOracles) Hd} {S : Type}
    {s₀ : S} {sim : Statement → StateT S ProbComp (Option Proof5)}
    {simOracle : QueryImpl RandomPermutationOracles (StateT S ProbComp)} {ζ : ℕ → ℕ → ℝ≥0∞}
    (h : ZeroKnowledgeWith5Pre pcs s₀ sim simOracle ζ) : ZeroKnowledgeWith5 pcs s₀ sim simOracle (ζ 0) := by
  intro stmt w hrel D Q hD
  have hA : QueryCostAtMost (pure ((), stmt, w) : OracleComp RandomPermutationOracles (Unit × Statement × Secret)) permutationCallCost 0 :=
    isQueryBound_pure _ _ _ _
  have e1 : pcsExperiment5Pre pcs (pure ((), stmt, w) : OracleComp RandomPermutationOracles (Unit × Statement × Secret)) (fun _ ↦ D) = pcsExperiment5 pcs stmt w D := by
    unfold pcsExperiment5Pre pcsExperiment5
    simp only [pure_bind, ite_cond_eq_true _ _ (eq_true hrel)]
  have e2 : idealExperiment5Pre s₀ sim simOracle (pure ((), stmt, w) : OracleComp RandomPermutationOracles (Unit × Statement × Secret)) (fun _ ↦ D) =
      idealExperiment5 s₀ sim simOracle stmt D := by
    unfold idealExperiment5Pre idealExperiment5
    simp only [simulateQ_pure, pure_bind, ite_cond_eq_true _ _ (eq_true hrel)]
  have := h (pure ((), stmt, w) : OracleComp RandomPermutationOracles (Unit × Statement × Secret)) (fun _ ↦ D) 0 Q hA (fun _ ↦ hD)
  rwa [e1, e2] at this

/-! ### The hybrids behind the pre-proof phase -/

open Classical in
/-- **The hybrid experiments with a pre-proof phase**: `hyb5 simW simT` behind the pre-proof phase, every query (both
phases', the prover's) answered by the simulator's oracle from the empty state. -/
def hyb5Pre (simW simT : Bool) {σ : Type} (A : PreAdv5 σ) (D : σ → Distinguisher5) : ProbComp Bool :=
  (do
    let x ← liftSim A
    if Relation x.2.1 x.2.2 then do
      let coins ← liftSim sampleCoins5
      let proof ← proveWithPcs5 simPerm (hybPcs simW simT) nonceFuel circuit5 x.2.1 (cells5 x.2.2)
        (RunCoins.ofCoins5 coins)
      simulateQ progOracle (D x.1 proof)
    else pure false).run' simS₀

/-- A step of the chain with a pre-proof phase: for every pre-proof phase of at most `Qpre` calls and every
post-proof phase of at most `Q`, the two experiments within `ε Qpre Q`. -/
def StepPre (P₁ P₂ : ∀ {σ : Type}, PreAdv5 σ → (σ → Distinguisher5) → ProbComp Bool) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ {σ : Type} (A : PreAdv5 σ) (D : σ → Distinguisher5) (Qpre Q : ℕ),
    QueryCostAtMost A permutationCallCost Qpre → (∀ st proof, QueryCostAtMost (D st proof) permutationCallCost Q) →
    Within (P₁ A D) (P₂ A D) (ε Qpre Q)

/-- **`T`'s opening simulated, with a pre-proof phase.** -/
def StepTPre (ε : ℕ → ℕ → ℝ≥0∞) : Prop := StepPre (fun A D ↦ realExperiment5Pre A D) (fun A D ↦ hyb5Pre false true A D) ε

/-- **`W`'s opening simulated, with a pre-proof phase.** -/
def StepWPre (ε : ℕ → ℕ → ℝ≥0∞) : Prop := StepPre (fun A D ↦ hyb5Pre false true A D) (fun A D ↦ hyb5Pre true true A D) ε

/-- **The revealed scalars uniform, with a pre-proof phase**: the hybrid with both tables simulated against the
simulator. -/
def StepRevealPre (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  StepPre (fun A D ↦ hyb5Pre true true A D) (fun A D ↦ idealExperiment5Pre simS₀ simulator5 progOracle A D) ε

/-- **The hybrid chain with a pre-proof phase**: v5z over plain WHIR is zero knowledge with a pre-proof phase for
`simulator5` within `εT + εW + εr`. -/
theorem zeroKnowledge_pre_of_steps {εT εW εr : ℕ → ℕ → ℝ≥0∞} (hT : StepTPre εT) (hW : StepWPre εW)
    (hR : StepRevealPre εr) :
    ZeroKnowledgeWith5Pre (realPcs queryPermutation nonceFuel) simS₀ simulator5 progOracle
      (fun Qpre Q ↦ εT Qpre Q + εW Qpre Q + εr Qpre Q) := by
  intro σ A D Qpre Q hA hD
  exact ((hT A D Qpre Q hA hD).trans (hW A D Qpre Q hA hD)).trans (hR A D Qpre Q hA hD)

end

end V5z
