-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here: zero knowledge of v5z for several proofs under one permutation (the distinguisher interleaving its
-- calls of `π`, `π⁻¹` with requests for proofs of statements and witnesses of its choice), the experiments.
import ZK5End.PreEnd

/-!
# Zero knowledge for several proofs: the definitions

`ZeroKnowledgeWith5Pre` (`ZK5End.PreDefs`) is about one proof. Here the distinguisher is an interactive computation
`A : OracleComp MultiSpec Bool` with two kinds of query:

* the model's (`RandomPermutationOracles`: coins, `π`, `π⁻¹`);
* **proof requests** (`ReqSpec`): a statement and a witness, answered by a proof (`none` if the pair is outside
  the relation, or if the prover makes none).

In the real world (`pcsExperiment5Multi pcs A`) every request in the relation is answered by the honest prover
over `pcs` with fresh uniform coins, all against one lazily sampled permutation; in the ideal world
(`idealExperiment5Multi s₀ sim simOracle A`) by the simulator on the statement, its oracle answering every call of
`π`, `π⁻¹` (the distinguisher's and its own) from one state, `s₀` at the start. A request outside the relation is
answered `none` in both worlds.

**`ZeroKnowledgeMulti5 pcs s₀ sim simOracle ζ`**: for every distinguisher of at most `k` requests and `Q` calls of
`π`, `π⁻¹`, the two verdicts are within `ζ k Q`, both ways.
-/

namespace V5z.Multi

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient PcsQuotient.Transcript PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open scoped ENNReal

set_option autoImplicit false

noncomputable section

/-- **Proof requests**: a statement and a witness, answered by a proof or `none`. -/
abbrev ReqSpec : OracleSpec (Statement × Secret) := (Statement × Secret) →ₒ Option Proof5

/-- **The distinguisher's oracles**: the model's and proof requests. -/
abbrev MultiSpec := RandomPermutationOracles + ReqSpec

/-- **A distinguisher of several proofs**: an interactive computation of the model's oracles and proof requests. -/
abbrev MultiAdv5 : Type := OracleComp MultiSpec Bool

/-- The cost counting the calls of `π`, `π⁻¹` (coins and requests free). -/
def piCost : MultiSpec.Domain → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr _ => 0

/-- The cost counting the proof requests. -/
def reqCost : MultiSpec.Domain → ℕ
  | .inl _ => 0
  | .inr _ => 1

open Classical in
/-- **The real answer to a request over the PCS `pcs`**: in the relation, uniform `Coins5` and the honest prover's
proof (its two secret tables committed and opened by `pcs`); `none` otherwise. -/
def pcsAnswer {Hd : Type} (pcs : PcsOps (OracleComp RandomPermutationOracles) Hd) (r : Statement × Secret) :
    OracleComp RandomPermutationOracles (Option Proof5) :=
  if Relation r.1 r.2 then do
    let coins ← sampleCoins5
    proveWithPcs5 queryPermutation pcs nonceFuel circuit5 r.1 (cells5 r.2) (RunCoins.ofCoins5 coins)
  else pure none

/-- The real world's answers: the model's calls passed on, requests answered by `pcsAnswer pcs`. -/
def realImpl {Hd : Type} (pcs : PcsOps (OracleComp RandomPermutationOracles) Hd) :
    QueryImpl MultiSpec (OracleComp RandomPermutationOracles)
  | .inl q => liftM (RandomPermutationOracles.query q)
  | .inr r => pcsAnswer pcs r

/-- **The real experiment with several proofs over the PCS `pcs`**: the distinguisher against one lazily sampled
permutation, each request in the relation answered by the honest prover with fresh coins. -/
def pcsExperiment5Multi {Hd : Type} (pcs : PcsOps (OracleComp RandomPermutationOracles) Hd) (A : MultiAdv5) :
    ProbComp Bool :=
  runWithRandomPermutation (simulateQ (realImpl pcs) A)

/-- **The deployed v5z prover's experiment with several proofs**: plain WHIR (`realPcs`). -/
def realExperiment5Multi (A : MultiAdv5) : ProbComp Bool :=
  pcsExperiment5Multi (realPcs queryPermutation nonceFuel) A

open Classical in
/-- The ideal world's answers: the model's calls by the simulator's oracle, requests in the relation by the
simulator on the statement, all on one state. -/
def idealImpl {S : Type} (sim : Statement → StateT S ProbComp (Option Proof5))
    (simOracle : QueryImpl RandomPermutationOracles (StateT S ProbComp)) : QueryImpl MultiSpec (StateT S ProbComp)
  | .inl q => simOracle q
  | .inr r => if Relation r.1 r.2 then sim r.1 else pure none

/-- **The ideal experiment with several proofs**: from the simulator's initial state, every call of the
distinguisher answered by the simulator's oracle, every request in the relation by the simulator, one state shared
by all. -/
def idealExperiment5Multi {S : Type} (s₀ : S) (sim : Statement → StateT S ProbComp (Option Proof5))
    (simOracle : QueryImpl RandomPermutationOracles (StateT S ProbComp)) (A : MultiAdv5) : ProbComp Bool :=
  (simulateQ (idealImpl sim simOracle) A).run' s₀

/-- **Statistical zero knowledge of v5z over the PCS `pcs` for several proofs under one permutation**, in the
programmable random-permutation model: for every distinguisher `A` of at most `k` proof requests and at most `Q` calls
of `π`, `π⁻¹` (on every path), interleaved as it likes, its statements and witnesses chosen adaptively, the real and
the ideal verdicts differ by at most `ζ k Q`, both ways. -/
def ZeroKnowledgeMulti5 {Hd : Type} (pcs : PcsOps (OracleComp RandomPermutationOracles) Hd) {S : Type} (s₀ : S)
    (sim : Statement → StateT S ProbComp (Option Proof5))
    (simOracle : QueryImpl RandomPermutationOracles (StateT S ProbComp)) (ζ : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (A : MultiAdv5) (k Q : ℕ), QueryCostAtMost A reqCost k → QueryCostAtMost A piCost Q →
    Pr{let b ← pcsExperiment5Multi pcs A}[b = true] ≤
        Pr{let b ← idealExperiment5Multi s₀ sim simOracle A}[b = true] + ζ k Q ∧
      Pr{let b ← idealExperiment5Multi s₀ sim simOracle A}[b = true] ≤
        Pr{let b ← pcsExperiment5Multi pcs A}[b = true] + ζ k Q

end

end V5z.Multi
