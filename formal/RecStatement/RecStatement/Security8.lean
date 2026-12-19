-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. π2v8's setup (`σ` alone), contract and experiment,
-- `Security7.lean`'s for π2v8 (`docs/night/rgas2.md` §2).
import RecStatement.Security7
import RecStatement.Verifier8

/-!
# π2v8's setup, contract and experiment

The setup commits `σ`'s `B` coefficients alone (`Pi2Circuit.setupStack8`, `2^m` words, `stackVars8`); the contract
(`contract8With`) is `contract7With` with π2v8's verifier (`runWith8`) and six claims (π1's three, then `W`, the setup at `t`'s
digits, `Q`; `pcsCalls7` writes them, the setup's from `Reduced7.setup`); the experiment `recSoundnessExperiment8`
over the setup `setupTreesWith8`.
-/

namespace RecStatement

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec Common
open scoped ENNReal

/-- **The setup's table for π2v8**: the basis-`B` coefficients of `σ`'s points (`2^m` words). -/
def Pi2Circuit.setupStack8 (c : Pi2Circuit) : Array K :=
  UniStatement.bCoefficients c.circuit.logN (Array.ofFn (n := 2 ^ c.circuit.logN) fun i ↦
    UniStatement.point (c.sigma i.val))

section With

variable {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)

/-- **π2v8's setup tree** over `F`. -/
def Pi2Circuit.setupTreeWith8 (c : Pi2Circuit) : m LeanVM.Prover.Tree :=
  PcsQuotient.commitWith F (stackVars8 c.circuit.logN).2.2 c.setupStack8

/-- **π2v8's setup's out-of-domain answer** at a root. -/
def Pi2Circuit.setupOod8 (c : Pi2Circuit) (root : Digest) : E :=
  let vars := (stackVars8 c.circuit.logN).2.2
  let words := c.setupStack8.toList.map ofK
  UniStatement.multilinearEval (words ++ List.replicate (2 ^ vars - words.length) 0)
    (WhirBridge.Pcs.oodPoint vars root).toList

/-- **The setup** over `F` for π2v8. -/
def RecDeployment.setupTreesWith8 (D : RecDeployment) : m RecSetupTrees := do
  let t1 ← UniKeccak.setupTreeKWith F D.pi1
  let r1 := D.pi1.setupRoots t1
  let t2 ← (D.circuitAt r1).setupTreeWith8 F
  return ⟨t1, t2, r1.fOod, (D.circuitAt r1).setupOod8 t2.root⟩

/-- **The contract of π2v8** over `F`. -/
noncomputable def RecDeployment.contract8With (D : RecDeployment) (roots : RecSetupRoots) (input : Vector UInt8 32)
    (proof : RecProof) : m (Bool × List (List (List UInt8))) := do
  let c := D.circuitAt roots.pi1
  let iv ← D.ivWith7 F roots
  let o ← runWith8 F (Spec8.of c) iv input.toList (frameOf proof.pi1Claims) proof.stream
  match o.result with
  | .error _ => return (false, [])
  | .ok r =>
    if !o.accepts then return (false, []) else
    let enc := pcsCalls7 c.circuit (pi1CallsWith D.pi1Calls roots.pi1) (digestBytes roots.pi2) roots.pi2Ood
      proof.stream r
    if !encodedDeclared c.circuit (enc.take D.pi1Calls.length) proof.pi1Claims then return (false, []) else
    let calls := proof.pi1Claims ++ enc.drop D.pi1Calls.length
    if calls.length ≠ 6 then return (false, calls) else
    let mut ok := true
    for (words, p) in calls.zip proof.openings7 do
      ok := ok && (← pcsOpenWords F words p)
    return (ok, calls)

end With

/-- **π2v8's knowledge-soundness experiment.** -/
noncomputable def recSoundnessExperiment8 (D : RecDeployment) (A : RecAdversary) : ProbComp RecOutcome2 :=
  runWithRandomPermutation do
    let trees ← D.setupTreesWith8 queryPermutation
    let (z, transcript) ← (simulateQ loggedOracles (A trees.roots)).run []
    let (accepted, calls) ← D.contract8With queryPermutation trees.roots z.1 z.2
    return ((z, accepted), trees.evaluations, transcript, trees.roots, calls)

/-- **π2v8's part**: the explicit extractor, error `ε2 Q`. -/
def RecKnowledgeSoundness28 (D : RecDeployment) (ε2 : ℕ → ℝ≥0∞) : Prop :=
  ∀ (A : RecAdversary) (Q : ℕ), (∀ roots, QueryCostAtMost (A roots) permutationCallCost Q) →
    Pr{let z ← recSoundnessExperiment8 D A}[RecBreaksKnowledgeSoundness2 D (recExtractor2 D) z] ≤ ε2 Q

end RecStatement
