-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. π2v7's contract and knowledge-soundness experiment
-- (`docs/night/rlcvp.md`): `Calls.lean`'s `pcsCalls` and `Security.lean`'s `contractWith`, `recSoundnessExperiment2` for π2v7.
import RecStatement.Security
import RecStatement.Calls
import RecStatement.Verifier7

/-!
# π2v7's contract and its knowledge-soundness experiment

The contract (`RecDeployment.contract7With`): π2v7's verifier (`runWith7`) on the calldata and the frame words, its
verdict, then **six** claims: π1's three as the frame declares them, then π2's three word for word (`pcsCalls7`: `W`'s,
the setup's, `Q`'s, each decoded and opened). A proof carries the openings of π1's three and `W`'s, the setup's and `Q`'s;
its field `qPush` (π2v4's second claim on `Q`) is unused. The experiment is `recSoundnessExperiment2`'s with this
contract: the same outcome type, so `RecBreaksKnowledgeSoundness2` and `recExtractor2` apply unchanged (the extractor reads
`W`'s committed word and π1's declared claims, not the verifier).
-/

namespace RecStatement

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec Common
open scoped ENNReal

/-- **A word of π1's calls** (π2v7's reduction). -/
def callWord7 (reads : List Read) (stream : Array UInt8) (r : Reduced7) : CallWord → List UInt8
  | .const w => w
  | .root i => streamWord stream ((rootsAt reads).getD i 0)
  | .element i => UniStatement.elementWord (r.scalars.getD ((elementIndices reads).getD i 0) 0)
  | .pair e c =>
    let pp := r.pairPoints.getD ((elementIndices reads).getD e 0) (0, 0)
    UniStatement.elementWord (if c = 0 then pp.1 else pp.2)

/-- **The claims the contract encodes**, word for word, in order: π1's it encodes, then `W`'s, the setup's, `Q`'s. -/
def pcsCalls7 (c : Circuit) (pi1 : List (List CallWord)) (setupRoot : List UInt8) (setupOod : E)
    (stream : Array UInt8) (r : Reduced7) : List (List (List UInt8)) :=
  let at' := rootsAt c.reads
  let n := rootReads c.reads
  let wHead := [streamWord stream (at'.getD n 0), UniStatement.elementWord r.oods.1]
  let qHead := [streamWord stream (at'.getD (n + 1) 0), UniStatement.elementWord r.oods.2]
  pi1.map (·.map (callWord7 c.reads stream r)) ++
    [wHead ++ claimWords r.witness,
     [setupRoot, UniStatement.elementWord setupOod] ++ claimWords r.setup,
     qHead ++ claimWords r.quotient]

/-- π2v7's openings: π1's three, `W`'s, the setup's, `Q`'s. -/
def RecProof.openings7 (p : RecProof) : List Compile.Proof := [p.c1, p.c2, p.f, p.w, p.setup, p.qId]

section With

variable {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)

/-- **π2v7's IV** over `F`. -/
def RecDeployment.ivWith7 (D : RecDeployment) (roots : RecSetupRoots) : m (List UInt8) := do
  let c := D.circuitAt roots.pi1
  let digest ← c.digestWith F
  RecStatement.ivWith7 F (D.pi1IvAt roots.pi1) (digestBytes roots.pi2) roots.pi2Ood digest c.circuit.logN

/-- **The contract of π2v7** over `F`: the verdict, and the claims' words (none if the verifier rejects). -/
def RecDeployment.contract7With (D : RecDeployment) (roots : RecSetupRoots) (input : Vector UInt8 32)
    (proof : RecProof) : m (Bool × List (List (List UInt8))) := do
  let c := D.circuitAt roots.pi1
  let iv ← D.ivWith7 F roots
  let o ← runWith7 F (Spec7.of c.circuit) iv input.toList (frameOf proof.pi1Claims) proof.stream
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

/-- **π2v7's knowledge-soundness experiment**: the setup over `π`, the adversary given its roots, then the contract
of π2v7 over `π`. -/
noncomputable def recSoundnessExperiment7 (D : RecDeployment) (A : RecAdversary) : ProbComp RecOutcome2 :=
  runWithRandomPermutation do
    let trees ← D.setupTreesWith queryPermutation
    let (z, transcript) ← (simulateQ loggedOracles (A trees.roots)).run []
    let (accepted, calls) ← D.contract7With queryPermutation trees.roots z.1 z.2
    return ((z, accepted), trees.evaluations, transcript, trees.roots, calls)

/-- **π2v7's knowledge soundness for the extractor `ext`**, error `ε2 Q`. -/
def RecKnowledgeSoundness2With7 (D : RecDeployment) (ext : RecExtractor2) (ε2 : ℕ → ℝ≥0∞) : Prop :=
  ∀ (A : RecAdversary) (Q : ℕ), (∀ roots, QueryCostAtMost (A roots) permutationCallCost Q) →
    Pr{let z ← recSoundnessExperiment7 D A}[RecBreaksKnowledgeSoundness2 D ext z] ≤ ε2 Q

/-- **π2v7's part**: the explicit extractor `recExtractor2`, error `ε2 Q`. -/
def RecKnowledgeSoundness27 (D : RecDeployment) (ε2 : ℕ → ℝ≥0∞) : Prop :=
  RecKnowledgeSoundness2With7 D (recExtractor2 D) ε2

end RecStatement
