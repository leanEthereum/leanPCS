-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here: simulation-extractability of v5z in the programmable random-permutation model, the experiment.
import ZK5End.MultiEnd
import Soundness5.Security

/-!
# Simulation-extractability: the experiment

The adversary `B : SEAdv5` is given the index commitment and interleaves, as it likes, calls of the model's oracles
(coins, `π`, `π⁻¹`) with **simulation requests**: a statement (any statement, true or false, no witness), answered by
`simulator5` on it. Everything runs on one state of the simulator's model (`progOracle`: the lazily sampled
permutation with the programmed edges behind its own), from the empty state; the setup (the index's commitment) runs
first. The adversary outputs a statement and a proof; the verifier `verifier5` runs on them on the same state.

**What the extractor reads** (`seProg`'s record, `Sh`): the calls of `π` and `π⁻¹` made during the experiment — the
adversary's, the simulator's (its own calls of `π`, not its coins, fake tables or programmed edges) and the
verifier's — the first of each per direction, **except the calls answered by a programmed edge**, in order; and the
setup's Keccak-256 evaluations. A call is answered by a programmed edge when its input (for `π⁻¹`, its output) is a
programmed edge's and no earlier recorded call fixed it (the record keeps the programmed edges, `lay.V`, and the
recorded calls' answers, `lay.Lf`, `lay.Li`; this is the rule of `V5z.Multi.layerF`, the private emulation of the
programming). The extractor is `extractor5`, knowledge soundness's, on that record.

**The verifier's verdict is observed without the programming** (`touched`): the experiment records whether one of
the verifier's calls of `π` was answered by a programmed edge. The adversary wins (`BreaksSE5`) if the verifier
accepts, **none of its calls is answered by a programmed edge**, and the extractor finds no witness. No freshness is
asked: a simulated proof verifies only through programmed edges (its opened leaves), so returning one, or any proof
whose verification passes through the simulator's programming, does not win. This is simulation-extractability with
the challenge proof verified on the permutation's own edges (the model in which the programming is observable to
the verifier of the challenge proof); see `docs/membership/V5Z.md` §4.1 for why the fully programmable notion is not
reached by this reduction.

* `SESpec`, `SEAdv5`, `sePiCost`, `seReqCost`: the adversary's oracles, its type, its two costs;
* `seFlat`: the adversary with each request a mark and `simFree` (the simulator as a free program, `ZK5End.MultiFree`);
* `shadow`: the record of the calls (`Sh`), forwarding every query of the free program;
* `seProg`: the adversary, then the verifier, under the record; `seExperiment5`: the setup, then `seProg` in the
  simulator's world (`V5z.Multi.trueF`: `progOracle`, programming prepended);
* `BreaksSE5`, `SimulationExtractable5`.
-/

namespace V5z.SE

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient PcsQuotient.Transcript PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open V5z.Multi
open scoped ENNReal

set_option autoImplicit false

noncomputable section

/-! ### The adversary -/

/-- **Simulation requests**: a statement, answered by a simulated proof or `none`. -/
abbrev SimReqSpec : OracleSpec Statement := Statement →ₒ Option Proof5

/-- **The adversary's oracles**: the model's and simulation requests. -/
abbrev SESpec := RandomPermutationOracles + SimReqSpec

/-- **An adversary of simulation-extractability**: given the index commitment, an interactive computation of the
model's oracles and simulation requests, outputting a statement and a proof. -/
abbrev SEAdv5 : Type := Commitment → OracleComp SESpec (Statement × Proof5)

/-- The cost counting the calls of `π`, `π⁻¹` (coins and requests free). -/
def sePiCost : SESpec.Domain → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr _ => 0

/-- The cost counting the simulation requests. -/
def seReqCost : SESpec.Domain → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- The adversary's queries as free programs: the model's passed on, a request a mark and `simFree`. -/
def seFlatImpl : QueryImpl SESpec (OracleComp FSpec)
  | .inl q => rpoLift q
  | .inr stmt => markQ >>= fun _ ↦ simFree stmt

/-- **The adversary, flattened**: each request a mark and the simulator as a free program. -/
def seFlat {α : Type} (X : OracleComp SESpec α) : OracleComp FSpec α := simulateQ seFlatImpl X

/-! ### The record of the calls -/

/-- A recorded call: a query of `π` or `π⁻¹` and its answer. -/
abbrev PCall : Type := PermutationQuery KeccakState × KeccakState

/-- **The record**: the emulation's would-be state (`Layer`: recorded forward and inverse answers, programmed
edges), the recorded calls in order, and whether a call was answered by a programmed edge. -/
structure Sh where
  lay : Layer
  log : List PCall
  hit : Bool

/-- The empty record. -/
def Sh.empty : Sh := ⟨Layer.empty, [], false⟩

/-- **The record after one query and its answer.** A call of `π` at `x`: nothing if an earlier recorded forward call
fixed `x`; a hit if `x` is a programmed input; otherwise recorded. A call of `π⁻¹` likewise. A programming adds its
edges; coins and marks change nothing. -/
def shUpd (s : Sh) : (q : FSpec.Domain) → FSpec.Range q → Sh
  | .inl (.inl _), _ => s
  | .inl (.inr (.forward x)), y =>
      match forwardLookup s.lay.Lf x with
      | some _ => s
      | none => match forwardLookup s.lay.V x with
        | some _ => { s with hit := true }
        | none => { s with lay := { s.lay with Lf := (x, y) :: s.lay.Lf }, log := s.log ++ [(.forward x, y)] }
  | .inl (.inr (.inverse y)), x =>
      match inverseLookup s.lay.Li y with
      | some _ => s
      | none => match inverseLookup s.lay.V y with
        | some _ => { s with hit := true }
        | none => { s with lay := { s.lay with Li := (x, y) :: s.lay.Li }, log := s.log ++ [(.inverse y, x)] }
  | .inr (.inl V), _ => { s with lay := { s.lay with V := V ++ s.lay.V } }
  | .inr (.inr _), _ => s

/-- **The record**: every query forwarded unchanged, the record updated with its answer. -/
def shadow : QueryImpl FSpec (StateT Sh (OracleComp FSpec)) := fun q ↦
  StateT.mk fun s ↦ (fun u ↦ (u, shUpd s q u)) <$> (liftM (FSpec.query q) : OracleComp FSpec (FSpec.Range q))

/-! ### The experiment -/

/-- **An outcome of the adversary and the verifier**: the statement, the proof, the verdict, whether one of the
verifier's calls was answered by a programmed edge, the record of the calls. -/
structure SEOut where
  stmt : Statement
  proof : Proof5
  accepted : Bool
  touched : Bool
  log : List PCall

/-- **The adversary, then the verifier, under the record**, as a free program: the adversary flattened (`seFlat`),
the verifier (`verifier5`) on its output; the record runs throughout, its hit reset before the verifier. -/
def seProg (B : SEAdv5) (index : Commitment) : OracleComp FSpec SEOut := do
  let r₁ ← (simulateQ shadow (seFlat (B index))).run Sh.empty
  let r₂ ← (simulateQ shadow (simulateQ rpoLift (verifier5 queryPermutation index r₁.1.1 r₁.1.2))).run
    { r₁.2 with hit := false }
  return ⟨r₁.1.1, r₁.1.2, r₂.1, r₂.2.hit, r₂.2.log⟩

/-- An outcome of the experiment: the adversary's and the verifier's, and the setup's Keccak-256 evaluations. -/
abbrev SEOutcome5 : Type := SEOut × List (List UInt8 × Digest)

/-- **The simulation-extractability experiment**: from the simulator's empty state, the setup (the index's
commitment), then the adversary and the verifier (`seProg`) in the simulator's world (`trueF`: the model's calls by
`progOracle`, a programming prepended to the programmed edges): one state for the adversary's calls, the simulator's
and the verifier's. -/
def seExperiment5 (B : SEAdv5) : ProbComp SEOutcome5 :=
  (do
    let (tree, index) ← liftSim (setupWith5 queryPermutation)
    let o ← simulateQ trueF (seProg B index)
    return (o, Tree.evaluations tree)).run' simS₀

/-- A record as a transcript of the model's oracles. -/
def toLog (L : List PCall) : OracleQueryLog := L.map fun e ↦ ⟨.inr e.1, e.2⟩

/-- **The adversary wins**: the verifier accepts, none of its calls answered by a programmed edge, and the extractor
(`extractor5` on the setup's evaluations and the record) finds no witness of the statement. -/
def BreaksSE5 (z : SEOutcome5) : Prop :=
  z.1.accepted = true ∧ z.1.touched = false ∧
    ¬ ∃ w, extractor5 z.1.stmt z.2 (toLog z.1.log) z.1.proof = some w ∧ Relation z.1.stmt w

/-- **Simulation-extractability of v5z with error `ε k Q`**: every adversary of at most `k` simulation requests and
at most `Q` calls of `π`, `π⁻¹` (on every path, for every index) wins with probability at most `ε k Q`. -/
def SimulationExtractable5 (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (B : SEAdv5) (k Q : ℕ), (∀ index, QueryCostAtMost (B index) seReqCost k) →
    (∀ index, QueryCostAtMost (B index) sePiCost Q) →
    Pr{let z ← seExperiment5 B}[BreaksSE5 z] ≤ ε k Q

end

end V5z.SE
