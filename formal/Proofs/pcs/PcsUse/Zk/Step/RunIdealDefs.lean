module

public import PcsUse.Zk.Step.FirstCoeff
public import PcsUse.Zk.Step.BadSplit
public import LeanVM.Pcs.Zk.Alg.BadCount
public import LeanVM.Protocol.FieldOracle
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import Common.FieldLaws
public import LeanVM.Pcs.Zk.Step.IdealOpening
public import PcsUse.Zk.Step.FreshOod
public import LeanVM.Pcs.Zk.Step.RunIdealDefs
public import LeanVM.Pcs.Zk.Step.RunIdealHit
public import LeanVM.Pcs.Zk.Step.RunIdealQueries

/-!
# The run against the ideal opening: the definitions

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanVM/Pcs/Zk/Step/RunIdealDefs.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`. The declarations that the
layout does not change are the vendored ones (`LeanVM.Pcs.Zk`), which this module imports.

What the comparison of the Merkle-lazy run on the honest table with the ideal opening
(`run_le_ideal`, `RunIdeal.lean`) is stated with, and its steps (`RunIdealSteps.lean`).

* **The events of the run** (`runHas`) and **the error terms** (`freshError`, `grindError`).
* **The states of the two random oracles**: their size with the simulator's rooted states
  (`Sized3`); the invariant of the simulator that the opening's first challenge needs (`SimInv`);
  the out-of-domain point of a root as edges of the simulator (`PointAt`); the seed of an opening
  as an edge (`SeedAt`); and the fresh start of an opening (`FreshStartAt`): every input of `π`
  that holds the first round message's constant coefficient beside the sponge's capacity is new
  and answered by `F` (`FreshF`).
* **The challenges of level `0` that a history is within** (`coinsOf`, `within_coinsOf`), and the
  law of the opened positions when every challenge is fresh (`zkQueries`).
* **The events of the strategy's histories** (`EvAtt`, `EvTail`), and an edge that holds the first
  round message at the opening's first challenge (`Hit`).
* **The error terms of the steps** (`invErr`, `plantErr`, `announceErr`, `hitErr`, `openErr`).
-/

@[expose] public section

-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout] [ZkLayoutFacts]

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanVM.Prover (prodRound grindTries)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## Events of the run -/

/-- **Whether the strategy's run has an event**, after the environment's choice and the state
it leaves: on an admitted layout the masks are drawn and the strategy on the table that `pick`
gives runs in the environment; the event is of the choice, the history of the run and the game's
own last state. Never on another layout. -/
noncomputable def runHas (pick : (n : Nat) → Vector K (ZkLayout.dataLen n) → Pick n)
    (event : (choice : EnvChoice) → GHistory choice.n → GameState choice.n → Prop)
    (c : EnvChoice × (RomSim × RomCache)) : ProbComp Prop :=
  if ZkLayout.Valid c.1.n c.1.logInvRate then
    masksLaw (c.1.n + 2) >>= fun masks ↦
      (fun y ↦ event c.1 y.1.transcript
          (Rpm.Free.Trace.finalState (GameState.start c.1.n, c.2) y.1).1) <$>
        (gameStrategy (pick c.1.n c.1.data) c.1.logInvRate masks).runTrace
          (gameEnv plainBase c.1) (GameState.start c.1.n, c.2)
  else pure False

/-! ## The error terms -/

/-! ## The states of the two random oracles -/

/-- The state of the environment of the game's moves: the game's own, the simulator's and the
cache of the two random oracles. -/
abbrev GState (n : Nat) : Type := GameState n × (RomSim × RomCache)

/-! ## The challenges a history is within -/

/-! ## The events of the strategy's histories -/

/-- **A bad opening after an accepted answer to `plant`** with the out-of-domain point `z`: the
history starts with an answer to `announce` that claims a value that is not the data's, or gives
another out-of-domain point, or the challenges of level `0` of the script's moves are in `B`. -/
def EvAtt {n : Nat} (data : Vector K (ZkLayout.dataLen n)) (B : Vector E n → List E → Level0Coins → Prop)
    (z : List E) : GHistory n → Prop
  | ⟨.announce _, some (p, v, z')⟩ :: τ =>
    v ≠ ZkLayout.value data p ∨ z ≠ z' ∨ B p z' (coinsOf (iopPart τ))
  | _ => False

/-- **A bad history of the strategy**: an answer to `plant` gives two points, or one that has not
`n + 2` coordinates; or the opening after the accepted one is bad (`EvAtt`). -/
def EvTail {n : Nat} (data : Vector K (ZkLayout.dataLen n)) (B : Vector E n → List E → Level0Coins → Prop) :
    GHistory n → Prop
  | ⟨.plant, z⟩ :: τ =>
    (z.1 ≠ z.2 ∨ z.1.length ≠ n + 2) ∨
      if (z.2.all fun x ↦ !inK x) = true then EvAtt data B z.1 τ else EvTail data B τ
  | _ => False

/-- **An edge holds the first round message at the opening's first challenge**: the step is the
answer `ε` to the script's `sample`, and an edge of the simulator after it has, in the first
three lanes of its input, the first round message's constant coefficient that the masks give on
the history at `ε` (`FirstCoeffHit`). -/
def Hit {n : Nat} (data : Vector K (ZkLayout.dataLen n)) (l : List (Vector K (2 ^ (n + 2))))
    (τ : GHistory n) (q : GMove n) (_ : GState n) (r : q.Answer) (st' : GState n) : Prop :=
  ∃ ε, sampleOf q r = some ε ∧ ∃ e ∈ st'.2.1.edges, FirstCoeffHit data l τ q (ε, headOf e.1)

/-! ## The error terms of the steps -/

end LeanPcs.Zk.Masked

end
