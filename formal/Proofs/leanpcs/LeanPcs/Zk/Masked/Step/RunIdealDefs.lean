module

public import LeanPcs.Zk.Masked.Step.FirstCoeff
public import LeanPcs.Zk.Masked.Step.BadSplit
public import LeanPcs.Zk.Alg.Conds
public import LeanPcs.Zk.Alg.Count
public import LeanVM.Protocol.FieldOracle
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import Common.FieldLaws
public import LeanPcs.Zk.Step.IdealOpening
public import LeanPcs.Zk.Step.RunIdealDefs
public import LeanPcs.Zk.Step.RunIdealHit
public import LeanPcs.Zk.Step.RunIdealQueries

/-!
# The run against the ideal opening: the definitions

The step in any masked layout (`ZkLayout`) and environment; its declarations that read neither are
`LeanPcs.Zk`'s, which this module imports.

What the comparison of the Merkle-lazy run on the honest table with the ideal opening
(`run_le_ideal`, `RunIdeal.lean`) is stated with, and its steps (`RunIdealSteps.lean`).

* **The events of the run** (`runHas`) and **the error terms** (`freshError`, `grindError`).
* **The states of the two random oracles**: their size with the simulator's rooted states
  (`Sized3`); the invariant of the simulator that the opening's first challenge needs (`SimInv`);
  the seed of an opening as an edge (`SeedAt`); and the fresh start of an opening
  (`FreshStartAt`): every input of `π` that holds the first round message's coefficient of `X²`
  beside the sponge's capacity is new and answered by `F` (`FreshF`).
* **The challenges of level `0` that a history is within** (`coinsOf`, `within_coinsOf`), and the
  law of the opened positions when every challenge is fresh (`zkQueries`).
* **The events of the strategy's histories** (`EvAtt`, `EvTail`), and an edge that holds the first
  round message once the commitment is announced (`Hit`).
* **The error terms of the steps** (`invErr`, `plantErr`, `announceErr`, `hitErr`, `openErr`).
-/

@[expose] public section

namespace LeanPcs.Zk.Masked

variable {L : ZkLayout}

open Spec.LeanPcs LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol LeanVM.Protocol
  LeanVM.Protocol.KeccakHash
  LeanPcs.Field LeanPcs.Protocol.Compile LeanVM.Protocol.Verifier LeanPcs.Protocol.Rpm
open OracleComp OracleSpec
open scoped ENNReal

/-! ## Events of the run -/

/-- **Whether the strategy's run has an event**, after the environment's choice and the state
it leaves: on an admitted layout the masks are drawn and the strategy on the table that `pick`
gives runs in the environment; the event is of the choice, the history of the run and the game's
own last state. Never on another layout. -/
noncomputable def runHas (pick : (n : Nat) → Vector K (L.dataLen n) → Pick n)
    (event : (choice : EnvChoice L) → GHistory choice.n → GameState choice.n → Prop)
    (c : EnvChoice L × (RomSim × RomCache)) : ProbComp Prop :=
  if L.Valid c.1.n c.1.logInvRate then
    masksLaw (c.1.n + 2) >>= fun masks ↦
      (fun y ↦ event c.1 y.1.transcript
          (Rpm.Free.Trace.finalState (GameState.start c.1.n, c.2) y.1).1) <$>
        (gameStrategy L (pick c.1.n c.1.data) c.1.logInvRate masks).runTrace
          (gameEnv plainBase c.1) (GameState.start c.1.n, c.2)
  else pure False

/-! ## The states of the two random oracles -/

/-- The state of the environment of the game's moves: the game's own, the simulator's and the
cache of the two random oracles. -/
abbrev GState (n : Nat) : Type := GameState n × (RomSim × RomCache)

/-! ## The events of the strategy's histories -/

variable (L) in
/-- **A bad opening after the answer to `plant`**: the history starts with an answer to
`announce` that claims a value that is not the data's, or the challenges of level `0` of the
script's moves are in `B`. -/
def EvAtt {n : Nat} (data : Vector K (L.dataLen n)) (B : Vector E n → Level0Coins → Prop) :
    GHistory n → Prop
  | ⟨.announce, some (p, v)⟩ :: τ => v ≠ L.value data p ∨ B p (coinsOf (iopPart τ))
  | _ => False

variable (L) in
/-- **A bad history of the strategy**: the opening after the answer to `plant` is bad
(`EvAtt`). -/
def EvTail {n : Nat} (data : Vector K (L.dataLen n)) (B : Vector E n → Level0Coins → Prop) :
    GHistory n → Prop
  | ⟨.plant, _⟩ :: τ => EvAtt L data B τ
  | _ => False

variable (L) in
/-- **An edge holds the first round message once the commitment is announced**: the step is the
answer `pv` to `announce`, and an edge of the simulator after it has, in the lanes `4` to `6` of its
input, the first round message's coefficient of `X²` that the masks give at `pv`
(`FirstCoeffHit`). -/
def Hit {n : Nat} (data : Vector K (L.dataLen n)) (l : Vector K (2 ^ (n + 2)))
    (τ : GHistory n) (q : GMove n) (_ : GState n) (r : q.Answer) (st' : GState n) : Prop :=
  ∃ pv, announceOf q r = some pv ∧ ∃ e ∈ st'.2.1.edges, FirstCoeffHit L data l τ q (pv, secondOf e.1)

end LeanPcs.Zk.Masked

end
