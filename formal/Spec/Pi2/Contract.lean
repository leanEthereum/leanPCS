module

public import Spec.Pi2.Verifier
public import Spec.Pi2.Data.D8tCircuit
public import Spec.Pi2.Data.S32Circuit
public import Spec.Pi2.Data.Setup
public import Spec.Pi2.Data.D8tGraph
public import Spec.Pi2.Data.S32Graph
public import Spec.Evm.Run

/-!
# π2: the deployed contracts

The instances the PIOP contracts are built for (`contract::Instance`), at the reference shape (128 signatures, π1's
setup roots `SetupRoots::REFERENCE`: the deployment) and at the benchmark's (8 signatures, the committed proof's own
setup roots), for each fold: D8t's rows of 8 with the fold values, S32's rows of 32 with the block fold. The contract's
function is `Instance.verifyFrame` (`verifyFrame`); the deployed bytecode is `Evm.run` of its recorded graph
(`contract`; `Security.Contracts` states that the two agree).
-/

@[expose] public section

namespace Spec.Pi2

open LeanVM.Protocol.KeccakHash
open LeanVM.Semantics (KeccakState)

/-- **The deployed instance** of a fold: the reference shape. -/
def referenceInstance : Fold → Instance
  | .values => ⟨Data.d8tCircuit (), Data.setupD8t, Data.pi1Iv, Data.callsD8t⟩
  | .block => ⟨Data.s32Circuit (), Data.setupS32, Data.pi1Iv, Data.callsS32⟩

/-- The benchmark's instance of a fold: 8 signatures. -/
def bench8Instance : Fold → Instance
  | .values => ⟨Data.d8tCircuit8 (), Data.setupD8t8, Data.pi1Iv8, Data.callsD8t8⟩
  | .block => ⟨Data.s32Circuit8 (), Data.setupS32_8, Data.pi1Iv8, Data.callsS32_8⟩

/-- **The PIOP contract's function** of a fold at the deployment, over `π`: on `claim ‖ transcript`, the statement, or
`none` (`Instance.verifyFrameWith`). -/
def verifyFrameWith {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) (fold : Fold) (input : Bytes) :
    m (Option Bytes) :=
  (referenceInstance fold).verifyFrameWith π input

/-- The PIOP contract's function of a fold at the deployment, at the deployed chain. -/
def verifyFrame (fold : Fold) (input : Bytes) : Option Bytes :=
  Id.run (verifyFrameWith keccakPerm fold input)

/-- The contract's graph of a fold. -/
def Fold.graph : Fold → Evm.Graph
  | .values => Data.d8tGraph
  | .block => Data.s32Graph

/-- The contract's function of a fold (`Evm.run` of its graph). -/
def contract (fold : Fold) (input : Bytes) : Option Bytes := Evm.run fold.graph input

end Spec.Pi2

end
