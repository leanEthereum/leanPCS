module

public import Spec.Pi2.Contract
public import Spec.Pi2.Prover
public import Spec.Pi1.Data.Graph8
public import Spec.Pi2.Data.D8tCircuit
public import Spec.Pi2.Data.S32Circuit
public import Spec.Pi2.Data.Setup
public import Spec.Pi1.Data.Shapes
public import Spec.Pi1.Data.Graph
public import Spec.Pi2.Compile

/-!
# The recursion's deployment

π1-rec4 under π2 (`crates/leanvm/rec`): for each fold (D8t's fold values, S32's block fold), the instance π2's PIOP
contract is built for (`Pi2.Instance`: the compiled circuit, its setup commitment of `σ`, π1's contract IV, π1's
claims the contract encodes), at the reference shape (128 signatures, π1's setup roots `SetupRoots::REFERENCE`:
deployed) and at the benchmark's (8 signatures). The IV is the chain's state (`Spec.Chain`) of
`"leanvm-rec-iv-v7" ‖ π1's contract IV ‖ the setup's root ‖ its out-of-domain answer ‖ the circuit's digest ‖ log N`
(`prover::iv`).
-/

@[expose] public section

namespace Spec.Recursion

/-- The IV's tag (`leanvm-rec-iv-v7`). -/
def ivTag : Bytes := Pi2.ivTag

/-- **A deployment**: π1's shape, π2's fold and the instance of its contract. -/
structure Deployment where
  pi1Shape : Pi1.Shape
  fold : Pi2.Fold
  inst : Pi2.Instance
  deriving Inhabited

/-- The deployment's IV (`prover::iv`, `Pi2.Instance.iv`): it binds π1's contract IV, the setup, the circuit (its
digest hashes the row width) and `log N`. -/
def Deployment.iv (d : Deployment) : Bytes := d.inst.iv

/-- π1's contract IV of the deployment is the one π1's verifier derives at its shape, program IV and setup
(`Pi1.contractIv`), as an evaluable check. -/
def Deployment.pi1IvAgrees (d : Deployment) (programIv : Bytes) (pi1Setup : Spec.LeanPcs.Commitment) : Bool :=
  Pi1.contractIv d.pi1Shape programIv pi1Setup == d.inst.pi1Iv

/-- **π2's compiled circuit at π1's shape, program IV and setup commitment** (the compiler's form, with the claims the
contract encodes): π1's verifier recorded at the shape and setup (`Pi1.record`), compiled in the fold's rows with
π1's contract IV (`Pi1.contractIv`). -/
def layoutAt (fold : Pi2.Fold) (pi1Shape : Pi1.Shape) (programIv : Bytes) (pi1Setup : Spec.LeanPcs.Commitment) :
    Pi2.Layout.Circuit :=
  Pi2.compileLayout fold.rows (Pi1.record pi1Shape pi1Setup) (Pi1.contractIv pi1Shape programIv pi1Setup)

/-- **π2's circuit at π1's shape, program IV and setup commitment** (`compile::pi2`, then `adapt`): what π2's setup
commits (`Pi2.setupWords`). -/
def circuitAt (fold : Pi2.Fold) (pi1Shape : Pi1.Shape) (programIv : Bytes) (pi1Setup : Spec.LeanPcs.Commitment) :
    Pi2.Circuit :=
  Pi2.adapt (layoutAt fold pi1Shape programIv pi1Setup)

/-- **π2's instance at π1's shape, program IV and setup commitment, and π2's setup commitment** (`Instance::new`):
the circuit `circuitAt`, the setup, π1's contract IV, π1's claims the contract encodes. The games run the contract of
this instance at the setups they commit; the deployed instances are its values at the deployed constants
(`instanceAgrees`, evaluated). -/
def instanceAt (fold : Pi2.Fold) (pi1Shape : Pi1.Shape) (programIv : Bytes) (pi1Setup pi2Setup :
    Spec.LeanPcs.Commitment) :
    Pi2.Instance :=
  let layout := layoutAt fold pi1Shape programIv pi1Setup
  ⟨Pi2.adapt layout, pi2Setup, Pi1.contractIv pi1Shape programIv pi1Setup, layout.calls⟩

/-- The PIOP contract's function of the deployment (`Pi2.Instance.verifyFrame`). -/
def Deployment.verifyFrame (d : Deployment) (input : Bytes) : Option Bytes := d.inst.verifyFrame input

/-- **The reference deployment** of a fold (128 signatures): the deployed contracts. -/
def reference (fold : Pi2.Fold) : Deployment := ⟨Pi1.Data.reference, fold, Pi2.referenceInstance fold⟩

/-- The benchmark's deployment of a fold (8 signatures, the committed proof's setup roots). -/
def bench8 (fold : Pi2.Fold) : Deployment := ⟨Pi1.Data.bench8, fold, Pi2.bench8Instance fold⟩

/-- **The deployed instances are the compiler's** (evaluated by `pi2-circuit-diff deployed`): the circuit π2's
compiler makes of π1's recorded graph as the Rust records it (`Pi1.Data.graph`, `Pi1.Data.graph8`), with π1's
contract IV, is the generated one, and so are the claims the contract encodes; π1's contract IV is
`Pi1.contractIv` of the deployment's shape, program IV (`Pi1.Data.programIv`) and setup. -/
def instanceAgrees (d : Deployment) (graph : Pi1.Graph) (pi1Setup : Spec.LeanPcs.Commitment) : Bool :=
  let layout := Pi2.compileLayout d.fold.rows graph d.inst.pi1Iv
  d.pi1IvAgrees Pi1.Data.programIv pi1Setup && Pi2.adapt layout == d.inst.circuit && layout.calls == d.inst.pi1Calls

/-- The deployments' checks: both folds, at the reference shape (π1's setup `Pi1.Data.setupReference`) and the
benchmark's (`Pi1.Data.setupBench8`). A function of `()`: a compiled constant would be evaluated when every program
importing this module starts. -/
def deploymentsAgree (_ : Unit) : List (String × Bool) :=
  [("D8t", Pi2.Fold.values), ("S32", Pi2.Fold.block)].flatMap fun (label, fold) ↦
    [(s!"{label} at 128 signatures", instanceAgrees (reference fold) Pi1.Data.graph Pi1.Data.setupReference),
      (s!"{label} at 8 signatures", instanceAgrees (bench8 fold) Pi1.Data.graph8 Pi1.Data.setupBench8)]

end Spec.Recursion

end
