module

public import Spec.Pi2.Contract
public import Spec.Pi2.Prover
public import Spec.Pi2.Data.D8tCircuit
public import Spec.Pi2.Data.S32Circuit
public import Spec.Pi2.Data.Setup
public import Spec.Pi1.Data.Shapes
public import Spec.Pi1.Data.Graph
public import Spec.Pi2.Compile

/-!
# The recursion's deployment

π1-rec4 under π2v10 (`crates/leanvm/rec`): for each fold (D8t's fold values, S32's sumcheck), the instance π2's PIOP
contract is built for (`Pi2.Instance`: the compiled circuit, its setup commitment of `σ`, π1's contract IV, π1's
claims the contract encodes), at the reference shape (128 signatures, π1's setup roots `SetupRoots::REFERENCE`:
deployed) and at the benchmark's (8 signatures). The IV is `keccak256("leanvm-rec-iv-v4" ‖ π1's contract IV ‖ the
setup's root ‖ its out-of-domain answer ‖ the circuit's digest ‖ log N)` (`prover::iv`).
-/

@[expose] public section

namespace Spec.Recursion

/-- The IV's tag (`leanvm-rec-iv-v4`). -/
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
def Deployment.pi1IvAgrees (d : Deployment) (programIv : Bytes) (pi1Setup : LeanPcs.Commitment) : Bool :=
  Pi1.contractIv d.pi1Shape programIv pi1Setup == d.inst.pi1Iv

/-- The PIOP contract's function of the deployment (`Pi2.Instance.verifyFrame`). -/
def Deployment.verifyFrame (d : Deployment) (input : Bytes) : Option Bytes := d.inst.verifyFrame input

/-- **The reference deployment** of a fold (128 signatures): the deployed contracts. -/
def reference (fold : Pi2.Fold) : Deployment := ⟨Pi1.Data.reference, fold, Pi2.referenceInstance fold⟩

/-- The benchmark's deployment of a fold (8 signatures, the committed proof's setup roots). -/
def bench8 (fold : Pi2.Fold) : Deployment := ⟨Pi1.Data.bench8, fold, Pi2.bench8Instance fold⟩

end Spec.Recursion

end
