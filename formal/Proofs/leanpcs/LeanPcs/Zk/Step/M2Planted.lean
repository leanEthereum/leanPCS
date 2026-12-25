module

public import LeanPcs.Zk.Step.M2Defs
public import LeanPcs.Zk.Step.MerkleDefs
public import LeanPcs.Zk.Shapes

/-!
# The planted leaves of the logged world are those of the masks

`prEvent_m2_le`: in the Merkle-lazy world on the honest table, the leaves of the planted trees
of the log are, in order, those of the first masks the commitment tries, so two of them are equal
(`M2`) with at most the probability that two leaves among those of all the masks are
(`PlantedCollide`).

* **The logged run** (`M2.run`) of a computation of the game, and what it plants (`M2.Plants`):
  the leaves it appends to those of the log, from every state. A computation that plants nothing
  is `M2.Quiet`.
* **The quiet computations are a monad** (`M2.QuietComp`), so what commutes with a monad morphism
  is quiet once its calls are: the sponge, the trees, the verifier's run.
* **The game**: nothing but the commitment plants leaves, and the commitment plants those of the
  first masks it tries (`M2.plants_lazyCommit`, `M2.plants_afterMasks`).
* **The masks of the game have the masks' law** (`M2.map_run_liftCoins`).
-/

@[expose] public section

namespace LeanPcs.Zk.M2

open LeanPcs.Natural (absorb_natural squeeze_natural absorbNonce_natural
  findNonceBelow_natural arrayMapM_natural claimSeedWith_natural oodPointWith_natural)

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier
open LeanPcs.WhirProver (Script findNonceBelow stackWordFast)
open LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

variable {α β : Type}

/-! ## The logged run -/

/-! ## What a computation plants -/

/-! ## The calls -/

/-! ## The coins -/

/-! ## The quiet computations, a monad -/

/-! ## The Merkle-lazy prover -/

/-- Steps of a proof that a computation plants nothing: the pieces, sequences and cases. -/
local macro "quiet_steps" : tactic => `(tactic| repeat' first
  | exact quiet_pure _
  | exact quiet_absorb _ _ _
  | exact quiet_squeeze _
  | exact quiet_absorbNonce _ _
  | exact quiet_findNonceBelow _ _ _
  | exact quiet_buildTreeH _ _
  | exact quiet_oodPointWith _ _
  | exact quiet_claimSeedWith _ _ _
  | exact quiet_verifyFoldsH _ _ _ _
  | exact quiet_lift _
  | exact quiet_forM _ (fun ⟨_, _⟩ ↦ quiet_program _ _) _
  | refine Quiet.bind ?_ fun _ ↦ ?_
  | split)

/-! ## The game -/

end LeanPcs.Zk.M2

namespace LeanPcs.Zk

open LeanPcs Spec.Field LeanPcs.Protocol
open OracleComp
open scoped ENNReal

end LeanPcs.Zk

end
