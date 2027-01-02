module

public import VerifierCircuit.Proof.FinishMerklePorts
public import VerifierCircuit.Proof.FinishUPortsSizes
public import Spec.VerifierCircuit.Universal.Merkle

/-! # Ports of the Merkle pool

Each operation of the pool and of one opening keeps the relation of each builder invariant, and so the public ports
and the growth of the recording (`growthInvariant`). The hash of a unit and of a leaf needs `PermutationInvariant`,
and the shuffles of `Pool.close` and of an opening need `ShuffleInvariant`.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit.Universal.Merkle

variable [inv : BuilderInvariant]

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem Hint.of_ports (record : Val × Val) : PortsKept (Hint.of record) := by
  unfold Hint.of; repeat port_step

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem Claim.record_ports (c : Claim) : PortsKept c.record := by unfold Claim.record; repeat port_step

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem Pool.give_ports (p : Pool) (c : Claim) : PortsKept (p.give c) :=
  PortActions.bind (Claim.record_ports c) fun _ => PortActions.pure _

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem Pool.take_ports (p : Pool) (c : Claim) : PortsKept (p.take c) :=
  PortActions.bind (Claim.record_ports c) fun _ => PortActions.pure _

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem Pool.unit_ports [PermutationInvariant inv] (p : Pool) (node : Node) : PortsKept (p.unit node) := by
  unfold Pool.unit
  repeat first
    | with_reducible apply merkleHash_ports | with_reducible apply Pool.give_ports
    | with_reducible apply Pool.take_ports | port_step

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem Pool.free_ports (p : Pool) (hint : Hint) : PortsKept (p.free hint) := by
  unfold Pool.free; repeat first | with_reducible apply Pool.give_ports | port_step

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem Pool.sink_ports (p : Pool) (hint : Hint) : PortsKept (p.sink hint) := by
  unfold Pool.sink; repeat first | with_reducible apply Pool.take_ports | port_step

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem Pool.close_ports [PermutationInvariant inv] [ShuffleInvariant inv] (p : Pool) (sizes : Sizes) :
    PortsKept (p.close sizes) := by
  unfold Pool.close
  repeat first
    | with_reducible apply Pool.unit_ports | with_reducible apply Pool.free_ports
    | with_reducible apply Pool.sink_ports | with_reducible apply shuffle_ports
    | with_reducible apply Hint.of_ports | port_step

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem leaf_ports (path : LeanVM.Protocol.Compile.Opening) (rowWords : OneHot) :
    PortsKept (leaf path rowWords) := by
  unfold leaf
  repeat port_step

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem buildPlan_ports (o : OneHot) : PortsKept (buildPlan o) := by
  unfold buildPlan planBlock
  repeat first | with_reducible apply OneHot.mask_ports | port_step

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem laneGate_ports (m : Val) (x : Word) (p : Val) : PortsKept (laneGate m x p) := by
  unfold laneGate
  repeat first | port_step | exact KeepsPorts.gate _ _ _

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem inputAt_ports (p : Plan) (row : List Word) (b : Block) (i : Nat) (j : Fin 17) :
    PortsKept (inputAt p row b i j) := by
  unfold inputAt
  dsimp only
  repeat first | with_reducible apply laneGate_ports | port_step

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem fixEnd_ports (p : Plan) (b : Block) (i : Nat) (v : Vector Word 17) : PortsKept (fixEnd p b i v) := by
  unfold fixEnd
  repeat first | with_reducible apply laneGate_ports | port_step

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem selectedInputs_ports (p : Plan) (row : List Word) (b : Block) (i : Nat) :
    KeepsPorts ((Vector.finRange 17).mapM (inputAt p row b i)) :=
  keepPorts_vec _ (inputAt_ports p row b i)

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem merkleDigest_ports (a : Val × Val) : KeepsPorts (Spec.VerifierCircuit.Merkle.digest a) :=
  (limbs_ports _).bind fun _ => (limbs_ports _).bind fun _ => KeepsPorts.pure _

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem selectedRound_ports [PermutationInvariant inv] (p : Plan) (row : List Word) (a : Acc) (x : Block × Nat) :
    KeepsPorts (round p row a x) :=
  (selectedInputs_ports _ _ _ _).bind fun v => (fixEnd_ports _ _ _ v).bind fun input =>
  (absorbBlock_ports _ input).bind fun _ => (KeepsPorts.mul _ _).bind fun _ =>
  (KeepsPorts.add _ _).bind fun _ => (KeepsPorts.mul _ _).bind fun _ =>
  (KeepsPorts.add _ _).bind fun _ => KeepsPorts.pure _

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem selectedRounds_ports [PermutationInvariant inv] (p : Plan) (row : List Word) (a : Acc)
    (bs : List (Block × Nat)) : KeepsPorts (bs.foldlM (round p row) a) :=
  keepPorts_fold (m := Build) bs a (f := round p row) (selectedRound_ports p row)

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem hashSelected_ports [PermutationInvariant inv] (p : Plan) (row : List Word) :
    PortsKept (hashSelected p row) :=
  (selectedRounds_ports p row _ _).bind fun a => merkleDigest_ports a.2

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem prepare_ports (o : OneHot) : PortsKept (Universal.Merkle.prepare o) := by
  unfold Universal.Merkle.prepare
  split
  · port_step
  · repeat first | with_reducible apply buildPlan_ports | port_step

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem hashPrefix_ports [PermutationInvariant inv] (q : Option Plan) (ws : List Word) :
    PortsKept (hashPrefix q ws) := by
  cases q with
  | none => exact merkleHash_ports ws
  | some p => exact hashSelected_ports p ws

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem opening_ports [PermutationInvariant inv] [ShuffleInvariant inv] (pool : Pool) (tree : Tree)
    (queries : List Val) (entries : List Entry) (rowWords : OneHot) (fold : List Word → Build Val)
    (hf : ∀ ws, PortsKept (fold ws)) : PortsKept (opening pool tree queries entries rowWords fold) := by
  unfold opening
  repeat first
    | with_reducible apply hf | with_reducible apply leaf_ports | with_reducible apply prepare_ports
    | with_reducible apply hashPrefix_ports | with_reducible apply OneHot.select_ports
    | with_reducible apply assertEqIf_ports | with_reducible apply mux_ports
    | with_reducible apply Pool.give_ports | with_reducible apply Pool.take_ports | with_reducible apply shuffle_ports
    | port_step

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem readPaths_ports (sorted : List Nat) (height row : Nat) :
    PortsKept (Universal.Merkle.readPaths sorted height row) := by
  unfold Universal.Merkle.readPaths; repeat first | with_reducible apply paths_ports | port_step

section
variable [act : PortActions Walk] (liftB : ∀ {α : Type} {f : Build α}, PortsKept f → PortsKept (liftM f : Walk α))
  (readPaths : ∀ sorted height row, PortsKept (Universal.Merkle.readPaths sorted height row))
include liftB readPaths

set_option linter.concreteInstances false in -- Callers select the invariant and walk actions locally.
/-- The entries keep each walk action that keeps the lifted builder steps and the path reads. -/
theorem entries_effect (pool : Pool) (tree : Tree) (queries : List Val) (rowWords : Nat) :
    PortsKept (entries pool tree queries rowWords) := by
  unfold entries
  repeat first
    | with_reducible apply readPaths | exact liftB (keepPorts_option _) | exact liftB (keepPorts_valValue _)
    | exact PortActions.pure _ | port_step

set_option linter.concreteInstances false in -- Callers select the invariant and walk actions locally.
theorem open_effect [PermutationInvariant inv] [ShuffleInvariant inv] (pool : Pool) (tree : Tree)
    (queries : List Val) (rowWords : OneHot) (fold : List Word → Build Val)
    (hf : ∀ ws, PortsKept (fold ws)) : PortsKept («open» pool tree queries rowWords fold) :=
  PortActions.bind (entries_effect liftB readPaths ..) fun _ => liftB (opening_ports _ _ _ _ _ _ hf)

end

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem open_ports [PermutationInvariant inv] [ShuffleInvariant inv] (pool : Pool) (tree : Tree)
    (queries : List Val) (rowWords : OneHot) (fold : List Word → Build Val)
    (hf : ∀ ws, PortsKept (fold ws)) : PortsKept («open» pool tree queries rowWords fold) :=
  open_effect keepPorts_lift readPaths_ports pool tree queries rowWords fold hf

end VerifierCircuit.Proof
