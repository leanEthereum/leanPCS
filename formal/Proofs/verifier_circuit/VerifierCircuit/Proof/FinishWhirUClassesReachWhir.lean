module

public import VerifierCircuit.Proof.FinishWhirUClassesReach
public import VerifierCircuit.Proof.FinishWhirUPortsLast

/-! # Front words of WHIR that reach the circuit through gates

WHIR of a range keeps each front word reaching a backed word through the gates of the builder, for any hints. The
Merkle openings enter as `OpeningsReach`: they extend the recording and keep the front words reaching.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Whir (FoldState Openings)
attribute [local instance] growthInvariant

/-- The Merkle openings extend the recording and keep the front words reaching backed words, for each fold that
extends the recording. -/
structure OpeningsReach (merkle : Openings) : Prop where
  ports : OpeningsPorts growthInvariant merkle
  «open» (pool : merkle.Pool) (tree : Universal.Merkle.Tree) (positions : List Val) (rowWords : OneHot)
    (fold : List Word → Build Val) : (∀ ws, @KeepsPorts growthInvariant _ (fold ws)) →
    WalkPost FrontReaches FrontReaches (merkle.open pool tree positions rowWords fold)

/-- WHIR keeps each front word reaching a backed word through the gates, for any hints. -/
theorem verifyWhirU_reaches {merkle : Openings} (h : OpeningsReach merkle) (opening : Universal.Opening)
    (basis : ∀ p, @KeepsPorts growthInvariant _ (opening.basis p)) :
    WalkPost FrontReaches FrontReaches (Universal.Whir.verifyWhir merkle opening) := by
  have grows : PortsKept (Transcript.nextScalars 4) := keepPorts_list _ fun _ => scalar_ports
  let _ : PortActions Walk := preserving FrontReaches
  have reads : PortsKept (Transcript.nextScalars 4) := keepPorts_list _ fun _ => reachesRulesU.scalar
  refine verifyWhirU_effect (rules := reachesRulesU) (fun sel => ?_) (fun sel => grindCheckIf_reaches sel _)
    (fun pool tree _ _ _ _ hf => ?_) h.ports.close opening basis
  · exact switched_reaches sel _ grows reads fun a => Mux.list_ports (fun x y => Mux.val_ports x sel y) a _
  · exact switched_reaches tree.active _ (h.ports.open _ _ _ _ _ _ hf) (h.open _ _ _ _ _ _ hf) fun a =>
      Mux.prod_ports (Mux.list_ports fun x y => Mux.val_ports x _ y) (fun x _ => PortActions.pure x) a _

end VerifierCircuit.Proof
