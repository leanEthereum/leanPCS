module

public import VerifierCircuit.Proof.FinishWhirUClassesReachWhir
public import VerifierCircuit.Proof.FinishPoolPorts

/-! # Front words of the Merkle pool that reach the circuit

The Merkle openings of the pool extend the recording and keep each front word reaching a backed word. The path reads
leave the builder, the sponge and the front words unchanged.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
attribute [local instance] growthInvariant

/-- The path reads of the pool keep the front words reaching backed words. -/
theorem reaching_paths (sorted : List Nat) (height row : Nat) :
    WalkPost FrontReaches FrontReaches (Universal.Merkle.readPaths sorted height row) := by
  constructor; intro s b t u ps h run
  unfold Universal.Merkle.readPaths at run
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at run
  split at run
  · cases run; exact h
  obtain ⟨⟨sponge, front⟩, rfl⟩ : SameTranscript t u ∧ b = s := ⟨readPaths_transcript run, readPaths_builder run⟩
  exact ⟨sponge ▸ h.queue, sponge ▸ h.pending, fun i hi => sponge ▸ h.words i (front ▸ hi)⟩

/-- The Merkle openings of the pool extend the recording and keep the front words reaching backed words. -/
theorem poolOpeningsReach : OpeningsReach Universal.Merkle.openings where
  ports := ⟨fun pool tree positions rowWords fold hf =>
    open_ports pool tree positions rowWords fold hf,
    fun pool sizes => Pool.close_ports pool sizes⟩
  «open» pool tree positions rowWords fold hf :=
    let _ : PortActions Walk := preserving FrontReaches
    open_effect reachesRulesU.liftBuild reaching_paths pool tree positions rowWords fold hf

end VerifierCircuit.Proof
