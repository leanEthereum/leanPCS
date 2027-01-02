module

public import VerifierCircuit.Proof.FinishBitInputs
public import VerifierCircuit.Proof.FinishSpongeInputs
import VerifierCircuit.Proof.FinishPublic

@[expose] public section
namespace VerifierCircuit.Proof

open Spec.VerifierCircuit LeanVM.Protocol.KeccakHash
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Parameters (keccakRC keccakRho keccakPi)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

private theorem exposed {s : Builder} {w : Word} (hw : w < s.values.size) :
    ReadyStep s (Word.expose w) (fun _ _ => True) := by
  constructor; rintro ⟨⟩ t hs r
  exact ⟨expose_ready hs (hs.allocated.size ▸ hw) r,by cases r; rfl,trivial⟩

private theorem laneStep (bytes : Vector UInt8 32) (k : Fin 4) (s : Builder) :
    ReadyStep s (publicLane bytes k) (fun j b => j < b.values.size) := by
  unfold publicLane
  apply (readyFree _ _).bind; intro w _ _ _ hw
  apply (exposed hw).bind; intro _ _ _ sz _
  apply (readyBits w 0 (hw.trans_le sz)).bind; intro bits b _ _ bounds
  apply (readyPack _ _ ?_).bind
  · intro word _ _ _ val
    apply (readyLimbs _ val).bind; intro ext _ _ _ h
    exact .pure (h _ (by simp))
  · intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact bounds.get _

/-- Finisher readiness holds throughout all four byte-reversal gadgets and their exposed ports. -/
theorem publicWords_ready (bytes : Vector UInt8 32) (s : Builder) : ReadyStep s (publicWords bytes) Bounded :=
  StateStep.mapVector (Vector.finRange 4) (P := fun j b => j < b.values.size)
    (fun h z => h.trans_le z) (fun k _ b _ => laneStep bytes k b)

/-- The complete initial recorder, through the public input and seeded transcript, has all raw slots allocated. -/
theorem recorded_seed_ready {i : Security.Pi1.Input} {u : LeanVM.Protocol.Compile.Bytes} {iv : Digest256} {ws b t a}
    (publicInput : (publicWords i).run {} = some (ws,b)) (seed : (Transcript.new u iv ws).run b = some (t,a)) :
    FinishReady a ∧ SpongeBound t.sponge a := by
  obtain ⟨hb,_,hw⟩ := (publicWords_ready i {}).run initial_ready publicInput
  change ((Sponge.new iv ws).run b).bind _ = _ at seed
  obtain ⟨⟨p,b'⟩,perm,done⟩ := Option.bind_eq_some_iff.mp seed
  cases done
  obtain ⟨ready,_,bounded⟩ := (seed_inputs (I := FinishReady) iv ws hw).run hb perm
  exact ⟨ready,bounded⟩

end VerifierCircuit.Proof
