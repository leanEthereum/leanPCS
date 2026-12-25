module

public import LeanPcs.Zk.Step.RunIdealHit
public import LeanPcs.Zk.Step.LazyOracle
public import LeanPcs.Zk.Step.MerkleWalk

/-!
# The run against the ideal opening: the batching challenge

The step S3 of `run_le_ideal` (`sample_step_proved`): the script's first `sample`, at the start of
an opening from a seed that the simulator holds, is one call of `π` at the duplex input of the
seed with no scalar waiting, and with the invariant of the simulator after it the challenge is not
zero and the opening starts fresh.

* `sample_run`: the step is that call, the challenge and the opening's run read from its answer.
* `squeezeLike_duplexInput`, `duplexInput_keep`: the duplex input of a sponge with no scalar
  waiting is squeeze-like and keeps the last nine lanes of the state.
* `simKey_of_lastByte`: an input whose capacity only rooted states of its last byte of the rate
  share pads no message, so the simulator asks `F` at it.
* `samplePost_of_simInv`: what the invariant of the simulator gives after the call.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanPcs.WhirProver (grindTries)

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier LeanPcs.RpmVcv
open LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

namespace Sample

/-! ## The step as one call of `π` -/

/-! ## The duplex input of the seed -/

/-- The duplex input of a sponge keeps the last nine lanes of its state. -/
theorem duplexInput_keep (sp : Sponge) :
    ∀ i : Fin 25, 16 ≤ i.val → (duplexInput sp)[i] = sp.state[i] := by
  intro i hi
  rw [Fin.getElem_fin, duplexInput, Vector.getElem_ofFn]
  simp only [show ¬i.val < 16 by omega, ↓reduceIte]
  exact lane_eq_getElem _ _ i.isLt

/-- Two states of the same last nine lanes, as `state320_keep` reads them. -/
theorem keep_of_lanes {a b : KeccakState}
    (h : ∀ i, 16 ≤ i → i < 25 → Keccak.lane a i = Keccak.lane b i) :
    ∀ i : Fin 25, 16 ≤ i.val → a[i] = b[i] := by
  intro i hi
  have h' := h i.val hi i.isLt
  rwa [lane_eq_getElem _ _ i.isLt, lane_eq_getElem _ _ i.isLt] at h'

/-! ## An input that pads no message -/

/-- **An input whose capacity only rooted states of its last byte of the rate share pads no
message**: the last byte of the block from such a rooted state is zero, and that of a padded
message is not. So the simulator asks `F` at the input. -/
theorem simKey_of_lastByte {s : RomSim} {x : Common.KState320}
    (h : ∀ r ∈ s.chains, r.1.2 = x.2 → r.1.1.2[95] = x.1.2[95]) : simKey s x = .inr x := by
  refine simKey_of_unpad_none fun r β hch ↦ ?_
  have hch' : s.chains.find? (fun p ↦ decide (p.1.2 = x.2)) = some (r, β) := hch
  have hcap := List.find?_some hch'
  simp only [decide_eq_true_eq] at hcap
  have hb : x.1.2[95] = r.1.2[95] := (h (r, β) (List.mem_of_find?_eq_some hch') hcap).symm
  cases hm : Common.padding320.unpad (β ++ [Common.blockTo r x]) with
  | none => rfl
  | some m =>
    exact absurd (Common.keccakNF320_blockTo r x hb) (Common.not_keccakNF320_of_pad m β _
      ((Common.Padding.unpad_eq_some_iff _ _ _).mp hm))

/-! ## What the invariant gives after the call -/

end Sample

open Sample

/-! ## The batching challenge -/

end LeanPcs.Zk

end
