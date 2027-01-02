module

public import LeanPcs.Zk.Step.RunIdealHit
public import LeanPcs.Zk.Step.LazyOracle
public import LeanPcs.Zk.Step.MerkleWalk

/-!
# The run against the ideal opening: the duplex input of the seed

What the fresh start of an opening (`freshStart_of_seedAt`, `LeanPcs.Zk.Masked.Step.RunIdealStart`) reads that
is not of the layout.

* `duplexInput_keep`, `keep_of_lanes`: the duplex input of a sponge keeps the last nine lanes of its state.
* `simKey_of_lastByte`: an input whose capacity only rooted states of its last byte of the rate
  share pads no message, so the simulator asks `F` at it.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM.Protocol.KeccakHash LeanPcs.Protocol.Rpm LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization
  LeanPcs.Protocol LeanPcs.Field LeanPcs.Protocol.Compile LeanVM.Protocol.Compile
  LeanVM.Protocol.Verifier LeanVM.Protocol
open LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

namespace Seed

/-! ## The duplex input of the seed -/

/-- The duplex input of a sponge keeps the last nine lanes of its state. -/
theorem duplexInput_keep (sp : Sponge) :
    ∀ i : Fin 25, 16 ≤ i.val → (duplexInput sp)[i] = sp.state[i] := by
  intro i hi
  rw [Fin.getElem_fin, duplexInput, Vector.getElem_ofFn]
  simp only [show ¬i.val < 16 by omega, ↓reduceIte]
  exact LeanVM.RpmVcv.lane_eq_getElem _ _ i.isLt

/-- Two states of the same last nine lanes, as `state320_keep` reads them. -/
theorem keep_of_lanes {a b : KeccakState}
    (h : ∀ i, 16 ≤ i → i < 25 → LeanVM.Semantics.Keccak.lane a i = LeanVM.Semantics.Keccak.lane b i) :
    ∀ i : Fin 25, 16 ≤ i.val → a[i] = b[i] := by
  intro i hi
  have h' := h i.val hi i.isLt
  rwa [LeanVM.RpmVcv.lane_eq_getElem _ _ i.isLt, LeanVM.RpmVcv.lane_eq_getElem _ _ i.isLt] at h'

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

end Seed

open Seed

end LeanPcs.Zk

end
