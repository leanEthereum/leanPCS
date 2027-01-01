module

public import VerifierCircuit.Proof.BusSidesUWalk
public import VerifierCircuit.Proof.BusGkrURecords
public import VerifierCircuit.Proof.BusGkrUSlots
public import VerifierCircuit.Proof.BusTableUMasked
public import VerifierCircuit.Proof.BusRecordFront
public import VerifierCircuit.Proof.SizesUBase

/-! # The records of the front of the bus balance of a range

The front of the universal bus balance records for any hints from bounded one-hots of the bus depth and of the memory
height. The GKR at the slots of the bus depth records its count with wires (`verifyGkrGrandProductsU_records`), so
the nonzero check of the count and the rest of the front record (`busFrontTail_records`, `busFrontU_records`). -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout busBits)
open Spec.VerifierCircuit.Universal (Counts)

set_option warningAsError false in
/-- The front after the GKR records for any hints. The reason for `wire` is the nonzero check, which records only for
a count with wires. The reason for `nw` is the sumcheck of the bytecode share, a dot product with the weights. -/
theorem busFrontTail_records {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (l : Layout)
    (counts : Counts) (slotPoint ws : List Val) (beta count : Val) (point trees : List Val)
    (hsp : ListBound slotPoint s) (hw : ListBound ws s)
    (nw : ws.length = 2 ^ busBits) (hb : ValBound beta s) (hc : ValBound count s) (wire : count.cells.isSome)
    (hp : ListBound point s) (htr : ListBound trees s) (memory : OneHotBound counts.memory s) (input : Digest)
    (hi : Bounded input s) :
    RecordingStage s t (busFrontTail l counts slotPoint ws beta count point trees input)
      (fun r b => FrontBound r.1 b ∧ ListBound r.2 b ∧ r.1.weights = ws ∧ r.1.point = point) := by
  -- needs the records of `value`, the input terms and `ii` in place of `bytecodeShare_records`
  sorry  -- STUBBED_PROOF

set_option warningAsError false in
/-- The front of the bus balance records for any hints. The reason for `entry` is the selection of the parity of the
bus depth in `GkrSlots.new`, which fails on a one-hot with no entry. -/
theorem busFrontU_records {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (l : Layout)
    (counts : Counts) (depth : OneHotBound counts.stacking.depth s) (entry : counts.stacking.depth.entries ≠ [])
    (memory : OneHotBound counts.memory s) (input : Digest) (hi : Bounded input s) :
    RecordingStage s t (busFrontU l counts input) (fun r b => FrontBound r.1 b ∧ ListBound r.2 b ∧
      r.1.weights.length = 2 ^ busBits ∧ r.1.point.length = counts.stacking.depth.high) := by
  -- needs the records of `samples busBits` and of `eqKernel` before `busFrontTail_records`
  sorry  -- STUBBED_PROOF

end VerifierCircuit.Proof
