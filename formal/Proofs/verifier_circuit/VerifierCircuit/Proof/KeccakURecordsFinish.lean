module

public import VerifierCircuit.Proof.FinishReplayLift
import all VerifierCircuit.Proof.FinishReplayPrimitives
import all VerifierCircuit.Proof.WalkReplay
import all VerifierCircuit.Proof.WalkFoldAllocation
import all VerifierCircuit.Proof.FinishAlloc
import all VerifierCircuit.Proof.KeccakURecordsPhase
import all VerifierCircuit.Proof.KeccakURecordsLayers
import all VerifierCircuit.Proof.KeccakUMask
import all VerifierCircuit.Proof.KeccakRecordLocal
import all VerifierCircuit.Proof.KeccakRecordFirst
import all VerifierCircuit.Proof.WalkRecordChecks
import all VerifierCircuit.Proof.WalkRoundWires
import all VerifierCircuit.Proof.WalkRoundAllocation
import all VerifierCircuit.Proof.KeccakWindowBounds
import all VerifierCircuit.Proof.BusOffsetPolynomials
import all VerifierCircuit.Proof.WalkHornerWires
import all VerifierCircuit.Proof.KeccakLayerBounds
import all VerifierCircuit.Proof.KeccakRowBounds
import all VerifierCircuit.Proof.WalkAllocation
import all VerifierCircuit.Proof.KeccakLayerLocal
import all VerifierCircuit.Proof.KeccakPoint
import all VerifierCircuit.Proof.KeccakCarry
import all VerifierCircuit.Proof.KeccakSliceBounds
import all VerifierCircuit.Proof.BusTablePhase
import all VerifierCircuit.Proof.BusSideAllocation
public import VerifierCircuit.Proof.KeccakURecordsPhase

open LeanPCS

/-! # The Keccak reduction at a height that is data keeps the finisher readiness

The records of the reduction specialize to the finisher family. The switched sumcheck needs its own fact in that family
(`SwitchedFinishRecords`). -/

@[expose] public section
namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit
open LeanPCS.Spec.VerifierCircuit.Universal (switchedSumcheck)
open LeanPCS.Spec.Verifier (keccakBits keccakInputWords)

/-- `SwitchedRecords` in the finisher family. The switched sumcheck keeps the finisher readiness. -/
structure SwitchedFinishRecords : Prop where
  sumcheck : ∀ {s t} (claim : Val) (count : Nat) (rounds : List (Val × Option Val)), FinishReady s → Ready t s →
    t.sponge.pending = [] → ValBound claim s →
    (∀ r ∈ rounds, ValBound r.1 s ∧ ∀ y ∈ r.2, ValBound y s) →
    FinishRecordingStage s t (switchedSumcheck claim count rounds)
      (fun r b => ListBound r.1 b ∧ ValBound r.2 b ∧ r.1.length = rounds.length)

theorem verifyKeccakU_finishRecording (R : SwitchedFinishRecords) {s : Builder} {t : Transcript} (hs : FinishReady s)
    (ht : Ready t s) (height : OneHot) (n : Nat) (inst out : List Val) (ov : Val) (ins : List Val) (iv : Val)
    (hh : ∀ x ∈ height.entries, ValBound x s) (entries : 0<height.entries.length) (hi : ListBound inst s)
    (ho : ListBound out s) (hv : ValBound ov s) (hw : ListBound ins s) (hiv : ValBound iv s) (nt : inst.length=n)
    (no : out.length=keccakBits) (ni : ins.length≤keccakInputWords) (four : 4≤n) (top : height.high=n) :
    FinishRecordingStage s t (Universal.KeccakGkr.verifyKeccak height n inst out ov ins iv) (SliceBound n) :=
  finish_recording verifyKeccakU_records with SwitchedRecords, SwitchedRecords.sumcheck
    to SwitchedFinishRecords, SwitchedFinishRecords.sumcheck

end VerifierCircuit.Proof
