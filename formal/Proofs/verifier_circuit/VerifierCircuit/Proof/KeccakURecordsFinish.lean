module

public import VerifierCircuit.Proof.FinishReplayPrimitives
public import VerifierCircuit.Proof.KeccakURecordsPhase

/-! # The Keccak reduction at a height that is data keeps the finisher readiness

The records of the reduction specialize to the finisher family. The switched sumcheck needs its own fact in that family
(`SwitchedFinishRecords`). -/

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal (switchedSumcheck)
open LeanVM.Protocol.Verifier (keccakBits keccakInputWords)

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
  RecordingFor.verifyKeccakU (I := FinishReady) ⟨R.sumcheck⟩ hs ht height n inst out ov ins iv hh entries hi ho
    hv hw hiv nt no ni four top

end VerifierCircuit.Proof
