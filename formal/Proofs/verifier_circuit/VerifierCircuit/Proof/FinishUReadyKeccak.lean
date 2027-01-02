module

public import VerifierCircuit.Proof.KeccakURecordsFinish
public import VerifierCircuit.Proof.FinishUReadySumcheck

/-! # The Keccak reduction at a height that is data keeps the finisher readiness

The switched sumcheck records from a sponge with no pending value and keeps the builder ready, which is the hypothesis
structure `SwitchedFinishRecords`. The Keccak reduction then keeps the finisher readiness with no open hypothesis.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (keccakBits keccakInputWords)

/-- From a sponge with no pending value, the switched sumcheck records, keeps the builder ready and bounds its point
and its claim, with one coordinate for each round. -/
theorem switchedSumcheck_finishRecording {s : Builder} {t : Transcript} (claim : Val) (count : Nat)
    (rounds : List (Val × Option Val)) (hs : FinishReady s) (ht : Ready t s) (empty : t.sponge.pending = [])
    (hc : ValBound claim s) (bounds : ∀ r ∈ rounds, ValBound r.1 s ∧ ∀ y ∈ r.2, ValBound y s) :
    FinishRecordingStage s t (Universal.switchedSumcheck claim count rounds)
      (fun r b => ListBound r.1 b ∧ ValBound r.2 b ∧ r.1.length = rounds.length) := by
  obtain ⟨⟨a, u⟩, b, run, hb, sb, hu, ⟨hpt, hy⟩, -⟩ :=
    switchedSumcheck_stage hs.allocated ht empty claim hc count rounds bounds
  exact FinishRecordingStage.of_step hs ht.1
    ⟨a, u, b, run, hb, sb.size, hu, hpt, hy, switchedSumcheck_length claim count rounds run⟩
    (switchedSumcheck_ready t claim count rounds hc bounds)

/-- The switched sumcheck meets the finisher form of the switched records of the Keccak reduction. -/
theorem switchedFinishRecords : SwitchedFinishRecords := ⟨switchedSumcheck_finishRecording⟩

/-- The Keccak reduction at a one-hot height records and keeps the finisher readiness. -/
theorem verifyKeccakU_finishReady {s : Builder} {t : Transcript} (hs : FinishReady s) (ht : Ready t s)
    (height : OneHot) (n : Nat) (inst out : List Val) (ov : Val) (ins : List Val) (iv : Val)
    (hh : ∀ x ∈ height.entries, ValBound x s) (entries : 0 < height.entries.length) (hi : ListBound inst s)
    (ho : ListBound out s) (hv : ValBound ov s) (hw : ListBound ins s) (hiv : ValBound iv s) (nt : inst.length = n)
    (no : out.length = keccakBits) (ni : ins.length ≤ keccakInputWords) (four : 4 ≤ n) (top : height.high = n) :
    FinishRecordingStage s t (Universal.KeccakGkr.verifyKeccak height n inst out ov ins iv) (SliceBound n) :=
  verifyKeccakU_finishRecording switchedFinishRecords hs ht height n inst out ov ins iv hh entries hi ho hv hw hiv nt
    no ni four top

end VerifierCircuit.Proof
