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

/-- The front after the GKR records for any hints. The reason for `wire` is the nonzero check, which records only for
a count with wires. The reason for `nw` is the sumcheck of the bytecode share, a dot product with the weights. -/
theorem busFrontTail_records {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (l : Layout)
    (counts : Counts) (ws : List Val) (beta count : Val) (point trees : List Val) (hw : ListBound ws s)
    (nw : ws.length = 2 ^ busBits) (hb : ValBound beta s) (hc : ValBound count s) (wire : count.cells.isSome)
    (hp : ListBound point s) (htr : ListBound trees s) (memory : OneHotBound counts.memory s) :
    RecordingStage s t (busFrontTail l counts ws beta count point trees)
      (fun r b => FrontBound r.1 b ∧ ListBound r.2 b ∧ r.1.weights = ws ∧ r.1.point = point) := by
  unfold busFrontTail
  refine (assertNonzero_wire_records hs ht count hc wire).bind fun _ t₁ s₁ h₁ e₁ r₁ _ => ?_
  refine (Stage.liftBuild r₁ (mask_replay h₁ counts.memory fun x hx => valBound_grow (memory x hx) e₁)).recording.bind
    fun mask t₂ s₂ h₂ e₂ r₂ hmask => ?_
  refine (Stage.liftBuild r₂ (masked_replay h₂ point mask (listBound_grow hp (by omega)) hmask)).recording.bind
    fun m t₃ s₃ h₃ e₃ r₃ ⟨_, hm⟩ => ?_
  refine (Stage.mapList_length (List.range 3) h₃ r₃ fun _ _ _ _ hb _ hu => nextScalar_stage hb hu).recording.bind
    fun mem t₄ s₄ h₄ e₄ r₄ ⟨hmem, three⟩ => ?_
  refine (nextScalar_stage h₄ r₄).recording.bind fun mf t₅ s₅ h₅ e₅ r₅ hmf => ?_
  refine (nextScalar_stage h₅ r₅).recording.bind fun bf t₆ s₆ h₆ e₆ r₆ hbf => ?_
  have code : ListBound (point.take l.logBytecode) s₆ := fun x hx =>
    valBound_grow (hp x (List.mem_of_mem_take hx)) (by omega)
  refine (Stage.liftBuild r₆ (indexMle_replay h₆ m (listBound_grow hm (by omega)))).recording.bind
    fun mi t₇ s₇ h₇ e₇ r₇ hmi => ?_
  refine (Stage.liftBuild r₇ (indexMle_replay h₇ _ (listBound_grow code e₇))).recording.bind
    fun bi t₈ s₈ h₈ e₈ r₈ hbi => ?_
  refine (bytecodeShare_records h₈ r₈ ws _ (listBound_grow hw (by omega)) (listBound_grow code (by omega)) nw).bind
    fun ⟨share, pt, v⟩ t₉ s₉ h₉ e₉ r₉ ⟨hshare, hpt, hv⟩ => ?_
  exact (Stage.pure h₉ r₉ ⟨⟨listBound_grow hw (by omega), valBound_grow hb (by omega), listBound_grow hp (by omega),
    listBound_grow htr (by omega), listBound_grow hmem (by omega), by simpa using three, valBound_grow hmf (by omega),
    valBound_grow hbf (by omega), valBound_grow hmi (by omega), valBound_grow hbi e₉, hshare, hpt, hv⟩,
    listBound_grow hm (by omega), rfl, rfl⟩).recording

/-- The front of the bus balance records for any hints. The reason for `entry` is the selection of the parity of the
bus depth in `GkrSlots.new`, which fails on a one-hot with no entry. -/
theorem busFrontU_records {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (l : Layout)
    (counts : Counts) (depth : OneHotBound counts.stacking.depth s) (entry : counts.stacking.depth.entries ≠ [])
    (memory : OneHotBound counts.memory s) :
    RecordingStage s t (busFrontU l counts) (fun r b => FrontBound r.1 b ∧ ListBound r.2 b ∧
      r.1.weights.length = 2 ^ busBits ∧ r.1.point.length = counts.stacking.depth.high) := by
  have count : WalkReturns (Transcript.samples (2 ^ busBits)) (fun xs => xs.length = 2 ^ busBits) :=
    ⟨fun re => by simpa using walkMapM_length (fun _ => Transcript.sample) (List.range (2 ^ busBits)) _ _ re⟩
  unfold busFrontU
  refine ((samples_stage hs ht _).withResult count).recording.bind fun ws t₁ s₁ h₁ e₁ r₁ ⟨hw, nw⟩ => ?_
  refine (sample_stage h₁ r₁.1).recording.bind fun beta t₂ s₂ h₂ e₂ r₂ hb => ?_
  refine (Stage.liftBuild r₂ (gkrSlots_replay h₂ _ (fun x hx => valBound_grow (depth x hx) (by omega))
    entry)).recording.bind fun slots t₃ s₃ h₃ e₃ r₃ ⟨high, active, he, ha⟩ => ?_
  refine (verifyGkrGrandProductsU_records h₃ r₃ he ha (by omega)).bind
    fun ⟨count, point, trees⟩ t₄ s₄ h₄ e₄ r₄ ⟨hc, wire, hp, htr, len, _⟩ => ?_
  exact (busFrontTail_records h₄ r₄ l counts ws beta count point trees (listBound_grow hw (by omega)) nw
    (valBound_grow hb (by omega)) hc wire hp htr fun x hx => valBound_grow (memory x hx) (by omega)).strengthen
      fun _ _ _ _ ⟨hv, hm, hws, hpt⟩ => ⟨hv, hm, hws ▸ nw, hpt ▸ len.trans high⟩

end VerifierCircuit.Proof
