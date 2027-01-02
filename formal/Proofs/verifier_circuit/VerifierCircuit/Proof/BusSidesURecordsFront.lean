module

public import VerifierCircuit.Proof.BusSidesUFront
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
a count with wires. -/
theorem busFrontTail_records {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (l : Layout)
    (counts : Counts) (slotPoint ws : List Val) (beta count : Val) (point trees : List Val)
    (hsp : ListBound slotPoint s) (hw : ListBound ws s) (hb : ValBound beta s) (hc : ValBound count s)
    (wire : count.cells.isSome) (hp : ListBound point s) (htr : ListBound trees s)
    (memory : OneHotBound counts.memory s) (input : Digest) (hi : Bounded input s) :
    RecordingStage s t (busFrontTail l counts slotPoint ws beta count point trees input)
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
  refine (nextScalar_stage h₈ r₈).recording.bind fun value t₉ s₉ h₉ e₉ r₉ hvalue => ?_
  refine (Stage.liftBuild r₉ (inputTerms_replay h₉ (ListBound.get (listBound_grow hp (by omega)) 0)
    (fun k h => Nat.lt_of_lt_of_le (hi k h) (by omega)) (by intros; rfl))).recording.bind
      fun inputs t₁₀ s₁₀ h₁₀ e₁₀ r₁₀ ⟨hin, two⟩ => ?_
  refine (Stage.liftBuild r₁₀ (indexMle_replay h₁₀ (point.take 1) fun x hx =>
    valBound_grow (hp x (List.mem_of_mem_take hx)) (by omega))).recording.bind fun ii t₁₁ s₁₁ h₁₁ e₁₁ r₁₁ hii => ?_
  exact (Stage.pure h₁₁ r₁₁ ⟨⟨listBound_grow hsp (by omega), listBound_grow hw (by omega),
    valBound_grow hb (by omega), listBound_grow hp (by omega), listBound_grow htr (by omega),
    listBound_grow hmem (by omega), by simpa using three, valBound_grow hmf (by omega), valBound_grow hbf (by omega),
    valBound_grow hmi (by omega), valBound_grow hbi (by omega), valBound_grow hvalue (by omega), hii,
    listBound_grow hin e₁₁, two⟩, listBound_grow hm (by omega), rfl, rfl⟩).recording

/-- The front of the bus balance records for any hints. The reason for `entry` is the selection of the parity of the
bus depth in `GkrSlots.new`, which fails on a one-hot with no entry. -/
theorem busFrontU_records {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (l : Layout)
    (counts : Counts) (depth : OneHotBound counts.stacking.depth s) (entry : counts.stacking.depth.entries ≠ [])
    (memory : OneHotBound counts.memory s) (input : Digest) (hi : Bounded input s) :
    RecordingStage s t (busFrontU l counts input) (fun r b => FrontBound r.1 b ∧ ListBound r.2 b ∧
      r.1.weights.length = 2 ^ busBits ∧ r.1.point.length = counts.stacking.depth.high) := by
  have count : WalkReturns (Transcript.samples busBits) (fun xs => xs.length = busBits) :=
    ⟨fun re => by simpa using walkMapM_length (fun _ => Transcript.sample) (List.range busBits) _ _ re⟩
  unfold busFrontU
  refine ((samples_stage hs ht _).withResult count).recording.bind fun slotPoint t₁ s₁ h₁ e₁ r₁ ⟨hsp, nsp⟩ => ?_
  refine (Stage.liftBuild r₁ ((eqKernel_replay h₁ slotPoint hsp).withResult
    ⟨fun run => eqKernel_size _ run⟩)).recording.bind fun ws t₂ s₂ h₂ e₂ r₂ ⟨hw, nw⟩ => ?_
  refine (sample_stage h₂ r₂.1).recording.bind fun beta t₃ s₃ h₃ e₃ r₃ hb => ?_
  refine (Stage.liftBuild r₃ (gkrSlots_replay h₃ _ (fun x hx => valBound_grow (depth x hx) (by omega))
    entry)).recording.bind fun slots t₄ s₄ h₄ e₄ r₄ ⟨high, active, he, ha⟩ => ?_
  refine (verifyGkrGrandProductsU_records h₄ r₄ he ha (by omega)).bind
    fun ⟨count, point, trees⟩ t₅ s₅ h₅ e₅ r₅ ⟨hc, wire, hp, htr, len, _⟩ => ?_
  exact (busFrontTail_records h₅ r₅ l counts slotPoint ws beta count point trees (listBound_grow hsp (by omega))
    (listBound_grow hw (by omega)) (valBound_grow hb (by omega)) hc wire hp htr
    (fun x hx => valBound_grow (memory x hx) (by omega)) input
    (fun k h => Nat.lt_of_lt_of_le (hi k h) (by omega))).strengthen
      fun _ _ _ _ ⟨hv, hm, hws, hpt⟩ => ⟨hv, hm, by rw [hws, nw, nsp], hpt ▸ len.trans high⟩

end VerifierCircuit.Proof
