module

public import VerifierCircuit.Proof.KeccakUGrouped
public import VerifierCircuit.Proof.KeccakUSwitched
public import VerifierCircuit.Proof.KeccakRecordLocal

/-! # The records of the layers of the Keccak reduction at a height that is data

The switched sumcheck of a layer starts after a sample and build steps, so its sponge has no pending value and no
retained challenge (`RecordingStage.sample`, `RecordingStage.lift`). -/

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.KeccakGkr (activeRounds)
open LeanVM.Protocol.Verifier (productBits keccakLocalBits keccakSegmentBits keccakDepth)

/-- The switched sumcheck for the same builder invariant as the surrounding layer. -/
structure SwitchedFor (I : Builder → Prop) : Prop where
  sumcheck : ∀ {s t} (claim : Val) (count : Nat) (rounds : List (Val × Option Val)), I s → Ready t s →
    t.sponge.pending = [] → ValBound claim s →
    (∀ r ∈ rounds, ValBound r.1 s ∧ ∀ y ∈ r.2, ValBound y s) →
    RecordingFor I s t (Universal.switchedSumcheck claim count rounds)
      (fun r b => ListBound r.1 b ∧ ValBound r.2 b ∧ r.1.length = rounds.length)

/-- Sample before recording, with no pending value passed to the continuation. -/
theorem RecordingFor.sample {I : Builder → Prop} [KeccakRecords I]
    {β : Type} {s : Builder} {t : Transcript} {g : Val → Walk β} {Q : β → Builder → Prop}
    (hs : I s) (ht : Ready t s)
    (k : ∀ x u b, I b → s.values.size≤b.values.size → Ready u b → u.sponge.pending = [] → ValBound x b →
      RecordingFor I b u (g x) Q) :
    RecordingFor I s t (Transcript.sample >>= g) Q := by
  obtain ⟨x,u,b,run,hb,e,hu,hx⟩ := KeccakRecords.sample hs ht
  obtain ⟨z,v,d,last,hd,bd,hv,hq⟩ := k x u b hb e hu (sample_pending.run run ht.2).1 hx
  exact ⟨z,v,d,Option.bind_eq_some_iff.mpr ⟨_,run,last⟩,hd,e.trans bd,hv,hq⟩

/-- A sample, then a walk that starts from a sponge with no pending value. -/
theorem RecordingStage.sample {β : Type} {s : Builder} {t : Transcript} {g : Val → Walk β} {Q : β → Builder → Prop}
    (hs : Allocated s) (ht : Ready t s)
    (k : ∀ x u b, Allocated b → s.values.size≤b.values.size → Ready u b → u.sponge.pending = [] → ValBound x b →
      RecordingStage b u (g x) Q) :
    RecordingStage s t (Transcript.sample >>= g) Q :=
  RecordingFor.sample (I := Allocated) hs ht k

private theorem RecordingFor.switchedRoundLayerBound {I : Builder → Prop} [KeccakRecords I]
    (R : SwitchedFor I) {s : Builder} {t : Transcript} (hs : I s)
    (ht : Ready t s) (pending : t.sponge.pending = []) (height : OneHot) (c : Claim) (mu : List Val) (k start : Val)
    (hh : ∀ x ∈ height.entries, ValBound x s) (entries : 0<height.entries.length)
    (len : c.point.length ≤ height.high-4+keccakSegmentBits) (hc : ClaimBound c s) (hm : ListBound mu s)
    (hk : ValBound k s) (hy : ValBound start s) :
    RecordingFor I s t (switchedRoundLayer height c mu k start)
    (fun q b => ClaimBound q b ∧ q.point.length=c.point.length ∧ q.value.cells.isSome) := by
  unfold switchedRoundLayer
  apply RecordingFor.lift ht ((KeccakRecords.activeRounds hs height 4 keccakSegmentBits hh).withResult
    (activeRounds_length height 4 keccakSegmentBits entries))
  rintro sels b hb sb hb' ⟨hsel,nsel⟩
  have hr := zipRounds_bound hsel fun x hx => valBound_grow (hc.2.2.1 x hx) sb
  apply (R.sumcheck start 3 _ hb hb' pending (valBound_grow hy sb) hr).bind
  rintro ⟨pt,target⟩ u d hd bd hu ⟨hp,hy',npt⟩
  have dim : WalkReturns (sumcheck target 4 (List.replicate keccakLocalBits none))
      (fun p => p.1.length=keccakLocalBits) :=
    ⟨fun {s b t u x} re => by obtain ⟨lp,y⟩ := x; simpa using sumcheck_length _ _ _ re⟩
  apply ((KeccakRecords.sumcheck hd hu 4 keccakLocalBits (by decide) target hy').withResult dim).bind
  rintro ⟨lp,v⟩ z e he de hz ⟨⟨hl,hv,wire⟩,nl⟩
  let se := (sb.trans bd).trans de
  have point : pt.length=c.point.length := by simp only [npt,List.length_zip,List.length_map,nsel]; omega
  exact (RecordingFor.localLayer he hz _ mu pt lp k v (hc.2.2.2.grow se) (listBound_grow hm se) (listBound_grow
      hp de) hl
    (valBound_grow hk se) hv (by rw [nl]; decide) wire).strengthen
    (fun _ _ _ _ h => ⟨h.1,by rw [h.2.1,point],h.2.2⟩)

/-- One switched layer preserves the invariant and the claim dimension. -/
theorem RecordingFor.verifyLayerU {I : Builder → Prop} [KeccakRecords I]
    (R : SwitchedFor I) {s : Builder} {t : Transcript} (hs : I s) (ht : Ready t s)
    (height : OneHot) (n i : Nat) (c : Claim) (hh : ∀ x ∈ height.entries, ValBound x s)
    (entries : 0<height.entries.length) (len : c.point.length ≤ height.high-4+keccakSegmentBits)
    (hc : ClaimBound c s) (wire : c.value.cells.isSome) :
    RecordingFor I s t (Universal.KeccakGkr.verifyLayer height n i c)
    (fun q b => ClaimBound q b ∧ q.point.length=c.point.length ∧ q.value.cells.isSome) := by
  rw [verifyLayerU_grouped]
  apply (KeccakRecords.scalars hs ht productBits).bind
  intro prod u b hb sb hu hp
  apply (RecordingFor.liftBuild hu (ReplayFor.layerHeadBound hb n i c prod (hc.grow sb) hp)).bind
  intro p v d hd bd hv hval
  let sd := sb.trans bd
  apply (KeccakRecords.assertEq hd hv hval (valBound_grow hc.1 sd) (.inr wire)).bind
  intro _ z e he de hz _
  apply RecordingFor.sample he hz
  intro ch x f hf ef hx pending hch
  apply RecordingFor.lift hx (ReplayFor.layerPointBound hf ch hch)
  intro r a₁ ha₁ fa₁ ht₁ hr
  apply RecordingFor.lift ht₁ (ReplayFor.instanceWeightsBound ha₁ r hr)
  intro mu a₂ ha₂ b₂ ht₂ hm
  apply RecordingFor.lift ht₂ (KeccakSteps.sum ha₂ mu hm)
  intro k a₃ ha₃ b₃ ht₃ hk
  let bto := ((((bd.trans de).trans ef).trans fa₁).trans b₂).trans b₃
  let rto := b₂.trans b₃
  apply RecordingFor.lift ht₃ (KeccakSteps.poly ha₃ _ (listBound_grow hp bto) r (valBound_grow hr rto))
  intro start a₄ ha₄ b₄ ht₄ hy
  let sto := (sb.trans bto).trans b₄
  exact RecordingFor.switchedRoundLayerBound R ha₄ ht₄ pending height c mu k start (fun x h => valBound_grow (hh
      x h) sto)
    entries len (hc.grow sto) (listBound_grow hm (b₃.trans b₄)) (valBound_grow hk b₄) hy

theorem verifyLayerU_records (R : SwitchedRecords) {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (height : OneHot) (n i : Nat) (c : Claim) (hh : ∀ x ∈ height.entries, ValBound x s)
    (entries : 0<height.entries.length) (len : c.point.length ≤ height.high-4+keccakSegmentBits)
    (hc : ClaimBound c s) (wire : c.value.cells.isSome) :
    RecordingStage s t (Universal.KeccakGkr.verifyLayer height n i c)
    (fun q b => ClaimBound q b ∧ q.point.length=c.point.length ∧ q.value.cells.isSome) :=
  RecordingFor.verifyLayerU (I := Allocated) ⟨R.sumcheck⟩ hs ht height n i c hh entries len hc wire

/-- The layer fold preserves the invariant and the claim dimension. -/
theorem RecordingFor.verifyLayersU {I : Builder → Prop} [KeccakRecords I]
    (R : SwitchedFor I) {s : Builder} {t : Transcript} (hs : I s)
    (ht : Ready t s) (height : OneHot) (n : Nat) (steps : List Nat) (c : Claim)
    (hh : ∀ x ∈ height.entries, ValBound x s) (entries : 0<height.entries.length)
    (len : c.point.length ≤ height.high-4+keccakSegmentBits) (hc : ClaimBound c s) (wire : c.value.cells.isSome) :
    RecordingFor I s t (steps.foldlM (fun a i => Universal.KeccakGkr.verifyLayer height n i a) c)
      (fun q b => ClaimBound q b ∧ q.point.length=c.point.length ∧ q.value.cells.isSome) := by
  induction steps generalizing s t c with
  | nil => exact RecordingFor.pure hs ht ⟨hc,rfl,wire⟩
  | cons i xs ih =>
    apply (RecordingFor.verifyLayerU R hs ht height n i c hh entries len hc wire).bind
    intro q u b hb sb hu h
    exact (ih hb hu q (fun x hx => valBound_grow (hh x hx) sb) (h.2.1 ▸ len) h.1 h.2.2).strengthen
      (fun _ _ _ _ z => ⟨z.1,z.2.1.trans h.2.1,z.2.2⟩)

theorem verifyLayersU_records (R : SwitchedRecords) {s : Builder} {t : Transcript} (hs : Allocated s)
    (ht : Ready t s) (height : OneHot) (n : Nat) (steps : List Nat) (c : Claim)
    (hh : ∀ x ∈ height.entries, ValBound x s) (entries : 0<height.entries.length)
    (len : c.point.length ≤ height.high-4+keccakSegmentBits) (hc : ClaimBound c s) (wire : c.value.cells.isSome) :
    RecordingStage s t (steps.foldlM (fun a i => Universal.KeccakGkr.verifyLayer height n i a) c)
      (fun q b => ClaimBound q b ∧ q.point.length=c.point.length ∧ q.value.cells.isSome) :=
  RecordingFor.verifyLayersU (I := Allocated) ⟨R.sumcheck⟩ hs ht height n steps c hh entries len hc wire

private theorem instanceWeights_count (r : Val) :
    WalkReturns (liftM (instanceWeights r) : Walk (List Val)) (fun xs => xs.length=16) :=
  BuildReturns.liftWalk ⟨fun e => by
    unfold instanceWeights at e
    obtain ⟨⟨_,_⟩,_,raw⟩ := Option.bind_eq_some_iff.mp e
    exact (buildMapM_length _ _ raw).trans (by rfl)⟩

private theorem layerOutput_mu (mu pt ts lp le ze : List Val) (b : Val) :
    WalkReturns (liftM (layerOutput mu pt ts lp le ze b) : Walk Claim) (fun q => q.mu=mu) :=
  BuildReturns.liftWalk ⟨fun e => by
    unfold layerOutput at e
    iterate 2 (obtain ⟨⟨_,_⟩,_,e⟩ := Option.bind_eq_some_iff.mp e)
    cases e
    rfl⟩

theorem verifyLayerU_mu_count (height : OneHot) (n i : Nat) (c : Claim) :
    WalkReturns (Universal.KeccakGkr.verifyLayer height n i c) (fun q => q.mu.length=16) := by
  rw [verifyLayerU_grouped]
  unfold groupedLayerU switchedRoundLayer localLayerWalk
  iterate 5 (apply WalkReturns.skip; intro v)
  apply (instanceWeights_count _).bind
  intro mu size
  iterate 3 (apply WalkReturns.skip; intro v)
  apply WalkReturns.skip; rintro ⟨pt,y⟩
  apply WalkReturns.skip; rintro ⟨lp,z⟩
  iterate 4 (apply WalkReturns.skip; intro v)
  exact (layerOutput_mu ..).imp fun q h => h ▸ size

theorem keccakLayersU_mu_count (height : OneHot) (n : Nat) (c : Claim) :
    WalkReturns ((List.range keccakDepth).foldlM (fun a i => Universal.KeccakGkr.verifyLayer height n i a) c)
    (fun q => q.mu.length=16) := by
  have rest (steps : List Nat) : ∀ c : Claim, c.mu.length=16 →
      WalkReturns (steps.foldlM (fun a i => Universal.KeccakGkr.verifyLayer height n i a) c)
      (fun q => q.mu.length=16) := by
    induction steps with
    | nil => exact fun _ h => WalkReturns.pure h
    | cons i xs ih => exact fun c _ => (verifyLayerU_mu_count height n i c).bind ih
  change WalkReturns ((0 :: List.range' 1 11).foldlM _ c) _
  exact (verifyLayerU_mu_count height n 0 c).bind (rest _)

end VerifierCircuit.Proof
