module

public import VerifierCircuit.Proof.KeccakURecordsLayers
public import VerifierCircuit.Proof.KeccakRecordFirst
public import VerifierCircuit.Proof.WalkSwitchSumcheck

/-! # The records of the Keccak reduction at a height that is data

The last sumcheck runs the switched rounds over the step coordinates, then the rounds over the slot coordinates with
the constant selector one, which are the present sumcheck. Its final claim is then a wire as in the present proof. -/

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal (switchedSumcheck)
open Spec.VerifierCircuit.Universal.KeccakGkr (activeRounds)
open LeanVM.Protocol.Verifier (keccakSegmentBits keccakDepth qkeccakSlotBits keccakBits keccakInputWords)

private theorem activeRounds_ones (o : OneHot) (start tail : Nat) (entries : 0<o.entries.length) :
    BuildReturns (activeRounds o start tail)
      (fun sels => ∃ m, sels = m ++ List.replicate tail (.constant 1) ∧ m.length = o.high-start) := by
  unfold activeRounds
  refine (mask_length o).bind fun m hm => BuildReturns.pure ⟨m.drop start,rfl,?_⟩
  simp only [List.length_drop,hm,OneHot.high]
  omega

/-- The slot walk records the terminal slice with its bounds. -/
theorem RecordingFor.slotWalkUBound {I : Builder → Prop} [KeccakRecords I]
    (R : SwitchedFor I) {s : Builder} {t : Transcript} (hs : I s) (ht : Ready t s)
    (height : OneHot) (n : Nat) (c first : Claim) (inst ins : List Val) (cv iv : Val)
    (hh : ∀ x ∈ height.entries, ValBound x s) (entries : 0<height.entries.length) (top : height.high=n)
    (hc : ClaimBound c s) (hf : ClaimBound first s) (hi : ListBound inst s) (hw : ListBound ins s)
    (hcv : ValBound cv s) (hiv : ValBound iv s) (size : inst.length=n)
    (mu : c.mu.length=2^(min 4 n)) (np : n-4≤c.point.length) :
    RecordingFor I s t (slotWalkU height n c first inst ins cv iv) (SliceBound n) := by
  unfold slotWalkU
  apply RecordingFor.sample hs ht
  intro g u b hb sb hu pending hg
  apply RecordingFor.lift hu (ReplayFor.layerCombineBound hb g c.value cv iv hg (valBound_grow hc.1 sb)
    (valBound_grow hcv sb) (valBound_grow hiv sb))
  intro a d hd bd hv ha
  let sd := sb.trans bd
  apply RecordingFor.lift hv ((KeccakRecords.activeRounds hd height 0 qkeccakSlotBits
    fun x h => valBound_grow (hh x h) sd).withResult (activeRounds_ones height 0 qkeccakSlotBits entries))
  rintro _ e he de hz ⟨hsel,m,rfl,nm⟩
  have hr : ∀ r ∈ m.map (fun sel => (sel,none)), ValBound r.1 e ∧ ∀ y ∈ r.2, ValBound y e := by
    intro r hr
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
    exact ⟨hsel x (List.mem_append_left _ hx),fun _ h => nomatch h⟩
  have ones : (List.replicate qkeccakSlotBits (Val.constant 1)).map (fun sel => (sel,(none : Option Val))) =
      (List.replicate qkeccakSlotBits none).map (Val.constant 1,·) := by simp
  rw [List.map_append,ones,switchedSumcheck_append]
  simp only [switchedSumcheck_ones,bind_assoc]
  apply (R.sumcheck a 3 _ he hz pending (valBound_grow ha de) hr).bind
  rintro ⟨pt,y⟩ v f hF ef hv' ⟨hp,hy,np'⟩
  have dim : WalkReturns (sumcheck y 3 (List.replicate qkeccakSlotBits none))
      (fun p => p.1.length=qkeccakSlotBits) :=
    ⟨fun {s b t u x} re => by obtain ⟨lp,y⟩ := x; simpa using sumcheck_length _ _ _ re⟩
  apply ((KeccakRecords.sumcheck hF hv' 3 qkeccakSlotBits (by decide) y hy).withResult dim).bind
  rintro ⟨pt',target⟩ z j hj fj hz' ⟨⟨hp',htarget,wire⟩,np''⟩
  simp only [pure_bind]
  have count : WalkReturns (Transcript.nextScalars 64) (fun xs => xs.length=64) :=
    ⟨fun re => by simpa using walkMapM_length (fun _ => Transcript.nextScalar) (List.range 64) _ _ re⟩
  apply ((KeccakRecords.scalars hj hz' 64).withResult count).bind
  rintro zs x k hk jk hx ⟨hxs,nx⟩
  have hpt : ListBound (pt ++ pt') k := fun x h => (List.mem_append.mp h).elim
    (fun h => valBound_grow (hp x h) (fj.trans jk)) (fun h => valBound_grow (hp' x h) jk)
  have npt : (pt ++ pt').length=n+qkeccakSlotBits := by
    simp only [List.length_append,np',np'',List.length_map,nm,top,Nat.sub_zero]
  let bk := ((de.trans ef).trans fj).trans jk
  let sk := sd.trans bk
  apply (RecordingFor.liftBuild hx (ReplayFor.sliceTerminalBound hk n c first inst ins g (pt ++ pt') zs (hc.grow sk)
      (hf.grow sk)
    (listBound_grow hi sk) (listBound_grow hw sk) (valBound_grow hg (bd.trans bk)) hpt hxs npt nx size mu
    np)).bind
  intro val y' l hl kl hyy hva
  apply (KeccakRecords.assertEq hl hyy hva (valBound_grow htarget (jk.trans kl)) (.inr wire)).bind
  intro _ endT q hq lq hEnd _
  exact RecordingFor.pure hq hEnd ⟨listBound_grow hpt (kl.trans lq),listBound_grow hxs (kl.trans lq),npt,nx⟩

theorem slotWalkU_records (R : SwitchedRecords) {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (height : OneHot) (n : Nat) (c first : Claim) (inst ins : List Val) (cv iv : Val)
    (hh : ∀ x ∈ height.entries, ValBound x s) (entries : 0<height.entries.length) (top : height.high=n)
    (hc : ClaimBound c s) (hf : ClaimBound first s) (hi : ListBound inst s) (hw : ListBound ins s)
    (hcv : ValBound cv s) (hiv : ValBound iv s) (size : inst.length=n)
    (mu : c.mu.length=2^(min 4 n)) (np : n-4≤c.point.length) :
    RecordingStage s t (slotWalkU height n c first inst ins cv iv) (SliceBound n) :=
  RecordingFor.slotWalkUBound (I := Allocated) ⟨R.sumcheck⟩ hs ht height n c first inst ins cv iv hh entries top hc hf
      hi hw hcv hiv size mu np

/-- The complete reduction preserves the invariant and records the bounded slice. -/
theorem RecordingFor.verifyKeccakU {I : Builder → Prop} [KeccakRecords I]
    (R : SwitchedFor I) {s : Builder} {t : Transcript} (hs : I s)
    (ht : Ready t s) (height : OneHot) (n : Nat) (inst out : List Val) (ov : Val) (ins : List Val) (iv : Val)
    (hh : ∀ x ∈ height.entries, ValBound x s) (entries : 0<height.entries.length) (hi : ListBound inst s)
    (ho : ListBound out s) (hv : ValBound ov s) (hw : ListBound ins s) (hiv : ValBound iv s) (nt : inst.length=n)
    (no : out.length=keccakBits) (ni : ins.length≤keccakInputWords) (four : 4≤n) (top : height.high=n) :
    RecordingFor I s t (Universal.KeccakGkr.verifyKeccak height n inst out ov ins iv) (SliceBound n) := by
  have ok : inst.length=n ∧ out.length=keccakBits ∧ ins.length≤keccakInputWords ∧ 4≤n ∧ height.high=n :=
    ⟨nt,no,ni,four,top⟩
  rw [verifyKeccakU_grouped]
  unfold groupedKeccakU
  simp only [ok,and_self,guard_true,pure_bind]
  have dim : WalkReturns (Transcript.samples keccakSegmentBits) (fun seg => seg.length=1) :=
    ⟨fun re => by
      simpa only [List.length_range,show keccakSegmentBits=1 by decide] using
        walkMapM_length (fun _ => Transcript.sample) (List.range keccakSegmentBits) _ _ re⟩
  apply ((KeccakRecords.samples hs ht keccakSegmentBits).withResult dim).bind
  rintro seg u b hb sb hu ⟨hg,ng⟩
  apply (KeccakRecords.first hb hu).bind
  rintro cv v d hd bd hv' ⟨hcv,cell⟩
  let sd := sb.trans bd
  apply (RecordingFor.liftBuild hv' (ReplayFor.firstCells_wire hd inst out seg ov cv (listBound_grow hi sd)
    (listBound_grow ho sd) (listBound_grow hg bd) (valBound_grow hv sd) hcv ng b.values.size cell
    (fun v h vs e => (hg v h) vs e _ (by simp)) (fun vs e => (hv vs e _ (by simp)).trans_le sb))).bind
  rintro a z e he de hz ⟨ha,wire⟩
  have len : a.point.length ≤ height.high-4+keccakSegmentBits := by
    rw [ha.2.1,List.length_append,List.length_drop,nt,ng,top,show keccakSegmentBits=1 by decide]
  let se := sd.trans de
  apply ((RecordingFor.verifyLayersU R he hz height n (List.range keccakDepth) a (fun x h => valBound_grow (hh x h) se)
    entries len ha.1 wire).strengthen
    (Q := fun q b => (ClaimBound q b ∧ q.point.length=a.point.length ∧ q.value.cells.isSome) ∧ q.mu.length=16)
    (fun _ _ _ raw h => ⟨h,(keccakLayersU_mu_count height n a).run raw⟩)).bind
  rintro c x f hf ef hx ⟨hc,mu⟩
  let df := de.trans ef
  let sf := sd.trans df
  exact RecordingFor.slotWalkUBound R hf hx height n c a inst ins cv iv
    (fun x h => valBound_grow (hh x h) sf) entries top
    hc.1 (ha.1.grow ef) (listBound_grow hi sf) (listBound_grow hw sf) (valBound_grow hcv df) (valBound_grow hiv sf) nt
    (by rw [Nat.min_eq_left four,mu]; decide) (by rw [hc.2.1,ha.2.1,List.length_append,List.length_drop,nt]; omega)

theorem verifyKeccakU_records (R : SwitchedRecords) {s : Builder} {t : Transcript} (hs : Allocated s)
    (ht : Ready t s) (height : OneHot) (n : Nat) (inst out : List Val) (ov : Val) (ins : List Val) (iv : Val)
    (hh : ∀ x ∈ height.entries, ValBound x s) (entries : 0<height.entries.length) (hi : ListBound inst s)
    (ho : ListBound out s) (hv : ValBound ov s) (hw : ListBound ins s) (hiv : ValBound iv s) (nt : inst.length=n)
    (no : out.length=keccakBits) (ni : ins.length≤keccakInputWords) (four : 4≤n) (top : height.high=n) :
    RecordingStage s t (Universal.KeccakGkr.verifyKeccak height n inst out ov ins iv) (SliceBound n) :=
  RecordingFor.verifyKeccakU (I := Allocated) ⟨R.sumcheck⟩ hs ht height n inst out ov ins iv hh entries hi ho hv
      hw hiv nt no ni four top

end VerifierCircuit.Proof
