module

public import VerifierCircuit.Proof.KeccakRecording

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The layer combination retains a wire separated from the challenge. -/
theorem ReplayFor.layerCombine_wire {I : Builder → Prop} [KeccakSteps I]
    {s : Builder} (hs : I s) (r a b c : Val)
    (hr : ValBound r s) (ha : ValBound a s) (hb : ValBound b s) (hc : ValBound c s)
    (k : Nat) (le : k≤s.values.size) (wire : a.cells.isSome) (lo : ∀ d, a.cells=some d → d[0]<k)
    (fresh : WiresAfter k r) (zero : r.offset=0) :
    ReplayFor I s (layerCombine r a b c) (fun v d => ValBound v d ∧ v.cells.isSome) := by
  apply (KeccakSteps.mul hs r c hr hc).bind
  intro y d hd sd hy
  apply (KeccakSteps.add hd b y (hb.lift sd) hy).bind
  intro z e he de hz
  let se := sd.trans de
  apply (ReplayFor.mulAfter he r z (hr.lift se) hz k (le.trans se.size) (fun _ => .inr zero) (fun _ => .inl fresh)).bind
  rintro t q hq eq ⟨ht,high⟩
  apply (KeccakSteps.add hq a t (ha.lift (se.trans eq)) ht).withResult
  exact add_separate_wires a t (.inl wire) (fun vs ea et => Nat.not_le_of_gt (lo vs ea) (high vs et))

theorem layerCombine_wire_replay {s : Builder} (hs : Allocated s) (r a b c : Val)
    (hr : ValBound r s) (ha : ValBound a s) (hb : ValBound b s) (hc : ValBound c s)
    (k : Nat) (le : k≤s.values.size) (wire : a.cells.isSome) (lo : ∀ d, a.cells=some d → d[0]<k)
    (fresh : WiresAfter k r) (zero : r.offset=0) :
    Replay s (layerCombine r a b c) (fun v d => ValBound v d ∧ v.cells.isSome) :=
  ReplayFor.layerCombine_wire (I := Allocated) hs r a b c hr ha hb hc k le wire lo fresh zero

/-- The layer output is bounded, retains its point and has a value wire. -/
theorem ReplayFor.layerOutput_wire {I : Builder → Prop} [KeccakSteps I]
    {s : Builder} (hs : I s) (mu pt t localPt laneEq zEq : List Val) (beta : Val)
    (hm : ListBound mu s) (hp : ListBound pt s) (ht : ListBound t s) (hl : ListBound localPt s)
    (he : ListBound laneEq s) (hz : ListBound zEq s) (hb : ValBound beta s)
    (k : Nat) (le : k≤s.values.size) (wire : t[0]!.cells.isSome) (lo : ∀ d, t[0]!.cells=some d → d[0]<k)
    (fresh : WiresAfter k beta) (zero : beta.offset=0) :
    ReplayFor I s (layerOutput mu pt t localPt laneEq zEq beta)
    (fun q b => ClaimBound q b ∧ q.point = pt ∧ q.value.cells.isSome) := by
  have lanes : ReplayFor I s (nextLanes laneEq beta) ListBound := ReplayFor.listMap _ hs (fun h e => h.lift e)
    (fun l _ b hB sb => ReplayFor.layerCombineBound hB _ _ _ _ (valBound_grow hb sb) (valBound_grow (listBound_index
      he _) sb)
      (valBound_grow (listBound_index he _) sb) (valBound_grow (listBound_index he _) sb))
  apply lanes.bind
  intro ls b hB sb hls
  apply (ReplayFor.layerCombine_wire hB beta t[0]! t[1]! t[2]! (hb.lift sb) ((listBound_index ht _).lift sb)
    ((listBound_index ht _).lift sb) ((listBound_index ht _).lift sb) k (le.trans sb.size) wire lo fresh zero).bind
  rintro v d hd bd ⟨hv,wire⟩
  let sd := sb.size.trans bd.size
  exact ReplayFor.pure hd ⟨⟨hv,listBound_grow hm sd,listBound_grow hp sd,hls.lift bd,
    fun x hx => valBound_grow (hl x (List.mem_of_mem_take hx)) sd,listBound_grow hz sd⟩,rfl,wire⟩

theorem layerOutput_wire_replay {s : Builder} (hs : Allocated s) (mu pt t localPt laneEq zEq : List Val) (beta : Val)
    (hm : ListBound mu s) (hp : ListBound pt s) (ht : ListBound t s) (hl : ListBound localPt s)
    (he : ListBound laneEq s) (hz : ListBound zEq s) (hb : ValBound beta s)
    (k : Nat) (le : k≤s.values.size) (wire : t[0]!.cells.isSome) (lo : ∀ d, t[0]!.cells=some d → d[0]<k)
    (fresh : WiresAfter k beta) (zero : beta.offset=0) :
    Replay s (layerOutput mu pt t localPt laneEq zEq beta)
    (fun q b => ClaimBound q b ∧ q.point = pt ∧ q.value.cells.isSome) :=
  ReplayFor.layerOutput_wire (I := Allocated) hs mu pt t localPt laneEq zEq beta hm hp ht hl he hz hb k le wire
      lo fresh zero

/-- The local layer records a bounded claim with the specified point and a wire. -/
theorem RecordingFor.localLayer {I : Builder → Prop} [KeccakRecords I]
    {s : Builder} {t : Transcript} (hs : I s) (ht : Ready t s)
    (ws : Weights) (mu pt lp : List Val) (k target : Val) (hw : WeightBound ws s) (hm : ListBound mu s)
    (hp : ListBound pt s) (hl : ListBound lp s) (hk : ValBound k s) (hy : ValBound target s)
    (len : 6≤lp.length) (wire : target.cells.isSome) :
    RecordingFor I s t (localLayerWalk ws mu pt lp k target)
      (fun q d => ClaimBound q d ∧ q.point=pt ∧ q.value.cells.isSome) := by
  have wires := WalkReturns.mapList (List.range 3) (fun _ _ => nextScalar_wire.imp (fun _ h => h.1))
  have three : WalkReturns (Transcript.nextScalars 3) (fun vs => vs[0]!.cells.isSome) := by
    constructor
    intro s d z v cells re
    have n : cells.length=3 := by simpa using walkMapM_length (fun _ => Transcript.nextScalar) (List.range 3) s z re
    have fit : 0<cells.length := n ▸ by decide
    rw [getElem!_pos cells 0 fit]
    exact wires.run re _ (List.getElem_mem fit)
  apply ((KeccakRecords.scalars hs ht 3).withResult three).bind
  rintro ts u b hb sb hu ⟨hts,first⟩
  apply (RecordingFor.liftBuild hu (ReplayFor.localCellsBound hb _ _ _ _ (hw.grow sb) (listBound_grow hl sb) hts
      (valBound_grow hk sb)
      len)).bind
  intro a v d hd bd hv ha
  let sd := sb.trans bd
  apply (KeccakRecords.assertEq hd hv ha.2.2 (valBound_grow hy sd) (.inr wire)).bind
  intro _ x e he de hx _
  apply (KeccakRecords.sampleAfter he hx).bind
  rintro beta z f hf ef hz ⟨hbeta,fresh,zero⟩
  let df := de.trans ef
  let bf := bd.trans df
  let sf := sb.trans bf
  apply RecordingFor.liftBuild hz
  apply ReplayFor.layerOutput_wire hf mu pt ts lp a.lanes a.slices beta (listBound_grow hm sf) (listBound_grow hp sf)
    (listBound_grow hts bf) (listBound_grow hl sf) (listBound_grow ha.2.1 df) (listBound_grow ha.1
        df) hbeta _ ef first _ fresh zero
  intro vs h
  exact Nat.lt_of_lt_of_le ((listBound_index hts 0) vs h _ (by simp)) (bd.trans de)

theorem localLayer_records {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (ws : Weights) (mu pt lp : List Val) (k target : Val) (hw : WeightBound ws s) (hm : ListBound mu s)
    (hp : ListBound pt s) (hl : ListBound lp s) (hk : ValBound k s) (hy : ValBound target s)
    (len : 6≤lp.length) (wire : target.cells.isSome) :
    RecordingStage s t (localLayerWalk ws mu pt lp k target)
      (fun q d => ClaimBound q d ∧ q.point=pt ∧ q.value.cells.isSome) :=
  RecordingFor.localLayer (I := Allocated) hs ht ws mu pt lp k target hw hm hp hl hk hy len wire

end VerifierCircuit.Proof
