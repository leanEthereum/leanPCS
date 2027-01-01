module

public import VerifierCircuit.Proof.KeccakULayer
public import VerifierCircuit.Proof.KeccakForwardLocal
public import VerifierCircuit.Proof.KeccakUFamilies

/-! # The honest direction of a layer of the Keccak reduction at a height that is data

From a stock run of the layer of the class on a claim `q`, the circuit layer at the largest height records on the claim
that names `q` with `d` zeros before its segment coordinate (`NamedClaimU`), and names the next stock claim the same
way. The switched sumcheck enters through `SwitchedHonest`. -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal (switchedSumcheck)
open Spec.VerifierCircuit.Universal.KeccakGkr (activeRounds)
open LeanVM.Protocol.Verifier (productBits keccakLocalBits keccakSegmentBits keccakSegments KeccakClaim)

/-- The claim `c` names the stock claim `q` with `d` zeros before position `cut` of its point. -/
def NamedClaimU (cut d : Nat) (w : Word → UInt64) (c : Claim) (q : KeccakClaim) : Prop :=
  weightShape w c.weights ∧ claimValue w c = padClaim cut d q

/-- The stock program of an honest walk followed by a map of its value. -/
theorem Forward.map {α β γ : Type} {s : Builder} {t : Transcript} {f : Walk α} {p : VerifierProgram β}
    {B : α → Builder → Prop} {R : (Word → UInt64) → α → β → Prop} (hf : Forward s t f p B R) (g : β → γ) :
    Forward s t f (p >>= fun x => Pure.pure (g x)) B (fun w a y => ∃ z, R w a z ∧ y = g z) := by
  constructor
  intro q q' y sync run
  rw [stockRun_bind] at run
  obtain ⟨⟨z,mid⟩,left,right⟩ := Option.bind_eq_some_iff.mp run
  cases right
  obtain ⟨a,u,b,re,pre,ok,hb,names⟩ := hf.replay sync left
  exact ⟨a,u,b,re,pre,ok,hb,fun w hw => ⟨z,names w hw,rfl⟩⟩

/-- The check and the challenge of a layer of the circuit on a named claim. -/
theorem layerHeadU_forward {s : Builder} (t : Transcript) (height : OneHot) (k d step : Nat) (c : Claim)
    (q : KeccakClaim) (hc : ClaimBound c s) (hh : ∀ x ∈ height.entries, ValBound x s)
    (entries : 0 < height.entries.length) (four : 4 ≤ k) (top : height.high = k + d)
    (len : c.point.length = k + d - 3) (fit : k - 4 ≤ q.point.length)
    (name : ∀ w, Agrees w s → NamedClaimU (k - 4) d w c q) (onehot : ∀ w, Agrees w s → OneHotAt w height k) :
    Forward s t (layerHeadU height (k + d) step c) (stockHeadU k step q)
      (fun r b => ListBound r.1 b ∧ ValBound r.2.1 b ∧ ValBound r.2.2.1 b ∧ ListBound r.2.2.2 b ∧
        r.2.2.2.length = k + d - 3)
      (fun w r y => (r.1.map (eval w),eval w r.2.1,eval w r.2.2.1) = y ∧
        r.2.2.2.map (eval w) = (middleBits (k - 4) d 1).map bitValue) := by
  have segSize : keccakSegments ≤ 2^(c.point.drop (k + d - 4)).length := by
    rw [List.length_drop,len,show k + d - 3 - (k + d - 4) = 1 by omega]
    decide
  unfold layerHeadU stockHeadU
  apply (scalarList_forward s t productBits).bind
  intro prod u b xs sb ⟨hp,pv⟩ vp
  have head : Forward b u (liftM (layerHead (k + d) step c prod)) (pure (headValue k step q xs)) ValBound
      (fun w v y => eval w v = y) := by
    apply Forward.lift _ _ (fun hb => layerHead_replay hb (k + d) step c prod (hc.grow sb.size) hp)
    intro w base hw
    obtain ⟨shape,value⟩ := name w (sb.agrees w hw)
    refine (layerHead_stock w base (k + d) step c prod shape pv segSize).imp fun y e => ?_
    rw [e,value,headValue_pad k d step q _ four fit,vp w hw]
  apply head.recordValue
  intro p v e be hval np
  let se := sb.trans be
  apply (assertEq_forward v hval (valBound_grow hc.1 se.size) np
    (fun w hw => congrArg KeccakClaim.value (name w (se.agrees w hw)).2)).bind
  intro _ x f _ ef _ _
  apply (sample_forward f x).bind
  intro ch z g ch' fg hch vch
  let rc := LeanVM.Protocol.Verifier.keccakLayerPoint ch'
  have rF : Forward g z (liftM (layerPoint ch)) (pure rc) ValBound (fun w a y => eval w a = y) := by
    apply Forward.lift _ _ (fun hg => layerPoint_replay hg ch hch)
    intro w base hw; simpa only [rc,vch w hw] using layerPoint_stock w base ch
  apply rF.recordValue
  intro r u₁ b₁ gb hr nr
  let weights := LeanVM.Protocol.Verifier.keccakInstanceWeights rc
  have mF : Forward b₁ u₁ (liftM (instanceWeights r)) (pure weights) ListBound
      (fun w a y => a.map (eval w) = y) := by
    apply Forward.lift _ _ (fun hb => instanceWeights_replay hb r hr)
    intro w base hw; simpa only [weights,nr w hw] using instanceWeights_stock w base r
  apply mF.recordValue
  intro mu u₂ b₂ bb hm nm
  have kF : Forward b₂ u₂ (liftM (sum mu)) (pure (LeanVM.Protocol.Verifier.sumE weights)) ValBound
      (fun w a y => eval w a = y) := by
    apply Forward.lift _ _ (fun hb => sum_replay hb mu hm)
    intro w base hw; simpa only [nm w hw] using sum_reads w base mu
  apply kF.recordValue
  intro kappa u₃ b₃ bc hk nk
  let bto := ((((be.trans ef).trans fg).trans gb).trans bb).trans bc
  let rto := bb.trans bc
  apply (polyEval_forward u₃ (listBound_grow hp bto.size) (valBound_grow hr rto.size)
    (fun w hw => vp w (bto.agrees w hw)) (fun w hw => nr w (rto.agrees w hw))).recordValue
  intro start u₄ b₄ cd hy ny
  let sd := (sb.trans bto).trans cd
  refine Forward.bind (p := Pure.pure ()) (k := fun _ => Pure.pure (weights,LeanVM.Protocol.Verifier.sumE weights,
                                                                     LeanVM.Protocol.Verifier.polyEval xs rc))
    (Forward.lift (activeRounds height 4 keccakSegmentBits) () (fun hb => Replay.withResult (activeRounds_replay hb
      height 4 keccakSegmentBits fun x hx => valBound_grow (hh x hx) sd.size)
      (activeRounds_length height 4 keccakSegmentBits entries))
      (R := fun w sels _ => sels.map (eval w) = (middleBits (k - 4) d 1).map bitValue)
      fun w base hw => (activeRounds_reads w base height k 4 keccakSegmentBits).imp fun sels e => by
        rw [e (onehot w (sd.agrees w hw)),layerSelectors height k d four top]) ?_
  intro sels u₅ b₅ _ db ⟨hsel,nsel⟩ vsel
  refine Forward.pure _ _ ⟨listBound_grow hm ((bc.trans cd).trans db).size,valBound_grow hk (cd.trans db).size,
    valBound_grow hy db.size,hsel,by rw [nsel,top]; show k + d - 4 + 1 = _; omega⟩ fun w hw => ⟨?_,vsel w hw⟩
  have a₄ := db.agrees w hw
  exact Prod.ext (nm w ((bc.trans cd).agrees w a₄)) (Prod.ext (nk w (cd.agrees w a₄)) (ny w a₄))

/-- An honest walk whose runs return values with a property. -/
theorem Forward.withResult {α β : Type} {s : Builder} {t : Transcript} {f : Walk α} {p : VerifierProgram β}
    {B : α → Builder → Prop} {R : (Word → UInt64) → α → β → Prop} {Q : α → Prop} (hf : Forward s t f p B R)
    (hr : WalkReturns f Q) : Forward s t f p (fun a b => B a b ∧ Q a) (fun w a y => R w a y ∧ Q a) := by
  constructor
  intro q q' y sync run
  obtain ⟨a,u,b,re,pre,ok,hb,names⟩ := hf.replay sync run
  exact ⟨a,u,b,re,pre,ok,⟨hb,hr.run re⟩,fun w hw => ⟨names w hw,hr.run re⟩⟩

/-- The rest of a layer replays the stock rest of the class at the point without the zeros. -/
theorem layerTailU_forward {s : Builder} (t : Transcript) (cut d : Nat) (c : Claim) (mu : List Val) (kappa : Val)
    (pt : List Val) (target : Val) (ws mu' ptK : List E) (kappa' target' : E) (hw : WeightBound c.weights s)
    (hm : ListBound mu s) (hk : ValBound kappa s) (hp : ListBound pt s) (hy : ValBound target s)
    (fit : cut ≤ ptK.length) (shape : ∀ w, Agrees w s → weightShape w c.weights ∧ weightExpansion w c.weights = ws)
    (vm : NamedList s mu mu') (vk : NamedValue s eval kappa kappa') (vp : NamedList s pt (insertZeros cut d ptK))
    (vy : NamedValue s eval target target') :
    Forward s t (layerTailU c mu kappa pt target) (stockPack ws mu' kappa' (ptK,target'))
      (fun q b => ClaimBound q b ∧ q.point = pt) (NamedClaimU cut d) := by
  unfold layerTailU stockPack
  apply (plainSumcheck_forward t 4 keccakLocalBits hy vy).bind
  rintro ⟨lp,y⟩ u b ⟨lp',y'⟩ sb ⟨hl,hy',ln⟩ names
  have tail := ((localLayer_forward u c.weights mu pt lp kappa y ws mu' (insertZeros cut d ptK) lp' kappa' y'
    (hw.grow sb.size) (listBound_grow hm sb.size) (listBound_grow hp sb.size) hl (valBound_grow hk sb.size) hy'
    (by simpa [keccakLocalBits] using ln) (fun w h => shape w (sb.agrees w h)) (fun w h => vm w (sb.agrees w h))
    (fun w h => vp w (sb.agrees w h)) (fun w h => congrArg Prod.fst (names w h)) (fun w h => vk w (sb.agrees w h))
    (fun w h => congrArg Prod.snd (names w h))).map (unpadClaim cut d)).withResult (localLayerWalk_point ..)
  rw [stockLocal_unpad,removeZeros_insertZeros _ _ _ fit] at tail
  refine (show Forward _ _ _ _ _ _ from ⟨fun sync run => ?_⟩)
  obtain ⟨a,v,e,re,pre,ok,⟨ha,point⟩,named⟩ := tail.replay sync run
  refine ⟨a,v,e,re,pre,ok,⟨ha.1,point⟩,fun w hw => ?_⟩
  obtain ⟨⟨z,⟨shapeA,value⟩,rfl⟩,-⟩ := named w hw
  have zeros : ZerosAt cut d z.point := by
    rw [← value]
    show ZerosAt cut d (a.point.map (eval w))
    have e : pt.map (eval w) = insertZeros cut d ptK := vp w ((sb.trans pre).agrees w hw)
    rw [point,e]
    exact insertZeros_zerosAt _ _ _ fit
  exact ⟨shapeA,by rw [value,padClaim_unpadClaim _ _ _ zeros]⟩

/-- The head of a layer ends at a sponge where a switched step may start. -/
theorem layerHeadU_clear (height : OneHot) (n step : Nat) (c : Claim) :
    SpongeRuns (layerHeadU height n step c) (·.ground = none) Clear :=
  (nextScalars_ground _).bind fun _ => (SpongeRuns.lift _ _).bind fun _ => (SpongeRuns.lift _ _).bind fun _ =>
    sample_pending.bind fun _ => (SpongeRuns.lift _ _).bind fun _ => (SpongeRuns.lift _ _).bind fun _ =>
      (SpongeRuns.lift _ _).bind fun _ => (SpongeRuns.lift _ _).bind fun _ => (SpongeRuns.lift _ _).bind fun _ =>
        SpongeRuns.pure _ _

theorem layerTailU_ground (c : Claim) (mu : List Val) (k : Val) (pt : List Val) (target : Val) :
    SpongeRuns (layerTailU c mu k pt target) (·.ground = none) (·.ground = none) :=
  (sumcheck_ground _ _ _).bind fun _ => (nextScalars_ground _).bind fun _ => (SpongeRuns.lift _ _).bind fun _ =>
    (SpongeRuns.lift _ _).bind fun _ => (sample_pending.imp (fun _ h => h) fun _ h => h.2).bind fun _ =>
      SpongeRuns.lift _ _

/-- A layer keeps the sponge with no retained challenge. -/
theorem verifyLayerU_ground (height : OneHot) (n step : Nat) (c : Claim) :
    SpongeRuns (Universal.KeccakGkr.verifyLayer height n step c) (·.ground = none) (·.ground = none) := by
  rw [verifyLayerU_split]
  exact (layerHeadU_clear ..).bind fun _ => (switchedSumcheck_clear ..).bind fun _ =>
    (layerTailU_ground ..).imp (fun _ h => h.2) fun _ h => h

variable {Fwd : ∀ {α β : Type}, Builder → Transcript → Walk α → VerifierProgram β → (α → Builder → Prop) →
  ((Word → UInt64) → α → β → Prop) → Prop}

/-- From a stock run of the layer of the class on a claim, the layer of the circuit at the largest height on the
claim that names it with zeros replays it and names the next stock claim with zeros. -/
theorem verifyLayerU_forward (F : SwitchedHonest Fwd) {s : Builder} (t : Transcript) (ground : t.sponge.ground = none)
    (height : OneHot) (k d step : Nat) (c : Claim) (q : KeccakClaim) (hc : ClaimBound c s)
    (hh : ∀ x ∈ height.entries, ValBound x s) (entries : 0 < height.entries.length) (four : 4 ≤ k)
    (top : height.high = k + d) (len : c.point.length = k + d - 3)
    (name : ∀ w, Agrees w s → NamedClaimU (k - 4) d w c q) (onehot : ∀ w, Agrees w s → OneHotAt w height k) :
    Fwd s t (Universal.KeccakGkr.verifyLayer height (k + d) step c) (LeanVM.Protocol.Verifier.verifyKeccakLayer k step
                                                                      q)
      (fun a b => ClaimBound a b ∧ a.point.length = k + d - 3) (NamedClaimU (k - 4) d) := by
  have pointOf (w : Word → UInt64) (hw : Agrees w s) : c.point.map (eval w) = insertZeros (k - 4) d q.point :=
    congrArg KeccakClaim.point (name w hw).2
  have qLen : q.point.length = k - 3 := by
    have := congrArg List.length (pointOf (hints s) fun _ _ => rfl)
    simp only [List.length_map,len,insertZeros,List.length_append,List.length_take,List.length_drop,
      List.length_replicate] at this
    omega
  have fit : k - 4 ≤ q.point.length := by omega
  rw [verifyLayerU_split,stockLayer_split]
  refine F.bind (F.ofForwardOn (layerHeadU_forward t height k d step c q hc hh entries four top len fit name
    onehot).onRecording (layerHeadU_keeps ..)) ?_
  rintro ⟨mu,kappa,start,sels⟩ u b ⟨mu',kappa',start'⟩ run sb ab ⟨hm,hk,hy,hsel,nsel⟩ names
  let bits := middleBits (k - 4) d 1
  let rounds := sels.zip (c.point.map some)
  have rl : rounds.length = k + d - 3 := by simp [rounds,nsel,len]
  have bl : bits.length = rounds.length := by rw [middleBits_length,rl]; omega
  have hr : ∀ r ∈ rounds, ValBound r.1 b ∧ ∀ x ∈ r.2, ValBound x b :=
    zipRounds_bound hsel fun x hx => valBound_grow (hc.2.2.1 x hx) sb
  have snd (w : Word → UInt64) : rounds.map (fun r => r.2.map (eval w)) = (c.point.map (eval w)).map some := by
    rw [show (fun r : Val × Option Val => r.2.map (eval w)) = Option.map (eval w) ∘ Prod.snd from rfl,
      ← List.map_map,List.map_snd_zip (by simp [nsel,len])]
    simp
  have fst (w : Word → UInt64) : rounds.map (fun r => eval w r.1) = sels.map (eval w) := by
    rw [show (fun r : Val × Option Val => eval w r.1) = eval w ∘ Prod.fst from rfl,
      ← List.map_map,List.map_fst_zip (by simp [nsel,len])]
  have clear := (layerHeadU_clear height (k + d) step c).run run ground
  have sc := F.sumcheck start 3 rounds bits start' ((insertZeros (k - 4) d q.point).map some) clear.1 hy hr
    bl (fun w hw => congrArg (·.2.2) (names w hw).1)
    (fun w hw => (snd w).trans (congrArg (List.map some) (pointOf w (ab w hw)))) (fun w hw =>
      (fst w).trans (names w hw).2)
  rw [activeOf_map,activeOf_middle _ _ _ _ (by rw [insertZeros_length _ _ _ fit]; omega),
    removeZeros_insertZeros _ _ _ fit] at sc
  refine F.bind sc ?_
  rintro ⟨pt,target⟩ u' b' ⟨ptK,y⟩ _ bb ab' ⟨hp,hy',pl⟩ names'
  have ptLen (w : Word → UInt64) : (pt.map (eval w)).length = k - 4 + d + 1 := by simp [pl,rl]; omega
  have point (w : Word → UInt64) (hw : Agrees w b') : pt.map (eval w) = insertZeros (k - 4) d ptK := by
    obtain ⟨e,zeros⟩ := names' w hw
    have e₁ : activeOf bits (pt.map (eval w)) = ptK := congrArg Prod.fst e
    rw [← e₁,activeOf_middle _ _ _ _ (ptLen w),
      insertZeros_removeZeros _ _ _ (zeros.middle (ptLen w))]
  have fitK : k - 4 ≤ ptK.length := by
    have := congrArg List.length (point (hints b') fun _ _ => rfl)
    simp only [List.length_map,pl,rl,insertZeros,List.length_append,List.length_take,List.length_drop,
      List.length_replicate] at this
    omega
  exact F.ofForwardOn ((layerTailU_forward u' (k - 4) d c mu kappa pt target q.weights mu' ptK kappa' y
    (hc.2.2.2.grow (sb.trans bb)) (listBound_grow hm bb) (valBound_grow hk bb) hp hy' fitK
    (fun w hw => ⟨(name w (ab w (ab' w hw))).1,congrArg KeccakClaim.weights (name w (ab w (ab' w hw))).2⟩)
    (fun w hw => congrArg Prod.fst (names w (ab' w hw)).1)
    (fun w hw => congrArg (·.2.1) (names w (ab' w hw)).1) point
    (fun w hw => congrArg Prod.snd (names' w hw).1)).strengthen
      fun _ _ _ _ h => ⟨h.1,by rw [h.2,pl,rl]⟩).onRecording (layerTailU_keeps ..)

end VerifierCircuit.Proof
