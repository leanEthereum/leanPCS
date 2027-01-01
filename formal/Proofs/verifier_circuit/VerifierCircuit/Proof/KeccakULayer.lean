module

public import VerifierCircuit.Proof.KeccakUGrouped
public import VerifierCircuit.Proof.KeccakUSwitched
public import VerifierCircuit.Proof.KeccakLayers
public import VerifierCircuit.Proof.BusOffsetPolynomials

/-! # A layer of the Keccak reduction at a height that is data, against the stock layer of the class

A layer of the circuit is the present check and challenge (`layerHeadU`), the switched sumcheck over the pack and
segment coordinates at the largest height, and the present rest (`layerTailU`). The claim point of the circuit has
`d` zeros before its segment coordinate, so the stock claim of the class is the claim without them (`stockClaim`). -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal (switchedSumcheck)
open Spec.VerifierCircuit.Universal.KeccakGkr (activeRounds)
open LeanVM.Protocol.Verifier (productBits keccakLocalBits keccakSegmentBits keccakSegments KeccakClaim)

/-- The stock claim of the class is the claim of the circuit without the `d` zeros from position `cut` of its point. -/
def stockClaim (w : Word → UInt64) (cut d : Nat) (c : Claim) : KeccakClaim := unpadClaim cut d (claimValue w c)

/-- The check of a layer, its challenge and the selectors of its first sumcheck. -/
def layerHeadU (height : OneHot) (n step : Nat) (c : Claim) : Walk (List Val × Val × Val × List Val) := do
  let prod ← Transcript.nextScalars productBits
  (← layerHead n step c prod).assertEq c.value
  let s ← layerPoint (← Transcript.sample)
  let mu ← instanceWeights s
  let k ← sum mu
  let start ← polyEval prod s
  let sels ← activeRounds height 4 keccakSegmentBits
  return (mu,k,start,sels)

/-- The sumcheck over the position of a bit, the check of the layer and the next claim. -/
def layerTailU (c : Claim) (mu : List Val) (k : Val) (pt : List Val) (target : Val) : Walk Claim := do
  let (lp,target) ← sumcheck target 4 (List.replicate keccakLocalBits none)
  localLayerWalk c.weights mu pt lp k target

theorem verifyLayerU_split (height : OneHot) (n step : Nat) (c : Claim) :
    Universal.KeccakGkr.verifyLayer height n step c = (do
      let (mu,k,start,sels) ← layerHeadU height n step c
      let (pt,target) ← switchedSumcheck start 3 (sels.zip (c.point.map some))
      layerTailU c mu k pt target) := by
  simp only [verifyLayerU_grouped,groupedLayerU,switchedRoundLayer,layerHeadU,layerTailU,bind_assoc,pure_bind]

/-- The stock check of a layer and its challenge. -/
def stockHeadU (k step : Nat) (q : KeccakClaim) : VerifierProgram (List E × E × E) := do
  let prod ← VerifierProgram.readScalars productBits
  VerifierProgram.require (headValue k step q prod = q.value)
  let s := LeanVM.Protocol.Verifier.keccakLayerPoint (← VerifierProgram.sampleChallenge)
  let mu := LeanVM.Protocol.Verifier.keccakInstanceWeights s
  pure (mu,LeanVM.Protocol.Verifier.sumE mu,LeanVM.Protocol.Verifier.polyEval prod s)

theorem stockLayer_split (k step : Nat) (q : KeccakClaim) :
    LeanVM.Protocol.Verifier.verifyKeccakLayer k step q = (do
      let (mu,kappa,start) ← stockHeadU k step q
      let xy ← LeanVM.Protocol.Verifier.sumcheck start 3 (q.point.map some)
      stockPack q.weights mu kappa xy) := by
  simp only [stockLayer_grouped,stockHeadU,stockCheckLayer,stockRound,stock_bind_assoc]
  rfl

theorem stockLocal_unpad (cut d : Nat) (ws mu pt : List E) (kappa : E) (xy : List E × E) :
    (stockLocal ws mu pt kappa xy >>= fun q => pure (unpadClaim cut d q)) =
      stockLocal ws mu (removeZeros cut d pt) kappa xy := by
  simp only [stockLocal,stock_bind_assoc]
  rfl

theorem FrontRun.map {β γ : Type} {w : Word → UInt64} {t u : Transcript} {p : VerifierProgram β} {b : β}
    (h : FrontRun w t u p b) (g : β → γ) : FrontRun w t u (p >>= fun x => Pure.pure (g x)) (g b) := by
  obtain ⟨cells,scalars,front,run⟩ := h
  exact ⟨cells,scalars,front,fun rest roots log => by rw [stockRun_bind,run]; rfl⟩

/-- The stock program of a checked walk followed by a map of its value. -/
theorem CheckedAt.map {α β γ : Type} {w : Word → UInt64} {s t} {f : Walk α} {p : VerifierProgram β} {v : α → β}
    {B : α → Builder → Prop} {pre : Prop} {post : α → Prop} (hf : CheckedAt w s t f p v B pre post) (g : β → γ) :
    CheckedAt w s t f (p >>= fun x => Pure.pure (g x)) (fun a => g (v a)) B pre post := by
  constructor
  intro a u b run
  obtain ⟨hb,sb,hu,ha,law⟩ := hf.check run
  exact ⟨hb,sb,hu,ha,fun sat => (law sat).imp_right fun next ok => (next ok).imp_right fun front => front.map g⟩

/-- A checked walk whose runs return values with a property. -/
theorem CheckedAt.withResult {α β : Type} {w : Word → UInt64} {s t} {f : Walk α} {p : VerifierProgram β}
    {v : α → β} {B : α → Builder → Prop} {pre : Prop} {post : α → Prop} {Q : α → Prop}
    (hf : CheckedAt w s t f p v B pre post) (hr : WalkReturns f Q) :
    CheckedAt w s t f p v (fun a b => B a b ∧ Q a) pre (fun a => post a ∧ Q a) := by
  constructor
  intro a u b run
  obtain ⟨hb,sb,hu,ha,law⟩ := hf.check run
  have q := hr.run run
  exact ⟨hb,sb,hu,⟨ha,q⟩,fun sat => (law sat).imp_right fun next ok => (next ok).imp_left fun h => ⟨h,q⟩⟩

theorem CheckedAt.ret {α β : Type} {w : Word → UInt64} {s t} {a : α} {b : β} {v : α → β} {B : α → Builder → Prop}
    {pre : Prop} {post : α → Prop} (hs : Allocated s) (ht : Ready t s) (hb : B a s) (hv : v a = b)
    (hp : pre → post a) : CheckedAt w s t (pure a) (pure b) v B pre post := by
  constructor
  intro x u d run
  cases run
  exact ⟨hs,le_rfl,ht,hb,fun sat => ⟨sat,fun ok => ⟨hp ok,hv ▸ FrontRun.pure w t (v a)⟩⟩⟩

/-- The selectors of the first sumcheck of a layer read as the middle pattern. -/
theorem layerSelectors (height : OneHot) (k d : Nat) (four : 4 ≤ k)
    (top : height.high = k + d) :
    (maskValues height.high k).drop 4 ++ List.replicate keccakSegmentBits 1 = (middleBits (k-4) d 1).map bitValue := by
  rw [top,maskValues_split _ _ (by omega),middleBits_values,List.drop_append_of_le_length (by simp; omega),
    List.drop_replicate,Nat.add_sub_cancel_left]
  rfl

/-- The check and the challenge of a layer of the circuit run the stock check of the class, and its selectors read as
the middle pattern. -/
theorem layerHeadU_at {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (w : Word → UInt64)
    (base : BaseWords w) (height : OneHot) (k d step : Nat) (c : Claim) (hc : ClaimBound c s)
    (hh : ∀ x ∈ height.entries, ValBound x s) (entries : 0 < height.entries.length) (four : 4 ≤ k)
    (top : height.high = k + d) (len : c.point.length = k + d - 3) :
    CheckedAt w s t (layerHeadU height (k + d) step c) (stockHeadU k step (stockClaim w (k - 4) d c))
      (fun r => (r.1.map (eval w),eval w r.2.1,eval w r.2.2.1))
      (fun r b => ListBound r.1 b ∧ ValBound r.2.1 b ∧ ValBound r.2.2.1 b ∧ ListBound r.2.2.2 b ∧
        r.2.2.2.length = k + d - 3)
      (OneHotAt w height k ∧ weightShape w c.weights ∧ ZerosAt (k - 4) d (c.point.map (eval w)))
      (fun r => r.2.2.2.map (eval w) = (middleBits (k - 4) d 1).map bitValue) := by
  let q := stockClaim w (k - 4) d c
  have fit : k - 4 ≤ q.point.length := by
    simp only [q,stockClaim,unpadClaim,removeZeros,claimValue,List.length_append,List.length_take,List.length_drop,
      List.length_map,len]
    omega
  have segSize : keccakSegments ≤ 2^(c.point.drop (k + d - 4)).length := by
    rw [List.length_drop,len,show k + d - 3 - (k + d - 4) = 1 by omega]
    decide
  have head (prod : List Val) (pv : prod.length = productBits)
      (ok : OneHotAt w height k ∧ weightShape w c.weights ∧ ZerosAt (k - 4) d (c.point.map (eval w))) :
      Reads w (layerHead (k + d) step c prod) (fun y => eval w y = headValue k step q (prod.map (eval w))) := by
    have padded : claimValue w c = padClaim (k - 4) d q := (padClaim_unpadClaim _ _ _ ok.2.2).symm
    refine (layerHead_stock w base (k + d) step c prod ok.2.1 pv segSize).imp fun y e => ?_
    rw [e,padded,headValue_pad k d step q _ four fit]
  unfold layerHeadU stockHeadU
  apply ((scalars_sized hs ht productBits).atAssignment w base _).plainBind
  intro prod u b hb sb hu ⟨hp,pv⟩
  let vp := prod.map (eval w)
  apply CheckedAt.letValue (fun x => do
      VerifierProgram.require (x = q.value)
      let r := LeanVM.Protocol.Verifier.keccakLayerPoint (← VerifierProgram.sampleChallenge)
      let mu := LeanVM.Protocol.Verifier.keccakInstanceWeights r
      pure (mu,LeanVM.Protocol.Verifier.sumE mu,LeanVM.Protocol.Verifier.polyEval vp r))
    (CheckedAt.value hu (layerHead_replay hb (k + d) step c prod (hc.grow sb) hp).partial
      (layerHead_raw w base (k + d) step c prod pv) (head prod pv))
  intro p v e he be hv hp'
  apply ((assertEq_stock he hv p c.value hp' (valBound_grow hc.1 (sb.trans be))).atAssignment w base _).plainBind
  intro _ x f hf ef hx _
  apply (challenge_at hf hx w base _).plainBind
  intro ch z g hg fg hz hch
  apply CheckedAt.letValue (fun r => (let mu := LeanVM.Protocol.Verifier.keccakInstanceWeights r pure
                                                 (mu,LeanVM.Protocol.Verifier.sumE mu,LeanVM.Protocol.Verifier.polyEval
                                                     vp r) : VerifierProgram _))
    (CheckedAt.value hz (layerPoint_replay hg ch hch).partial (layerPoint_stock w base ch).raw
      (fun _ => layerPoint_stock w base ch))
  intro r u₁ b₁ hb₁ gb hu₁ hr
  apply CheckedAt.letValue (fun mu => (pure (mu,LeanVM.Protocol.Verifier.sumE mu,LeanVM.Protocol.Verifier.polyEval vp
                                              (eval w r)) :
      VerifierProgram _))
    (CheckedAt.value hu₁ (instanceWeights_replay hb₁ r hr).partial (instanceWeights_stock w base r).raw
      (fun _ => instanceWeights_stock w base r))
  intro mu u₂ b₂ hb₂ bb hu₂ hm
  apply CheckedAt.letValue (fun kappa => (pure (mu.map (eval w),kappa,LeanVM.Protocol.Verifier.polyEval vp (eval w r)) :
      VerifierProgram _))
    (CheckedAt.value hu₂ (sum_replay hb₂ mu hm).partial (sum_reads w base mu).raw (fun _ => sum_reads w base mu))
  intro kappa u₃ b₃ hb₃ bc hu₃ hk
  let bto := (((((be.trans ef).trans fg).trans gb).trans bb).trans bc)
  apply CheckedAt.letValue (fun start => (pure (mu.map (eval w),eval w kappa,start) : VerifierProgram _))
    (CheckedAt.value hu₃ (polyEval_replay hb₃ prod (listBound_grow hp bto) r (valBound_grow hr (bb.trans bc))).partial
      (polyEval_reads w base prod r).raw (fun _ => polyEval_reads w base prod r))
  intro start u₄ b₄ hb₄ cd hu₄ hy
  let sd := (((sb.trans bto).trans cd))
  refine CheckedAt.bind (p := Pure.pure ()) (k := fun _ => Pure.pure (mu.map (eval w),eval w kappa,eval w start))
    (v := fun _ => ()) (mid := fun sels => sels.map (eval w) = (middleBits (k - 4) d 1).map bitValue)
    (CheckedAt.lift hu₄ (Replay.withResult (activeRounds_replay hb₄ height 4 keccakSegmentBits fun x hx =>
      valBound_grow (hh x hx) sd) (activeRounds_length height 4 keccakSegmentBits entries)).partial
      (activeRounds_reads w base height k 4 keccakSegmentBits).raw fun ok =>
        (activeRounds_reads w base height k 4 keccakSegmentBits).imp fun sels e =>
          ⟨by rw [e ok.1,layerSelectors height k d four top],rfl⟩) ?_
  intro sels u₅ b₅ hb₅ db hu₅ hsels
  exact CheckedAt.ret hb₅ hu₅ ⟨listBound_grow hm ((bc.trans cd).trans db),valBound_grow hk (cd.trans db),
    valBound_grow hy db,hsels.1,by rw [hsels.2,top]; show k + d - 4 + 1 = _; omega⟩ rfl fun ok => ok.2

/-- The rest of a layer keeps the point of its first sumcheck. -/
theorem localLayerWalk_point (ws : Weights) (mu pt lp : List Val) (k target : Val) :
    WalkReturns (localLayerWalk ws mu pt lp k target) (fun q => q.point = pt) := by
  unfold localLayerWalk
  iterate 4 (apply WalkReturns.skip; intro x)
  constructor
  intro s d t u q re
  change ((layerOutput mu pt _ lp _ _ _).run s).bind _ = _ at re
  obtain ⟨⟨x,e⟩,run,eq⟩ := Option.bind_eq_some_iff.mp re
  cases eq
  unfold layerOutput at run
  iterate 2 (obtain ⟨⟨_,_⟩,_,run⟩ := Option.bind_eq_some_iff.mp run)
  cases run
  rfl

/-- The rest of a layer runs the stock rest of the class at the point without the zeros. -/
theorem layerTailU_at {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (w : Word → UInt64)
    (base : BaseWords w) (cut d : Nat) (c : Claim) (mu : List Val) (kappa : Val) (pt : List Val) (target : Val)
    (hw : WeightBound c.weights s) (hm : ListBound mu s) (hk : ValBound kappa s) (hp : ListBound pt s)
    (hy : ValBound target s) :
    CheckedAt w s t (layerTailU c mu kappa pt target)
      (stockPack (weightExpansion w c.weights) (mu.map (eval w)) (eval w kappa)
        (removeZeros cut d (pt.map (eval w)),eval w target))
      (stockClaim w cut d) (fun q b => ClaimBound q b ∧ q.point = pt) (weightShape w c.weights)
      (fun q => weightShape w q.weights ∧ q.point = pt) := by
  unfold layerTailU stockPack
  have empty : ∀ o ∈ List.replicate keccakLocalBits (none : Option Val), ∀ x ∈ o, ValBound x s := by simp
  have second := (sumcheck_sized hs ht target 4 _ hy empty).atAssignment w base (weightShape w c.weights)
  simp only [List.map_replicate,Option.map_none] at second
  apply second.plainBind
  rintro ⟨lp,y⟩ v e he se hv ⟨hl,hy',ln⟩
  have tail := (localLayer_at he hv w base c.weights mu pt lp kappa y (hw.grow se) (listBound_grow hm se)
    (listBound_grow hp se) hl (valBound_grow hk se) hy' (by simpa [keccakLocalBits] using ln) _ rfl).map
      (unpadClaim cut d)
  rw [stockLocal_unpad] at tail
  exact (tail.withResult (localLayerWalk_point ..)).imp (fun q b h => ⟨h.1.1,h.2⟩) id (fun _ _ h => h)

theorem layerHeadU_keeps (height : OneHot) (n step : Nat) (c : Claim) : KeepsUnits (layerHeadU height n step c) :=
  (KeepsUnits.nextScalars _).bind fun _ => (KeepsUnits.lift _).bind fun _ => (KeepsUnits.lift _).bind fun _ =>
    KeepsUnits.sample.bind fun _ => (KeepsUnits.lift _).bind fun _ => (KeepsUnits.lift _).bind fun _ =>
      (KeepsUnits.lift _).bind fun _ => (KeepsUnits.lift _).bind fun _ => (KeepsUnits.lift _).bind fun _ =>
        KeepsUnits.pure _

theorem layerTailU_keeps (c : Claim) (mu : List Val) (k : Val) (pt : List Val) (target : Val) :
    KeepsUnits (layerTailU c mu k pt target) :=
  (KeepsUnits.sumcheck _ _ _).bind fun _ => (KeepsUnits.nextScalars _).bind fun _ => (KeepsUnits.lift _).bind
    fun _ => (KeepsUnits.lift _).bind fun _ => KeepsUnits.sample.bind fun _ => KeepsUnits.lift _

variable {At : ∀ {α β : Type}, (Word → UInt64) → Builder → Transcript → Walk α → VerifierProgram β → (α → β) →
  (α → Builder → Prop) → Prop → (α → Prop) → Prop}

/-- A layer of the circuit at the largest height runs the stock layer of the class on the claim without the zeros. -/
theorem verifyLayerU_at (F : SwitchedExtract At) {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (w : Word → UInt64) (base : BaseWords w) (height : OneHot) (k d step : Nat) (c : Claim) (hc : ClaimBound c s)
    (hh : ∀ x ∈ height.entries, ValBound x s) (entries : 0 < height.entries.length) (four : 4 ≤ k)
    (top : height.high = k + d) (len : c.point.length = k + d - 3) :
    At w s t (Universal.KeccakGkr.verifyLayer height (k + d) step c)
      (LeanVM.Protocol.Verifier.verifyKeccakLayer k step (stockClaim w (k - 4) d c))
      (stockClaim w (k - 4) d) (fun q b => ClaimBound q b ∧ q.point.length = c.point.length)
      (OneHotAt w height k ∧ weightShape w c.weights ∧ ZerosAt (k - 4) d (c.point.map (eval w)))
      (fun q => weightShape w q.weights ∧ ZerosAt (k - 4) d (q.point.map (eval w))) := by
  rw [verifyLayerU_split,stockLayer_split]
  refine F.bind (F.ofChecked (layerHeadU_at hs ht w base height k d step c hc hh entries four top len)
    (layerHeadU_keeps ..)) ?_
  rintro ⟨mu,kappa,start,sels⟩ u b hb sb hu ⟨hm,hk,hy,hsel,nsel⟩
  let bits := middleBits (k - 4) d 1
  let rounds := sels.zip (c.point.map some)
  have rl : rounds.length = k + d - 3 := by simp [rounds,nsel,len]
  have bl : bits.length = rounds.length := by rw [middleBits_length,rl]; omega
  have hr : ∀ r ∈ rounds, ValBound r.1 b ∧ ∀ x ∈ r.2, ValBound x b :=
    zipRounds_bound hsel fun x hx => valBound_grow (hc.2.2.1 x hx) sb
  have snd : rounds.map (fun r => r.2.map (eval w)) = (c.point.map (eval w)).map some := by
    rw [show (fun r : Val × Option Val => r.2.map (eval w)) = Option.map (eval w) ∘ Prod.snd from rfl,
      ← List.map_map,List.map_snd_zip (by simp [nsel,len])]
    simp
  have fst : rounds.map (fun r => eval w r.1) = sels.map (eval w) := by
    rw [show (fun r : Val × Option Val => eval w r.1) = eval w ∘ Prod.fst from rfl,
      ← List.map_map,List.map_fst_zip (by simp [nsel,len])]
  have eqs : activeOf bits (rounds.map fun r => r.2.map (eval w)) = (stockClaim w (k - 4) d c).point.map some := by
    rw [snd,activeOf_map,activeOf_middle _ _ _ _ (by simp [len]; omega)]
    rfl
  have sc := F.sumcheck start 3 rounds bits base hb hu hy hr bl
  rw [eqs] at sc
  refine F.bind (F.imp sc (fun _ _ h => h) (fun ok => fst.trans ok.2) (fun _ _ h => h)) ?_
  rintro ⟨pt,target⟩ u' b' hb' bb hu' ⟨hp,hy',pl⟩
  have ptLen : (pt.map (eval w)).length = k - 4 + d + 1 := by simp [pl,rl]; omega
  show At w b' u' (layerTailU c mu kappa pt target) (stockPack (weightExpansion w c.weights) (mu.map (eval w))
    (eval w kappa) (activeOf bits (pt.map (eval w)),eval w target)) _ _ _ _
  rw [activeOf_middle _ _ _ _ ptLen]
  refine F.imp (F.ofChecked (layerTailU_at hb' hu' w base (k - 4) d c mu kappa pt target
    (hc.2.2.2.grow (sb.trans bb)) (listBound_grow hm bb) (valBound_grow hk bb) hp hy') (layerTailU_keeps ..))
    (fun q b h => ⟨h.1,by rw [h.2,pl,rl,len]⟩) (fun ok => ok.1.1.2.1) ?_
  rintro q ⟨_,zeros⟩ ⟨shape,point⟩
  exact ⟨shape,by rw [point]; exact zeros.middle (by simpa using ptLen)⟩

end VerifierCircuit.Proof
