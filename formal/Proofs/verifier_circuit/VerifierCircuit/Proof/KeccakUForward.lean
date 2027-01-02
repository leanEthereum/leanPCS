module

public import VerifierCircuit.Proof.KeccakUForwardLayer
public import VerifierCircuit.Proof.KeccakUWalk

/-! # The honest direction of the Keccak reduction at a height that is data

From a stock run of the reduction of the class at the KECCAK height `k`, the reduction of the circuit at the largest
height `k + d` replays it when the one-hot names `k` and the instance names the stock instance followed by `d` zeros
(`verifyKeccakU_forward`). Each claim of the circuit names the stock claim with `d` zeros before its segment
coordinate, and the opening point names the stock point with `d` zeros after the step coordinates. The switched
sumcheck enters through `SwitchedHonest`. -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal (switchedSumcheck)
open Spec.VerifierCircuit.Universal.KeccakGkr (activeRounds)
open LeanVM.Protocol.Verifier (qkeccakSlotBits keccakSegmentBits keccakDepth keccakBits keccakInputWords KeccakClaim)

/-- The guard, the segment challenge, the committed value and the first claim replay the stock ones. The first claim
names the stock claim with zeros. -/
theorem startU_forward {s : Builder} (t : Transcript) (height : OneHot) (k d : Nat) (inst out : List Val) (ov : Val)
    (ins : List Val) (xs os : List E) (ov' : E) (hi : ListBound inst s) (ho : ListBound out s) (hv : ValBound ov s)
    (four : 4 ≤ k) (nt : inst.length = k + d) (no : out.length = keccakBits) (ni : ins.length ≤ keccakInputWords)
    (top : height.high = k + d) (vi : NamedList s inst (xs ++ List.replicate d 0)) (vo : NamedList s out os)
    (vv : NamedValue s eval ov ov') :
    Forward s t (startU height (k + d) inst out ov ins) (stockStartU xs (os,ov'))
      (fun r b => ValBound r.1 b ∧ ClaimBound r.2 b ∧ r.2.point.length = k + d - 3)
      (fun w r y => eval w r.1 = y.1 ∧ NamedClaimU (k - 4) d w r.2 y.2) := by
  have pass : inst.length = k + d ∧ out.length = keccakBits ∧ ins.length ≤ keccakInputWords ∧ 4 ≤ k + d ∧
      height.high = k + d := ⟨nt,no,ni,by omega,top⟩
  have xl : xs.length = k := by
    have := congrArg List.length (vi (hints s) fun _ _ => rfl)
    simp only [List.length_map,List.length_append,List.length_replicate,nt] at this
    omega
  unfold startU stockStartU
  simp only [_root_.guard,ite_eq_left pass,pure_bind]
  apply (challengeList_forward s t keccakSegmentBits).bind
  intro segment u b segment' sb ⟨hg,ng⟩ vg
  apply (nextScalar_forward b u).bind
  intro cv v e cv' be hcv ncv
  let se := sb.trans be
  let init := LeanVM.Protocol.Verifier.keccakFirstClaim xs segment' (os,ov') cv'
  have first : Forward e v (liftM (firstCells inst out segment ov cv)) (pure (padClaim (k - 4) d init))
      (FirstBound inst out segment) (fun w a y => claimValue w a = y) := by
    apply Forward.lift _ _ (fun he => firstCells_replay he inst out segment ov cv (listBound_grow hi se.size)
      (listBound_grow ho se.size) (listBound_grow hg be.size) (valBound_grow hv se.size) hcv)
    intro w base hw
    have prev := se.agrees w hw
    refine (firstCells_stock w base inst out segment ov cv).imp fun a h => ?_
    have ei : inst.map (eval w) = xs ++ List.replicate d 0 := vi w prev
    have eg : segment.map (eval w) = segment' := vg w (be.agrees w hw)
    have eo : out.map (eval w) = os := vo w prev
    rw [h,ei,eg,eo,vv w prev,ncv w hw,keccakFirstClaim_pad k d xs _ _ _ four xl]
  apply first.recordValue
  intro a tr f ef ⟨hfirst,hp,hw⟩ na
  have pl : a.point.length = k + d - 3 := by
    rw [hp,List.length_append,List.length_drop,nt,ng,show keccakSegmentBits = 1 by decide]
    omega
  exact Forward.pure (cv,a) (cv',init) ⟨valBound_grow hcv ef.size,hfirst,pl⟩ fun w h =>
    ⟨ncv w (ef.agrees w h),by rw [hw]; exact no,na w h⟩

theorem startU_ground (height : OneHot) (n : Nat) (inst out : List Val) (ov : Val) (ins : List Val) :
    SpongeRuns (startU height n inst out ov ins) (·.ground = none) (·.ground = none) :=
  (SpongeRuns.guard _ _).bind fun _ => (samples_ground _).bind fun _ => (nextScalar_ground _).bind fun _ =>
    (SpongeRuns.lift _ _).bind fun _ => SpongeRuns.pure _ _

/-- The challenge of the last sumcheck and its claim replay the stock ones, and the selectors read as the middle
pattern. -/
theorem slotHeadU_forward {s : Builder} (t : Transcript) (height : OneHot) (k d : Nat) (c : Claim)
    (committed iv : Val) (x cv iv' : E) (hc : ValBound c.value s) (hv : ValBound committed s)
    (hiv : ValBound iv s) (hh : ∀ y ∈ height.entries, ValBound y s) (entries : 0 < height.entries.length)
    (top : height.high = k + d) (vc : NamedValue s eval c.value x) (vcv : NamedValue s eval committed cv)
    (viv : NamedValue s eval iv iv') (onehot : ∀ w, Agrees w s → OneHotAt w height k) :
    Forward s t (slotHeadU height c committed iv)
      (do let g ← VerifierProgram.sampleChallenge
          pure (g,x + g * (cv + g * iv')))
      (fun r b => ValBound r.1 b ∧ ValBound r.2.1 b ∧ ListBound r.2.2 b ∧ r.2.2.length = k + d + qkeccakSlotBits)
      (fun w r y => (eval w r.1,eval w r.2.1) = y ∧
        r.2.2.map (eval w) = (middleBits k d qkeccakSlotBits).map bitValue) := by
  unfold slotHeadU
  apply (sample_forward s t).bind
  intro g u b g' sb hg vg
  have combine : Forward b u (liftM (layerCombine g c.value committed iv)) (pure (x + g' * (cv + g' * iv')))
      ValBound (fun w a y => eval w a = y) := by
    apply Forward.lift _ _ (fun hb => layerCombine_replay hb _ _ _ _ hg (valBound_grow hc sb.size)
      (valBound_grow hv sb.size) (valBound_grow hiv sb.size))
    intro w base hw
    have prev := sb.agrees w hw
    simpa only [vc w prev,vg w hw,vcv w prev,viv w prev] using layerCombine_reads w base g c.value committed iv
  apply combine.recordValue
  intro value v e be hvalue nvalue
  let se := sb.trans be
  refine Forward.bind (p := Pure.pure ()) (k := fun _ => Pure.pure (g',x + g' * (cv + g' * iv')))
    (Forward.lift (activeRounds height 0 qkeccakSlotBits) () (fun he => Replay.withResult (activeRounds_replay he
      height 0 qkeccakSlotBits fun y hy => valBound_grow (hh y hy) se.size)
      (activeRounds_length height 0 qkeccakSlotBits entries))
      (R := fun w sels _ => sels.map (eval w) = (middleBits k d qkeccakSlotBits).map bitValue)
      fun w base hw => (activeRounds_reads w base height k 0 qkeccakSlotBits).imp fun sels e => by
        rw [e (onehot w (se.agrees w hw)),slotSelectors height k d top]) ?_
  intro sels u₁ b₁ _ eb ⟨hsel,nsel⟩ vsel
  refine Forward.pure _ _ ⟨valBound_grow hg (be.trans eb).size,valBound_grow hvalue eb.size,hsel,
    by rw [nsel,top]; rfl⟩ fun w hw => ⟨?_,vsel w hw⟩
  exact Prod.ext (vg w ((be.trans eb).agrees w hw)) (nvalue w (eb.agrees w hw))

theorem slotHeadU_clear (height : OneHot) (c : Claim) (committed iv : Val) :
    SpongeRuns (slotHeadU height c committed iv) (·.ground = none) Clear :=
  sample_pending.bind fun _ => (SpongeRuns.lift _ _).bind fun _ => (SpongeRuns.lift _ _).bind fun _ =>
    SpongeRuns.pure _ _

/-- A stock claim of length `k - 3` padded by `d` zeros before its segment coordinate. -/
private theorem padded_length {k d : Nat} {xs : List Val} {ys : List E} {w : Word → UInt64}
    (h : xs.map (eval w) = insertZeros (k - 4) d ys) (len : xs.length = k + d - 3) (four : 4 ≤ k) :
    k - 4 ≤ ys.length := by
  have := congrArg List.length h
  simp only [List.length_map,len,insertZeros,List.length_append,List.length_take,List.length_drop,
    List.length_replicate] at this
  omega

/-- The slices and the opening of the circuit at the padded point replay the stock ones of the class. -/
theorem slotTailU_forward {s : Builder} (t : Transcript) (k d : Nat) (c first : Claim) (inst ins : List Val) (g : Val)
    (pt : List Val) (target : Val) (c' first' : KeccakClaim) (xs ys : List E) (g' : E) (ptK : List E) (target' : E)
    (hc : ClaimBound c s) (hf : ClaimBound first s) (hi : ListBound inst s) (hw : ListBound ins s)
    (hg : ValBound g s) (hp : ListBound pt s) (hy : ValBound target s) (four : 4 ≤ k)
    (nc : c.point.length = k + d - 3) (nf : first.point.length = k + d - 3) (nt : inst.length = k + d)
    (ni : ins.length = keccakInputWords) (np : pt.length = k + d + qkeccakSlotBits)
    (cc : ∀ w, Agrees w s → NamedClaimU (k - 4) d w c c') (fc : ∀ w, Agrees w s → NamedClaimU (k - 4) d w first first')
    (vi : NamedList s inst (xs ++ List.replicate d 0)) (vw : NamedList s ins ys) (vg : NamedValue s eval g g')
    (vp : NamedList s pt (insertZeros k d ptK)) (vy : NamedValue s eval target target') :
    ForwardOn s t (slotTailU (k + d) c first inst ins g pt target) (stockSlotTail k c' first' xs ys g' ptK target')
      (SliceBound (k + d))
      (fun w r y => (removeZeros k d (r.1.map (eval w)),r.2.map (eval w)) = y ∧ ZerosAt k d (r.1.map (eval w))) := by
  have self : Agrees (hints s) s := fun _ _ => rfl
  have xl : xs.length = k := by
    have := congrArg List.length (vi (hints s) self)
    simp only [List.length_map,List.length_append,List.length_replicate,nt] at this
    omega
  have fitc := padded_length (congrArg KeccakClaim.point (cc (hints s) self).2) nc four
  have fitf := padded_length (congrArg KeccakClaim.point (fc (hints s) self).2) nf four
  have fitK : k ≤ ptK.length := by
    have := congrArg List.length (vp (hints s) self)
    simp only [List.length_map,np,insertZeros,List.length_append,List.length_take,List.length_drop,
      List.length_replicate] at this
    omega
  unfold slotTailU stockSlotTail
  apply (scalarList_forward s t 64).onRecording.bind
  intro slices z f zs sf ⟨hz,nz⟩ vs
  have terminal : ForwardOn f z (liftM (sliceTerminal (k + d) c first inst ins g pt slices))
      (pure (stockSliceTerminal k c' first' xs ys g' ptK zs)) ValBound (fun w a y => eval w a = y) := by
    apply ForwardOn.lift _ _ (fun hb => sliceTerminal_partial hb (k + d) c first inst ins g pt slices
      (hc.grow sf.size) (hf.grow sf.size) (listBound_grow hi sf.size) (listBound_grow hw sf.size)
      (valBound_grow hg sf.size) (listBound_grow hp sf.size) hz)
    intro w base agree
    have prev := sf.agrees w agree
    obtain ⟨sc,ec⟩ := cc w prev
    obtain ⟨sf',ef⟩ := fc w prev
    refine (sliceTerminal_stock w base (k + d) c first inst ins g pt slices sc sf' ni np).imp fun y e => ?_
    have ei : inst.map (eval w) = xs ++ List.replicate d 0 := vi w prev
    have ew : ins.map (eval w) = ys := vw w prev
    have ep : pt.map (eval w) = insertZeros k d ptK := vp w prev
    have es : slices.map (eval w) = zs := vs w agree
    rw [e,ec,ef,ei,ew,vg w prev,ep,es]
    exact stockSliceTerminal_pad k d c' first' xs ys g' ptK zs four xl fitc fitf fitK
  apply terminal.recordValue
  intro val z' j fj hv nv
  let sj := sf.trans fj
  apply (assertEq_forward z' hv (valBound_grow hy sj.size) nv (fun w h => vy w (sj.agrees w h))).onRecording.bind
  intro _ tr k' _ jk _ _
  refine (Forward.pure (B := SliceBound (k + d)) (pt,slices) (ptK,zs)
    ⟨listBound_grow hp (sj.trans jk).size,listBound_grow hz (fj.trans jk).size,np,nz⟩ fun w h => ?_).onRecording
  have ep : pt.map (eval w) = insertZeros k d ptK := vp w ((sj.trans jk).agrees w h)
  refine ⟨?_,by rw [ep]; exact insertZeros_zerosAt _ _ _ fitK⟩
  rw [ep,removeZeros_insertZeros _ _ _ fitK,vs w ((fj.trans jk).agrees w h)]

variable {Fwd : ∀ {α β : Type}, Builder → Transcript → Walk α → VerifierProgram β → (α → Builder → Prop) →
  ((Word → UInt64) → α → β → Prop) → Prop}

/-- The last sumcheck and the opening of the circuit at the largest height replay the stock ones of the class. -/
theorem slotWalkU_forward (F : SwitchedHonest Fwd) {s : Builder} (t : Transcript) (ground : t.sponge.ground = none)
    (height : OneHot) (k d : Nat) (c first : Claim) (inst ins : List Val) (committed iv : Val)
    (c' first' : KeccakClaim) (xs ys : List E) (cv iv' : E) (hc : ClaimBound c s) (hf : ClaimBound first s)
    (hi : ListBound inst s) (hw : ListBound ins s) (hv : ValBound committed s) (hiv : ValBound iv s)
    (hh : ∀ x ∈ height.entries, ValBound x s) (entries : 0 < height.entries.length) (four : 4 ≤ k)
    (top : height.high = k + d) (nc : c.point.length = k + d - 3) (nf : first.point.length = k + d - 3)
    (nt : inst.length = k + d) (ni : ins.length = keccakInputWords)
    (cc : ∀ w, Agrees w s → NamedClaimU (k - 4) d w c c') (fc : ∀ w, Agrees w s → NamedClaimU (k - 4) d w first first')
    (vi : NamedList s inst (xs ++ List.replicate d 0)) (vw : NamedList s ins ys)
    (vcv : NamedValue s eval committed cv) (viv : NamedValue s eval iv iv')
    (onehot : ∀ w, Agrees w s → OneHotAt w height k) :
    Fwd s t (slotWalkU height (k + d) c first inst ins committed iv) (stockSlot k c' first' xs ys cv iv')
      (SliceBound (k + d))
      (fun w r y => (removeZeros k d (r.1.map (eval w)),r.2.map (eval w)) = y ∧ ZerosAt k d (r.1.map (eval w))) := by
  rw [slotWalkU_split,stockSlot_split]
  refine F.bind (F.ofForwardOn (slotHeadU_forward t height k d c committed iv c'.value cv iv' hc.1 hv hiv hh entries
    top (fun w hw => congrArg KeccakClaim.value (cc w hw).2) vcv viv onehot).onRecording (slotHeadU_keeps ..)) ?_
  rintro ⟨g,value,sels⟩ u b ⟨g',value'⟩ run sb ab ⟨hg,hvalue,hsel,nsel⟩ names
  let bits := middleBits k d qkeccakSlotBits
  let rounds := sels.map fun sel => (sel,(none : Option Val))
  have hr : ∀ r ∈ rounds, ValBound r.1 b ∧ ∀ x ∈ r.2, ValBound x b := by
    intro r hr'
    obtain ⟨sel,hs',e⟩ := List.mem_map.mp hr'
    rw [← e]
    exact ⟨hsel sel hs',fun x hx => nomatch hx⟩
  have rl : rounds.length = k + d + qkeccakSlotBits := by simp [rounds,nsel]
  have bl : bits.length = rounds.length := by rw [middleBits_length,rl]
  have none (w : Word → UInt64) :
      rounds.map (fun r => r.2.map (eval w)) = List.replicate (k + d + qkeccakSlotBits) none := by
    simp [rounds,List.map_map,Function.comp_def,nsel]
  have fst (w : Word → UInt64) : rounds.map (fun r => eval w r.1) = sels.map (eval w) := by
    simp [rounds,Function.comp_def]
  have clear := (slotHeadU_clear height c committed iv).run run ground
  have sc := F.sumcheck value 3 rounds bits value' _ clear.1 hvalue hr bl
    (fun w hw => congrArg Prod.snd (names w hw).1) (fun w _ => none w) (fun w hw => (fst w).trans (names w hw).2)
  rw [activeOf_middle_replicate] at sc
  refine F.bind sc ?_
  rintro ⟨pt,target⟩ u' b' ⟨ptK,y⟩ _ bb ab' ⟨hp,hy,pl⟩ names'
  have ptLen (w : Word → UInt64) : (pt.map (eval w)).length = k + d + qkeccakSlotBits := by simp [pl,rl]
  have point (w : Word → UInt64) (hw : Agrees w b') : pt.map (eval w) = insertZeros k d ptK := by
    obtain ⟨e,zeros⟩ := names' w hw
    have e₁ : activeOf bits (pt.map (eval w)) = ptK := congrArg Prod.fst e
    rw [← e₁,activeOf_middle _ _ _ _ (ptLen w),insertZeros_removeZeros _ _ _ (zeros.middle (ptLen w))]
  let sb' := sb.trans bb
  exact F.ofForwardOn (slotTailU_forward u' k d c first inst ins g pt target c' first' xs ys g' ptK y
    (hc.grow sb') (hf.grow sb') (listBound_grow hi sb') (listBound_grow hw sb') (valBound_grow hg bb) hp hy four nc nf
    nt ni (by rw [pl,rl]) (fun w h => cc w (ab w (ab' w h))) (fun w h => fc w (ab w (ab' w h)))
    (fun w h => vi w (ab w (ab' w h))) (fun w h => vw w (ab w (ab' w h)))
    (fun w h => congrArg Prod.fst (names w (ab' w h)).1) point (fun w h => congrArg Prod.snd (names' w h).1))
    (slotTailU_keeps ..)

/-- The layers of the circuit at the largest height replay the stock layers of the class. -/
theorem verifyLayersU_forward (F : SwitchedHonest Fwd) {s : Builder} (t : Transcript) (ground : t.sponge.ground = none)
    (height : OneHot) (k d : Nat) (steps : List Nat) (c : Claim) (q : KeccakClaim) (hc : ClaimBound c s)
    (hh : ∀ x ∈ height.entries, ValBound x s) (entries : 0 < height.entries.length) (four : 4 ≤ k)
    (top : height.high = k + d) (len : c.point.length = k + d - 3)
    (name : ∀ w, Agrees w s → NamedClaimU (k - 4) d w c q) (onehot : ∀ w, Agrees w s → OneHotAt w height k) :
    Fwd s t (steps.foldlM (fun a i => Universal.KeccakGkr.verifyLayer height (k + d) i a) c)
      (LeanVM.Protocol.Verifier.keccakLayers k steps q) (fun a b => ClaimBound a b ∧ a.point.length = k + d - 3)
      (NamedClaimU (k - 4) d) := by
  induction steps generalizing s t c q with
  | nil => exact F.ofForwardOn (Forward.pure (B := fun a b => ClaimBound a b ∧ a.point.length = k + d - 3) c q
      ⟨hc,len⟩ name).onRecording (KeepsUnits.pure c)
  | cons i steps ih =>
    simp only [List.foldlM_cons,LeanVM.Protocol.Verifier.keccakLayers]
    refine F.bind (verifyLayerU_forward F t ground height k d i c q hc hh entries four top len name onehot) ?_
    intro a u b z run sb ab ha names
    exact ih u ((verifyLayerU_ground height (k + d) i c).run run ground) a z ha.1
      (fun x hx => valBound_grow (hh x hx) sb) ha.2 names fun w h => onehot w (ab w h)

/-- **The honest direction of the Keccak reduction.** From a stock run of the reduction of the class at the KECCAK
height `k`, the reduction of the circuit at the largest height `k + d` replays it, where the one-hot names `k` and the
instance names the stock instance followed by `d` zeros. The opening point names the stock point with `d` zeros after
the step coordinates. -/
theorem verifyKeccakU_forward (F : SwitchedHonest Fwd) {s : Builder} (t : Transcript) (ground : t.sponge.ground = none)
    (height : OneHot) (k d : Nat) (inst out : List Val) (ov : Val) (ins : List Val) (iv : Val) (xs os : List E)
    (ov' : E) (ys : List E) (iv' : E) (hi : ListBound inst s) (ho : ListBound out s) (hv : ValBound ov s)
    (hw : ListBound ins s) (hiv : ValBound iv s) (hh : ∀ x ∈ height.entries, ValBound x s)
    (entries : 0 < height.entries.length) (four : 4 ≤ k) (nt : inst.length = k + d) (no : out.length = keccakBits)
    (ni : ins.length = keccakInputWords) (top : height.high = k + d) (vi : NamedList s inst (xs ++ List.replicate d 0))
    (vo : NamedList s out os) (vv : NamedValue s eval ov ov') (vw : NamedList s ins ys)
    (viv : NamedValue s eval iv iv') (onehot : ∀ w, Agrees w s → OneHotAt w height k) :
    Fwd s t (Universal.KeccakGkr.verifyKeccak height (k + d) inst out ov ins iv)
      (LeanVM.Protocol.Verifier.verifyKeccak k xs (os,ov') (ys,iv')) (SliceBound (k + d))
      (fun w r y => (removeZeros k d (r.1.map (eval w)),r.2.map (eval w)) = y ∧ ZerosAt k d (r.1.map (eval w))) := by
  rw [verifyKeccakU_split,stockKeccakU_split]
  refine F.bind (F.ofForwardOn (startU_forward t height k d inst out ov ins xs os ov' hi ho hv four nt no ni.le top
    vi vo vv).onRecording (startU_keeps ..)) ?_
  rintro ⟨cv,first⟩ u b ⟨cv',first'⟩ run sb ab ⟨hcv,hfirst,nf⟩ names
  have ground' := (startU_ground height (k + d) inst out ov ins).run run ground
  refine F.bind (verifyLayersU_forward F u ground' height k d (List.range keccakDepth) first first' hfirst
    (fun x hx => valBound_grow (hh x hx) sb) entries four top nf (fun w h => (names w h).2)
    fun w h => onehot w (ab w h)) ?_
  rintro c u' b' c' run' bb ab' ⟨hc,nc⟩ names'
  have ground'' := (SpongeRuns.foldlM (fun a i => verifyLayerU_ground height (k + d) i a) _ first).run run' ground'
  let sb' := sb.trans bb
  exact slotWalkU_forward F u' ground'' height k d c first inst ins cv iv c' first' xs ys cv' iv' hc (hfirst.grow bb)
    (listBound_grow hi sb') (listBound_grow hw sb') (valBound_grow hcv bb) (valBound_grow hiv sb')
    (fun x hx => valBound_grow (hh x hx) sb') entries four top nc nf nt ni names'
    (fun w h => (names w (ab' w h)).2) (fun w h => vi w (ab w (ab' w h))) (fun w h => vw w (ab w (ab' w h)))
    (fun w h => (names w (ab' w h)).1) (fun w h => viv w (ab w (ab' w h))) fun w h => onehot w (ab w (ab' w h))

end VerifierCircuit.Proof
