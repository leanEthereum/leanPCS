module

public import VerifierCircuit.Proof.KeccakUSlot
public import VerifierCircuit.Proof.KeccakWalk
import Batteries.Control.Lemmas

/-! # The Keccak reduction at a height that is data, against the stock reduction of the class

Under an assignment whose one-hot reads the KECCAK height `k` of the class and whose instance has `d` zeros past it,
the reduction of the circuit at the largest height `k + d` runs the stock reduction at `k` (`verifyKeccakU_at`). The
opening point of the circuit has the `d` zeros after the step coordinates of the class, and the stock point is the
point without them. The switched sumcheck enters through `SwitchedExtract`. -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal (switchedSumcheck)
open LeanVM.Protocol.Verifier (qkeccakSlotBits keccakSegmentBits keccakDepth keccakBits keccakInputWords KeccakClaim)

theorem CheckedAt.guard {w : Word → UInt64} {s : Builder} {t : Transcript} (p : Prop) [Decidable p] {pre : Prop}
    (hs : Allocated s) (ht : Ready t s) :
    CheckedAt w s t (guard p : Walk Unit) (Pure.pure ()) (fun _ => ()) (fun _ _ => p) pre (fun _ => True) := by
  constructor
  intro a u b run
  unfold _root_.guard at run
  split at run
  · cases run
    exact ⟨hs,le_rfl,ht,by assumption,fun sat => ⟨sat,fun _ => ⟨trivial,FrontRun.pure w t ()⟩⟩⟩
  · simp [Option.failure_eq_none] at run

theorem KeepsUnits.guard (p : Prop) [Decidable p] : KeepsUnits (guard p : Walk Unit) := by
  constructor
  intro s b t u a run
  unfold _root_.guard at run
  split at run
  · cases run
    exact ⟨rfl,rfl,List.prefix_refl _⟩
  · simp [Option.failure_eq_none] at run

/-- The guard, the segment challenge, the committed value and the first claim. -/
def startU (height : OneHot) (n : Nat) (inst out : List Val) (ov : Val) (ins : List Val) :
    Walk (Val × Claim) := do
  guard (inst.length = n ∧ out.length = keccakBits ∧ ins.length ≤ keccakInputWords ∧ 4 ≤ n ∧ height.high = n)
  let segment ← Transcript.samples keccakSegmentBits
  let committed ← Transcript.nextScalar
  let first ← firstCells inst out segment ov committed
  return (committed,first)

theorem verifyKeccakU_split (height : OneHot) (n : Nat) (inst out : List Val) (ov : Val) (ins : List Val)
    (iv : Val) :
    Universal.KeccakGkr.verifyKeccak height n inst out ov ins iv = (do
      let (committed,first) ← startU height n inst out ov ins
      let c ← (List.range keccakDepth).foldlM (fun c step => Universal.KeccakGkr.verifyLayer height n step c) first
      slotWalkU height n c first inst ins committed iv) := by
  simp only [verifyKeccakU_grouped,groupedKeccakU,startU,bind_assoc,pure_bind]

/-- The stock segment challenge, committed value and first claim. -/
def stockStartU (inst : List E) (out : List E × E) : VerifierProgram (E × KeccakClaim) := do
  let segment ← VerifierProgram.sampleChallenges keccakSegmentBits
  let cv ← VerifierProgram.readScalar
  pure (cv,LeanVM.Protocol.Verifier.keccakFirstClaim inst segment out cv)

theorem stockKeccakU_split (k : Nat) (inst : List E) (out ins : List E × E) :
    LeanVM.Protocol.Verifier.verifyKeccak k inst out ins = (do
      let (cv,first) ← stockStartU inst out
      let c ← LeanVM.Protocol.Verifier.keccakLayers k (List.range keccakDepth) first
      stockSlot k c first inst ins.1 cv ins.2) := by
  simp only [stockKeccak_grouped,stockStartU,stock_bind_assoc]
  rfl

theorem startU_keeps (height : OneHot) (n : Nat) (inst out : List Val) (ov : Val) (ins : List Val) :
    KeepsUnits (startU height n inst out ov ins) :=
  (KeepsUnits.guard _).bind fun _ => (KeepsUnits.samples _).bind fun _ => KeepsUnits.nextScalar.bind fun _ =>
    (KeepsUnits.lift _).bind fun _ => KeepsUnits.pure _

/-- The first claim of the circuit at the padded instance is the first stock claim of the class, with `d` zeros before
its segment coordinate. -/
theorem startU_at {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (w : Word → UInt64)
    (base : BaseWords w) (height : OneHot) (k d : Nat) (inst out : List Val) (ov : Val) (ins : List Val) (xs : List E)
    (hi : ListBound inst s) (ho : ListBound out s) (hv : ValBound ov s) (four : 4 ≤ k) {pre : Prop}
    (padded : pre → inst.map (eval w) = xs ++ List.replicate d 0) :
    CheckedAt w s t (startU height (k + d) inst out ov ins) (stockStartU xs (out.map (eval w),eval w ov))
      (fun r => (eval w r.1,stockClaim w (k - 4) d r.2))
      (fun r b => ValBound r.1 b ∧ ClaimBound r.2 b ∧ r.2.point.length = k + d - 3 ∧ weightShape w r.2.weights ∧
        inst.length = k + d ∧ height.high = k + d)
      pre (fun r => ZerosAt (k - 4) d (r.2.point.map (eval w))) := by
  unfold startU stockStartU
  refine CheckedAt.plainBind (p := Pure.pure ()) (k := fun _ => (do
      let segment ← VerifierProgram.sampleChallenges keccakSegmentBits
      let cv ← VerifierProgram.readScalar
      pure (cv,LeanVM.Protocol.Verifier.keccakFirstClaim xs segment (out.map (eval w),eval w ov) cv)))
    (CheckedAt.guard _ hs ht) fun _ u b hb sb hu ⟨nt,no,_,low,top⟩ => ?_
  apply ((samples_sized hb hu keccakSegmentBits).atAssignment w base pre).plainBind
  intro segment v e he be hv' ⟨hg,ng⟩
  have scalar := CheckedWalk.ofStage (nextScalar_stage he hv') (fun w h => nextScalar_stock w h.zero h.oneExt)
  apply (scalar.atAssignment w base pre).plainBind
  intro cv x f hf ef hx hcv
  let se := (sb.trans be).trans ef
  have xl (ok : pre) : xs.length = k := by
    have := congrArg List.length (padded ok)
    simp only [List.length_map,List.length_append,List.length_replicate,nt] at this
    omega
  let stock := LeanVM.Protocol.Verifier.keccakFirstClaim xs (segment.map (eval w)) (out.map (eval w),eval w ov) (eval w
                                                                                                                  cv)
  have fit (ok : pre) : k - 4 ≤ stock.point.length := by
    simp only [stock,LeanVM.Protocol.Verifier.keccakFirstClaim,List.length_append,List.length_drop,List.length_map,xl
                ok]
    omega
  refine CheckedAt.bind (p := Pure.pure (eval w cv,stock)) (k := Pure.pure)
    (v := fun first => (eval w cv,stockClaim w (k - 4) d first))
    (mid := fun first => ZerosAt (k - 4) d (first.point.map (eval w)))
    (CheckedAt.lift hx (firstCells_replay hf inst out segment ov cv (listBound_grow hi se) (listBound_grow ho se)
      (listBound_grow hg ef) (valBound_grow hv se) hcv).partial (firstCells_stock w base inst out segment ov cv).raw
      fun ok => (firstCells_stock w base inst out segment ov cv).imp fun first e => ?_) ?_
  · rw [padded ok,keccakFirstClaim_pad k d xs _ _ _ four (xl ok)] at e
    have point := congrArg KeccakClaim.point e
    simp only [claimValue,padClaim] at point
    refine ⟨by rw [point]; exact insertZeros_zerosAt _ _ _ (fit ok),?_⟩
    simp only [stockClaim,e]
    rw [unpadClaim_padClaim _ _ _ (fit ok)]
  intro first u₁ b₁ hb₁ xb hu₁ ⟨hfirst,hp,hw⟩
  have pl : first.point.length = k + d - 3 := by
    rw [hp,List.length_append,List.length_drop,nt,ng,show keccakSegmentBits = 1 by decide]
    omega
  exact CheckedAt.ret hb₁ hu₁ ⟨valBound_grow hcv xb,hfirst,pl,by rw [hw]; exact no,nt,top⟩ rfl fun ok => ok.2

variable {At : ∀ {α β : Type}, (Word → UInt64) → Builder → Transcript → Walk α → VerifierProgram β → (α → β) →
  (α → Builder → Prop) → Prop → (α → Prop) → Prop}

/-- The last sumcheck and the opening of the circuit at the largest height run the stock ones of the class. -/
theorem slotWalkU_at (F : SwitchedExtract At) {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (w : Word → UInt64) (base : BaseWords w) (height : OneHot) (k d : Nat) (c first : Claim) (inst ins : List Val)
    (committed iv : Val) (xs : List E) (hc : ClaimBound c s) (hf : ClaimBound first s) (hi : ListBound inst s)
    (hw : ListBound ins s) (hv : ValBound committed s) (hiv : ValBound iv s)
    (hh : ∀ x ∈ height.entries, ValBound x s) (entries : 0 < height.entries.length) (four : 4 ≤ k)
    (top : height.high = k + d) (nc : c.point.length = k + d - 3) (nf : first.point.length = k + d - 3)
    (nt : inst.length = k + d) (ni : ins.length = keccakInputWords) :
    At w s t (slotWalkU height (k + d) c first inst ins committed iv)
      (stockSlot k (stockClaim w (k - 4) d c) (stockClaim w (k - 4) d first) xs (ins.map (eval w)) (eval w committed)
        (eval w iv))
      (fun r => (removeZeros k d (r.1.map (eval w)),r.2.map (eval w))) (SliceBound (k + d))
      (OneHotAt w height k ∧ weightShape w c.weights ∧ weightShape w first.weights ∧
        ZerosAt (k - 4) d (c.point.map (eval w)) ∧ ZerosAt (k - 4) d (first.point.map (eval w)) ∧
        inst.map (eval w) = xs ++ List.replicate d 0)
      (fun r => ZerosAt k d (r.1.map (eval w))) := by
  rw [slotWalkU_split,stockSlot_split]
  refine F.bind (F.ofChecked (slotHeadU_at hs ht w base height k d c committed iv hc.1 hv hiv hh entries top
    (fun ok => ok.1)) (slotHeadU_keeps ..)) ?_
  rintro ⟨g,value,sels⟩ u b hb sb hu ⟨hg,hvalue,hsel,nsel⟩
  let bits := middleBits k d qkeccakSlotBits
  let rounds := sels.map fun sel => (sel,(none : Option Val))
  have hr : ∀ r ∈ rounds, ValBound r.1 b ∧ ∀ x ∈ r.2, ValBound x b := by
    intro r hr'
    obtain ⟨sel,hs',e⟩ := List.mem_map.mp hr'
    rw [← e]
    exact ⟨hsel sel hs',fun x hx => nomatch hx⟩
  have rl : rounds.length = k + d + qkeccakSlotBits := by simp [rounds,nsel]
  have bl : bits.length = rounds.length := by rw [middleBits_length,rl]
  have eqs : activeOf bits (rounds.map fun r => r.2.map (eval w)) = List.replicate (k + qkeccakSlotBits) none := by
    have : rounds.map (fun r => r.2.map (eval w)) = List.replicate (k + d + qkeccakSlotBits) none := by
      simp [rounds,List.map_map,Function.comp_def,nsel]
    rw [this,activeOf_middle_replicate]
  have fst : rounds.map (fun r => eval w r.1) = sels.map (eval w) := by simp [rounds,Function.comp_def]
  have sc := F.sumcheck value 3 rounds bits base hb hu hvalue hr bl
  rw [eqs] at sc
  refine F.bind (F.imp sc (fun _ _ h => h) (fun ok => fst.trans ok.2) (fun _ _ h => h)) ?_
  rintro ⟨pt,target⟩ u' b' hb' bb hu' ⟨hp,hy,pl⟩
  have ptLen : (pt.map (eval w)).length = k + d + qkeccakSlotBits := by simp [pl,rl]
  show At w b' u' (slotTailU (k + d) c first inst ins g pt target) (stockSlotTail k (stockClaim w (k - 4) d c)
    (stockClaim w (k - 4) d first) xs (ins.map (eval w)) (eval w g) (activeOf bits (pt.map (eval w)))
      (eval w target)) _ _ _ _
  rw [activeOf_middle _ _ _ _ ptLen]
  let sb' := sb.trans bb
  refine F.imp (F.ofChecked (slotTailU_at hb' hu' w base k d c first inst ins g pt target xs (hc.grow sb')
    (hf.grow sb') (listBound_grow hi sb') (listBound_grow hw sb') (valBound_grow hg bb) hp hy four nc nf nt ni
      (by rw [pl,rl])) (slotTailU_keeps ..)) (fun _ _ h => h) ?_ ?_
  · rintro ⟨⟨⟨_,sc,sf,zc,zf,inst'⟩,_⟩,zeros⟩
    exact ⟨sc,sf,zc,zf,inst',zeros.middle (by simpa using ptLen)⟩
  · rintro r ⟨_,zeros⟩ e
    rw [e]
    exact zeros.middle (by simpa using ptLen)

/-- The layers of the circuit at the largest height run the stock layers of the class. -/
theorem verifyLayersU_at (F : SwitchedExtract At) {s : Builder} {t : Transcript} (hs : Allocated s)
    (ht : Ready t s) (w : Word → UInt64) (base : BaseWords w) (height : OneHot) (k d : Nat) (steps : List Nat)
    (c : Claim) (hc : ClaimBound c s) (hh : ∀ x ∈ height.entries, ValBound x s) (entries : 0 < height.entries.length)
    (four : 4 ≤ k) (top : height.high = k + d) (len : c.point.length = k + d - 3) :
    At w s t (steps.foldlM (fun a i => Universal.KeccakGkr.verifyLayer height (k + d) i a) c)
      (LeanVM.Protocol.Verifier.keccakLayers k steps (stockClaim w (k - 4) d c))
      (stockClaim w (k - 4) d) (fun q b => ClaimBound q b ∧ q.point.length = c.point.length)
      (OneHotAt w height k ∧ weightShape w c.weights ∧ ZerosAt (k - 4) d (c.point.map (eval w)))
      (fun q => weightShape w q.weights ∧ ZerosAt (k - 4) d (q.point.map (eval w))) := by
  induction steps generalizing s t c with
  | nil => exact F.ofChecked (CheckedAt.ret hs ht ⟨hc,rfl⟩ rfl fun ok => ok.2) (KeepsUnits.pure c)
  | cons i steps ih =>
    simp only [List.foldlM_cons,LeanVM.Protocol.Verifier.keccakLayers]
    refine F.bind (verifyLayerU_at F hs ht w base height k d i c hc hh entries four top len) ?_
    intro a u b hb sb hu ⟨ha,na⟩
    exact F.imp (ih hb hu a ha (fun x hx => valBound_grow (hh x hx) sb)
      (na.trans len)) (fun _ _ h => ⟨h.1,h.2.trans na⟩)
      (fun ok => ⟨ok.1.1,ok.2⟩) (fun _ _ h => h)

/-- **The extract direction of the Keccak reduction.** Under an assignment whose one-hot reads the KECCAK height `k` of
the class and whose instance is the stock instance followed by `d` zeros, the reduction of the circuit at the largest
height `k + d` runs the stock reduction of the class. Its opening point is the stock point with `d` zeros after the
step coordinates. -/
theorem verifyKeccakU_at (F : SwitchedExtract At) {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (w : Word → UInt64) (base : BaseWords w) (height : OneHot) (k d : Nat) (inst out : List Val) (ov : Val)
    (ins : List Val) (iv : Val) (xs : List E) (hi : ListBound inst s) (ho : ListBound out s) (hv : ValBound ov s)
    (hw : ListBound ins s) (hiv : ValBound iv s) (hh : ∀ x ∈ height.entries, ValBound x s)
    (entries : 0 < height.entries.length) (four : 4 ≤ k) (ni : ins.length = keccakInputWords) :
    At w s t (Universal.KeccakGkr.verifyKeccak height (k + d) inst out ov ins iv)
      (LeanVM.Protocol.Verifier.verifyKeccak k xs (out.map (eval w),eval w ov) (ins.map (eval w),eval w iv))
      (fun r => (removeZeros k d (r.1.map (eval w)),r.2.map (eval w))) (SliceBound (k + d))
      (OneHotAt w height k ∧ inst.map (eval w) = xs ++ List.replicate d 0)
      (fun r => ZerosAt k d (r.1.map (eval w))) := by
  rw [verifyKeccakU_split,stockKeccakU_split]
  refine F.bind (F.ofChecked (startU_at hs ht w base height k d inst out ov ins xs hi ho hv four (fun ok => ok.2))
    (startU_keeps ..)) ?_
  rintro ⟨cv,first⟩ u b hb sb hu ⟨hcv,hfirst,nf,shape,nt,top⟩
  refine F.bind (F.imp (verifyLayersU_at F hb hu w base height k d (List.range keccakDepth) first hfirst
    (fun x hx => valBound_grow (hh x hx) sb) entries four top nf) (fun _ _ h => h)
    (fun ok => ⟨ok.1.1,shape,ok.2⟩) (fun _ _ h => h)) ?_
  rintro c u' b' hb' bb hu' ⟨hc,nc⟩
  let sb' := sb.trans bb
  exact F.imp (slotWalkU_at F hb' hu' w base height k d c first inst ins cv iv xs hc (hfirst.grow bb)
    (listBound_grow hi sb') (listBound_grow hw sb') (valBound_grow hcv bb) (valBound_grow hiv sb')
    (fun x hx => valBound_grow (hh x hx) sb') entries four top (nc.trans nf) nf nt ni) (fun _ _ h => h)
    (fun ok => ⟨ok.1.1.1,ok.2.1,shape,ok.2.2,ok.1.2,ok.1.1.2⟩) (fun _ _ h => h)

end VerifierCircuit.Proof
