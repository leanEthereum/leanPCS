module

public import VerifierCircuit.Proof.KeccakULayer

/-! # The opening of the Keccak reduction at a height that is data, against the stock opening of the class

The last part of the circuit is the present challenge and combination (`slotHeadU`), the switched sumcheck over the
step coordinates at the largest height and the slot coordinates, and the present opening of the slices
(`slotTailU`). The opening point of the circuit has `d` zeros after the step coordinates of the class. -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal (switchedSumcheck)
open Spec.VerifierCircuit.Universal.KeccakGkr (activeRounds)
open LeanVM.Protocol.Verifier (qkeccakSlotBits KeccakClaim)

/-- The challenge of the last sumcheck, its claim and its selectors. -/
def slotHeadU (height : OneHot) (c : Claim) (committed iv : Val) : Walk (Val × Val × List Val) := do
  let g ← Transcript.sample
  let value ← layerCombine g c.value committed iv
  let sels ← activeRounds height 0 qkeccakSlotBits
  return (g,value,sels)

/-- The slices and the check of the opening. -/
def slotTailU (n : Nat) (c first : Claim) (inst ins : List Val) (g : Val) (pt : List Val) (target : Val) :
    Walk (List Val × List Val) := do
  let slices ← Transcript.nextScalars 64
  (← sliceTerminal n c first inst ins g pt slices).assertEq target
  return (pt,slices)

theorem slotWalkU_split (height : OneHot) (n : Nat) (c first : Claim) (inst ins : List Val) (committed iv : Val) :
    slotWalkU height n c first inst ins committed iv = (do
      let (g,value,sels) ← slotHeadU height c committed iv
      let (pt,target) ← switchedSumcheck value 3 (sels.map fun sel => (sel,none))
      slotTailU n c first inst ins g pt target) := by
  simp only [slotWalkU,slotHeadU,slotTailU,bind_assoc,pure_bind]

/-- The stock slices and check of the opening. -/
def stockSlotTail (k : Nat) (c first : KeccakClaim) (inst ins : List E) (g : E) (pt : List E) (target : E) :
    VerifierProgram (List E × List E) := do
  let slices ← VerifierProgram.readScalars 64
  VerifierProgram.require (stockSliceTerminal k c first inst ins g pt slices = target)
  pure (pt,slices)

theorem stockSlot_split (k : Nat) (c first : KeccakClaim) (inst ins : List E) (committed iv : E) :
    stockSlot k c first inst ins committed iv = (do
      let (g,value) ← (do let g ← VerifierProgram.sampleChallenge; pure (g,c.value + g * (committed + g * iv)))
      let (pt,target) ← LeanVM.Protocol.Verifier.sumcheck value 3 (List.replicate (k + qkeccakSlotBits) none)
      stockSlotTail k c first inst ins g pt target) := by
  simp only [stockSlot,stockSlotRound,stockSlotTail,stock_bind_assoc]
  rfl

theorem slotHeadU_keeps (height : OneHot) (c : Claim) (committed iv : Val) :
    KeepsUnits (slotHeadU height c committed iv) :=
  KeepsUnits.sample.bind fun _ => (KeepsUnits.lift _).bind fun _ => (KeepsUnits.lift _).bind fun _ => KeepsUnits.pure _

theorem slotTailU_keeps (n : Nat) (c first : Claim) (inst ins : List Val) (g : Val) (pt : List Val) (target : Val) :
    KeepsUnits (slotTailU n c first inst ins g pt target) :=
  (KeepsUnits.nextScalars _).bind fun _ => (KeepsUnits.lift _).bind fun _ => (KeepsUnits.lift _).bind fun _ =>
    KeepsUnits.pure _

/-- The selectors of the last sumcheck read as the middle pattern. -/
theorem slotSelectors (height : OneHot) (k d : Nat) (top : height.high = k + d) :
    (maskValues height.high k).drop 0 ++ List.replicate qkeccakSlotBits 1 =
      (middleBits k d qkeccakSlotBits).map bitValue := by
  rw [top,maskValues_split _ _ (by omega),middleBits_values,List.drop_zero,Nat.add_sub_cancel_left]

/-- The challenge of the circuit is the stock challenge, and the selectors of the last sumcheck read as the middle
pattern. -/
theorem slotHeadU_at {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (w : Word → UInt64)
    (base : BaseWords w) (height : OneHot) (k d : Nat) (c : Claim) (committed iv : Val) {pre : Prop}
    (hc : ValBound c.value s) (hv : ValBound committed s) (hiv : ValBound iv s)
    (hh : ∀ x ∈ height.entries, ValBound x s) (entries : 0 < height.entries.length) (top : height.high = k + d)
    (one : pre → OneHotAt w height k) :
    CheckedAt w s t (slotHeadU height c committed iv)
      (do let g ← VerifierProgram.sampleChallenge
          pure (g,eval w c.value + g * (eval w committed + g * eval w iv)))
      (fun r => (eval w r.1,eval w r.2.1))
      (fun r b => ValBound r.1 b ∧ ValBound r.2.1 b ∧ ListBound r.2.2 b ∧ r.2.2.length = k + d + qkeccakSlotBits)
      pre (fun r => r.2.2.map (eval w) = (middleBits k d qkeccakSlotBits).map bitValue) := by
  unfold slotHeadU
  apply (challenge_at hs ht w base _).plainBind
  intro g u b hb sb hu hg
  apply CheckedAt.letValue (fun x => (pure (eval w g,x) : VerifierProgram _))
    (CheckedAt.value hu (layerCombine_replay hb g c.value committed iv hg (valBound_grow hc sb) (valBound_grow hv sb)
      (valBound_grow hiv sb)).partial (layerCombine_reads w base g c.value committed iv).raw
      (fun _ => layerCombine_reads w base g c.value committed iv))
  intro value v e he be hv' hvalue
  refine CheckedAt.bind (p := Pure.pure ()) (k := fun _ => Pure.pure (eval w g,eval w value)) (v := fun _ => ())
    (mid := fun sels => sels.map (eval w) = (middleBits k d qkeccakSlotBits).map bitValue)
    (CheckedAt.lift hv' (Replay.withResult (activeRounds_replay he height 0 qkeccakSlotBits fun x hx =>
      valBound_grow (hh x hx) (sb.trans be)) (activeRounds_length height 0 qkeccakSlotBits entries)).partial
      (activeRounds_reads w base height k 0 qkeccakSlotBits).raw fun ok =>
        (activeRounds_reads w base height k 0 qkeccakSlotBits).imp fun sels e =>
          ⟨by rw [e (one ok),slotSelectors height k d top],rfl⟩) ?_
  intro sels u₁ b₁ hb₁ eb hu₁ hsels
  exact CheckedAt.ret hb₁ hu₁ ⟨valBound_grow hg (be.trans eb),valBound_grow hvalue eb,hsels.1,
    by rw [hsels.2,top]; rfl⟩ rfl fun ok => ok.2

/-- The opening of the circuit at the padded point checks the stock opening of the class. -/
theorem slotTailU_at {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (w : Word → UInt64)
    (base : BaseWords w) (k d : Nat) (c first : Claim) (inst ins : List Val) (g : Val) (pt : List Val) (target : Val)
    (xs : List E) (hc : ClaimBound c s) (hf : ClaimBound first s) (hi : ListBound inst s) (hw : ListBound ins s)
    (hg : ValBound g s) (hp : ListBound pt s) (hy : ValBound target s) (four : 4 ≤ k)
    (nc : c.point.length = k + d - 3) (nf : first.point.length = k + d - 3) (nt : inst.length = k + d)
    (ni : ins.length = LeanVM.Protocol.Verifier.keccakInputWords) (np : pt.length = k + d + qkeccakSlotBits) :
    CheckedAt w s t (slotTailU (k + d) c first inst ins g pt target)
      (stockSlotTail k (stockClaim w (k - 4) d c) (stockClaim w (k - 4) d first) xs (ins.map (eval w)) (eval w g)
        (removeZeros k d (pt.map (eval w))) (eval w target))
      (fun r => (removeZeros k d (r.1.map (eval w)),r.2.map (eval w))) (SliceBound (k + d))
      (weightShape w c.weights ∧ weightShape w first.weights ∧ ZerosAt (k - 4) d (c.point.map (eval w)) ∧
        ZerosAt (k - 4) d (first.point.map (eval w)) ∧ inst.map (eval w) = xs ++ List.replicate d 0 ∧
        ZerosAt k d (pt.map (eval w)))
      (fun r => r.1 = pt) := by
  have stock (slices : List Val) (ok : weightShape w c.weights ∧ weightShape w first.weights ∧
      ZerosAt (k - 4) d (c.point.map (eval w)) ∧ ZerosAt (k - 4) d (first.point.map (eval w)) ∧
      inst.map (eval w) = xs ++ List.replicate d 0 ∧ ZerosAt k d (pt.map (eval w))) :
      Reads w (sliceTerminal (k + d) c first inst ins g pt slices) (fun y => eval w y =
        stockSliceTerminal k (stockClaim w (k - 4) d c) (stockClaim w (k - 4) d first) xs (ins.map (eval w))
          (eval w g) (removeZeros k d (pt.map (eval w))) (slices.map (eval w))) := by
    obtain ⟨sc,sf,zc,zf,inst',zp⟩ := ok
    have xl : xs.length = k := by
      have := congrArg List.length inst'
      simp only [List.length_map,List.length_append,List.length_replicate,nt] at this
      omega
    refine (sliceTerminal_stock w base (k + d) c first inst ins g pt slices sc sf ni np).imp fun y e => ?_
    have fit (q : Claim) (nq : q.point.length = k + d - 3) : k - 4 ≤ (stockClaim w (k - 4) d q).point.length := by
      simp only [stockClaim,unpadClaim,removeZeros,claimValue,List.length_append,List.length_take,List.length_drop,
        List.length_map,nq]
      omega
    have pl : k ≤ (removeZeros k d (pt.map (eval w))).length := by
      simp only [removeZeros,List.length_append,List.length_take,List.length_drop,List.length_map,np]; omega
    have padded := stockSliceTerminal_pad k d (stockClaim w (k - 4) d c) (stockClaim w (k - 4) d first) xs
      (ins.map (eval w)) (eval w g) (removeZeros k d (pt.map (eval w))) (slices.map (eval w)) four xl (fit c nc)
      (fit first nf) pl
    simp only [stockClaim] at padded
    rw [padClaim_unpadClaim _ _ _ zc,padClaim_unpadClaim _ _ _ zf,← inst',insertZeros_removeZeros _ _ _ zp] at padded
    exact e.trans padded
  unfold slotTailU stockSlotTail
  apply ((scalars_sized hs ht 64).atAssignment w base _).plainBind
  intro slices u b hb sb hu ⟨hz,nz⟩
  apply CheckedAt.letValue (fun x => do
      VerifierProgram.require (x = eval w target)
      (pure (removeZeros k d (pt.map (eval w)),slices.map (eval w)) : VerifierProgram _))
    (CheckedAt.value hu (sliceTerminal_partial hb (k + d) c first inst ins g pt slices (hc.grow sb) (hf.grow sb)
      (listBound_grow hi sb) (listBound_grow hw sb) (valBound_grow hg sb) (listBound_grow hp sb) hz)
      (sliceTerminal_raw w base (k + d) c first inst ins g pt slices) (stock slices))
  intro val v e he be hv hval
  apply ((assertEq_stock he hv val target hval (valBound_grow hy (sb.trans be))).atAssignment w base _).plainBind
  intro _ x f hf' ef hx _
  exact CheckedAt.ret hf' hx ⟨listBound_grow hp ((sb.trans be).trans ef),listBound_grow hz (be.trans ef),np,nz⟩ rfl
    fun _ => rfl

end VerifierCircuit.Proof
