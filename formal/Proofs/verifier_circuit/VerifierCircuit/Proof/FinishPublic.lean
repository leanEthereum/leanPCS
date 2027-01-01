module

public import VerifierCircuit.Proof.FinishPorts
import Base.Keccak.Sponge
public import Spec.VerifierCircuit.Transcript

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

def byteReverseBit (j : Nat) := 8 * (7-j/8) + j%8

theorem publicChunk_bit (bytes : Vector UInt8 32) (k : Fin 4) (j : Nat) (hj : j < 64) :
    let chunk := (bytes.toList.drop (8*k.val)).take 8
    (littleEndianLane chunk.reverse 0).toNat.testBit (byteReverseBit j) =
      (littleEndianLane bytes.toList k).toNat.testBit j := by
  let chunk := (bytes.toList.drop (8*k.val)).take 8
  have sz : chunk.length = 8 := by simp [chunk]; omega
  have read (bs : List UInt8) (n z : Nat) (hz : z < 64) :
      (littleEndianLane bs n).toNat.testBit z = Spec.bitOf bs (64*n+z) := by
    simpa only [← BitVec.testBit_toNat,UInt64.toNat_toBitVec] using _root_.Base.Keccak.leLane_bit bs n hz
  change (littleEndianLane chunk.reverse 0).toNat.testBit _ = _
  have off : byteReverseBit j / 8 = 7-j/8 := by unfold byteReverseBit; omega
  have pos : byteReverseBit j % 8 = j%8 := by unfold byteReverseBit; omega
  have b : byteReverseBit j < 64 := by unfold byteReverseBit; omega
  have lo : (64*k.val+j) / 8 = 8*k.val + j/8 := by omega
  have hi : (64*k.val+j) % 8 = j%8 := by omega
  rw [read _ _ _ b,read _ _ _ hj]
  simp only [Nat.mul_zero,Nat.zero_add,Spec.bitOf,off,pos,lo,hi]
  rw [List.getD_eq_getElem _ _ (by simp [sz]; omega),List.getElem_reverse,
    List.getD_eq_getElem _ _ (by simp; omega)]
  simp only [sz,show 8-1-(7-j/8) = j/8 by omega]
  simp only [chunk,List.getElem_take,List.getElem_drop]

theorem publicChunk_pack {w : Word → UInt64} (base : Base w) {ids : List Word} (len : ids.length = 64)
    (bytes : Vector UInt8 32) (k : Fin 4) (i : Word)
    (publicWord : w i = littleEndianLane ((bytes.toList.drop (8*k.val)).take 8).reverse 0)
    (window : Window w i 0 ids) :
    let reversed := (List.range 64).map fun j => ids[byteReverseBit j]!
    packedLimbs w (reversed.map Val.ofWord) 0 = K.ofLane (littleEndianLane bytes.toList k) := by
  let rev := (List.range 64).map fun j => ids[byteReverseBit j]!
  have eq (j : Nat) (hj : j < 64) : w rev[j]! = bitWord ((littleEndianLane bytes.toList k).toNat.testBit j) := by
    have h : byteReverseBit j < ids.length := by rw [len]; unfold byteReverseBit; omega
    have hv := List.getElem_of_eq window.2 (i := byteReverseBit j) (by simpa using h)
    have ht := publicChunk_bit bytes k j hj
    simp only [bitValues,List.getElem_map,List.getElem_range,Nat.zero_add,publicWord,ht] at hv
    have hr : j < rev.length := by simpa [rev] using hj
    rw [getElem!_pos rev j hr]
    simpa only [rev,List.getElem_map,List.getElem_range,getElem!_pos ids (byteReverseBit j) h] using hv
  have ok (a : Word) (ha : a ∈ rev) : IsBit ⟨w a⟩ := by
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ha
    have he := eq j (by simpa [rev] using hj)
    rw [getElem!_pos rev j hj] at he
    rw [he]
    cases (littleEndianLane bytes.toList k).toNat.testBit j <;> first | exact Or.inl rfl | exact Or.inr rfl
  change packedLimbs w (rev.map Val.ofWord) 0 = _
  apply congrArg K.ofLane
  apply UInt64.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq ?_)
  intro j hj
  simp only [← BitVec.testBit_toNat,UInt64.toNat_toBitVec]
  change (packedLimbs w (rev.map Val.ofWord) 0).lane.toNat.testBit j = _
  rw [packed_word_bit w base rev 0 j (by simp [rev]) ok]
  have hr : j < rev.length := by simpa [rev] using hj
  have he := eq j hj
  rw [getElem!_pos rev j hr] at he
  simp [List.getD_eq_getElem?_getD,hr,he,bitWord]
  cases (littleEndianLane bytes.toList k).toNat.testBit j <;> rfl


def pubWord (bytes : Vector UInt8 32) (k : Fin 4) :=
  littleEndianLane ((bytes.toList.drop (8*k.val)).take 8).reverse 0
private def stockWord (bytes : Vector UInt8 32) (k : Fin 4) := littleEndianLane bytes.toList k

def publicLane (bytes : Vector UInt8 32) (k : Fin 4) : Build Word := do
  let i ← Word.free (pubWord bytes k)
  Word.expose i
  let bs ← bits i 0
  let rev := (List.range 64).map fun j => bs[byteReverseBit j]!
  return (← (← pack rev 0).limbs)[0]

private structure PublicSegment (bytes : Vector UInt8 32) (s t : Builder)
    (ks : List (Fin 4)) (ports outs : List Word) : Prop where
  allocated : Allocated t
  size : s.values.size ≤ t.values.size
  agrees : ∀ w, Agrees w t → Agrees w s
  ports_eq : t.circuit.ports = s.circuit.ports ++ ports.toArray
  portBounds : ∀ i ∈ ports, i < t.values.size
  bounds : ∀ o ∈ outs, o < t.values.size
  back : ∀ w, Base w → Holds w t → Holds w s ∧
    ∀ publicBytes, ports.map w = ks.map (pubWord publicBytes) → outs.map w = ks.map (stockWord publicBytes)
  forward : ∀ w, Agrees w t → Holds w s → Holds w t ∧ ports.map w = ks.map (pubWord bytes)

private theorem publicLane_spec (bytes : Vector UInt8 32) (k : Fin 4) {s : Builder} (hs : Allocated s) :
    ∃ port out t, (publicLane bytes k).run s = some (out,t) ∧ PublicSegment bytes s t [k] [port] [out] := by
  obtain ⟨i,b,free,hb,sb,ib,iname⟩ := free_replay hs (pubWord bytes k)
  let c : Builder := {b with circuit.ports := b.circuit.ports.push i}
  have expose : (Word.expose i).run b = some ((),c) := rfl
  obtain ⟨ids,d,unpack,len,bds,assigned,checked⟩ := bits_replay (s :=
      c) (show Allocated c from {hb with}) i ib 0 (by decide)
  simp only [Nat.sub_zero] at len
  let rev := (List.range 64).map fun j => ids[byteReverseBit j]!
  have lenRev : rev.length = 64 := by simp [rev]
  have mapRev : (List.range 64).map (fun j => (ids.map Val.ofWord)[byteReverseBit j]!) = rev.map Val.ofWord := by
    apply List.ext_getElem (by simp [rev])
    intro j hj _
    have h : j < 64 := by simpa using hj
    have pos : byteReverseBit j < ids.length := by rw [len]; unfold byteReverseBit; omega
    have pp : byteReverseBit j < (ids.map Val.ofWord).length := by simpa using pos
    simp only [rev,List.getElem_map,List.getElem_range,getElem!_pos (ids.map Val.ofWord) (byteReverseBit j) pp,
      getElem!_pos ids (byteReverseBit j) pos]
  have fits : 0 + (rev.map Val.ofWord).length ≤ 64 := by simp [lenRev]
  have bounds (v : Val) (hv : v ∈ rev.map Val.ofWord) : ValBound v d := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    have h := List.mem_range.mp hj
    have pos : byteReverseBit j < ids.length := by rw [len]; unfold byteReverseBit; omega
    rintro _ ⟨⟩ x hx
    simp [getElem!_pos ids (byteReverseBit j) pos] at hx
    rcases hx with rfl | rfl
    · exact bds _ (List.getElem_mem pos)
    · exact Nat.lt_trans Nat.zero_lt_one checked.allocated.base
  obtain ⟨v,e,packRun,he,de,bv⟩ := pack_replay checked.allocated _ _ fits bounds
  obtain ⟨out,t,limb,ht,et,bo⟩ := limbs_replay he v bv
  refine ⟨i,out[0],t,?_,ht,Nat.le_trans sb.size (Nat.le_trans checked.size (Nat.le_trans de.size et.size)),
    fun w a => sb.agrees (checked.agrees (de.agrees (et.agrees a))),?_,?_,?_,?_,?_⟩
  · simp [publicLane,free,expose,unpack]
    simp at mapRev
    rw [mapRev,packRun]
    simp [limb]
  · have p : b.circuit.ports = s.circuit.ports := by simp [Word.free] at free; obtain ⟨_,rfl⟩ := free; rfl
    rw [(limbs_ports _).eq limb,(pack_ports _ _).eq packRun,(bits_ports _ _).eq unpack]
    change b.circuit.ports.push i = _
    rw [p]; rfl
  · intro j hj
    obtain rfl := List.mem_singleton.mp hj
    exact ib.trans_le (checked.size.trans (de.size.trans et.size))
  · intro o ho
    obtain rfl := List.mem_singleton.mp ho
    exact bo _ (by simp)
  · intro w base holds
    obtain ⟨ra,readOut⟩ := (limbs_reads w base.fields.1 _).read limb holds.1
    obtain ⟨rd,readPack⟩ := (pack_reads w base _ _ fits).read packRun ra
    obtain ⟨copies,window⟩ := (checked.copies w base rd).mp ((de.copies w).mp ((et.copies w).mp holds.2))
    have rb : Raw w b := checked.back w base rd
    refine ⟨⟨((free_emits w _ free).mp rb).1,(sb.copies w).mp copies⟩,?_⟩
    intro target hp
    have original : w i = pubWord target k := List.cons.inj hp |>.1
    have value := publicChunk_pack base len target k i original window
    change packedLimbs w (rev.map Val.ofWord) 0 = _ at value
    have outEq := congrArg (fun x : E => x.c0.lane) (readOut.trans (readPack.trans (congrArg ofK value)))
    exact congrArg (fun x : UInt64 => [x]) outEq
  · intro w agree holds
    have ad := de.agrees (et.agrees agree)
    have ac := checked.agrees ad
    have base : Base w := base_reads ht agree
    have rawc : Raw w c := sb.raw w ac holds.1
    have rawd := checked.forward w ad rawc
    have win : Window w i 0 ids := ⟨fun j hj => by omega,assigned w ad⟩
    have copies := (checked.copies w base rawd).mpr ⟨(sb.copies w).mpr holds.2,win⟩
    exact ⟨⟨et.raw w agree (de.raw w (et.agrees agree) rawd),(et.copies w).mpr ((de.copies w).mpr copies)⟩,
      congrArg (fun x : UInt64 => [x]) (iname w ac)⟩

private theorem publicList_spec (bytes : Vector UInt8 32) (ks : List (Fin 4)) {s : Builder} (hs : Allocated s) :
    ∃ ports outs t, (ks.mapM (publicLane bytes)).run s = some (outs,t) ∧
      PublicSegment bytes s t ks ports outs := by
  induction ks generalizing s with
  | nil => exact ⟨[],[],s,rfl,hs,Nat.le_refl _,fun _ => id,by simp,by simp,by simp,
      fun _ _ h => ⟨h,by simp⟩,fun _ _ h => ⟨h,rfl⟩⟩
  | cons k ks ih =>
    obtain ⟨i,o,u,e,first⟩ := publicLane_spec bytes k hs
    obtain ⟨is,os,t,f,tail⟩ := ih first.allocated
    refine ⟨i::is,o::os,t,by simp [List.mapM_cons,e,f],tail.allocated,Nat.le_trans first.size tail.size,
      fun w aw => first.agrees w (tail.agrees w aw),?_,?_,?_,?_,?_⟩
    · rw [tail.ports_eq,first.ports_eq,Array.append_assoc]
      congr 1
      apply Array.toList_inj.mp
      simp
    · intro x hx
      exact (List.mem_cons.mp hx).elim (fun h => h ▸ Nat.lt_of_lt_of_le (first.portBounds i (by simp)) tail.size)
        (tail.portBounds x)
    · intro x hx
      exact (List.mem_cons.mp hx).elim (fun h => h ▸ Nat.lt_of_lt_of_le (first.bounds o (by simp)) tail.size)
        (tail.bounds x)
    · intro w base h
      obtain ⟨hu,ts⟩ := tail.back w base h
      obtain ⟨hs,fs⟩ := first.back w base hu
      refine ⟨hs,?_⟩
      intro bytes eq
      obtain ⟨head,rest⟩ := List.cons.inj eq
      exact List.cons_eq_cons.mpr ⟨(List.cons.inj (fs bytes (congrArg (fun x : UInt64 => [x]) head))).1,ts bytes rest⟩
    · intro w aw h
      obtain ⟨hu,hp⟩ := first.forward w (tail.agrees w aw) h
      obtain ⟨ht,hps⟩ := tail.forward w aw hu
      exact ⟨ht,List.cons_eq_cons.mpr ⟨(List.cons.inj hp).1,hps⟩⟩

/-- The four public ports and stock digest words, for arbitrary hints and public input. -/
theorem publicWords_spec (bytes : Vector UInt8 32) {s : Builder} (hs : Allocated s) :
    ∃ (ports : List Word) (out : Digest) (t : Builder), (publicWords bytes).run s = some (out,t) ∧
      Allocated t ∧ Bounded out t ∧ t.circuit.ports = s.circuit.ports ++ ports.toArray ∧
      (∀ w, Base w → Holds w t → Holds w s ∧ ∀ input : Vector UInt8 32,
        ports.map w = (List.range 4).map (fun k => littleEndianLane ((input.toList.drop (8*k)).take 8).reverse 0) →
        out.map w = Vector.ofFn (fun k => littleEndianLane input.toList k)) ∧
      (∀ w, Agrees w t → Holds w s → Holds w t ∧
        ports.map w = (List.range 4).map (fun k => littleEndianLane ((bytes.toList.drop (8*k)).take 8).reverse 0)) := by
  let ks := Vector.finRange 4
  obtain ⟨ports,os,t,run,seg⟩ := publicList_spec bytes ks.toList hs
  have eq : Array.toList <$> (Vector.toArray <$> publicWords bytes) = ks.toList.mapM (publicLane bytes) := by
    change Array.toList <$> (Vector.toArray <$> ks.mapM (publicLane bytes)) = _
    rw [Vector.toArray_mapM,Array.toList_mapM]; rfl
  rw [← eq] at run
  cases he : (publicWords bytes).run s with
  | none => simp [he] at run
  | some z =>
    obtain ⟨out,u⟩ := z
    simp [he] at run
    obtain ⟨rfl,rfl⟩ := run
    have be (input : Vector UInt8 32) : ks.toList.map (pubWord input) = (List.range 4).map
        (fun k => littleEndianLane ((input.toList.drop (8*k)).take 8).reverse 0) := by
      apply List.ext_getElem (by simp [ks])
      intros; simp [ks,pubWord]
    refine ⟨ports,out,u,rfl,seg.allocated,seg.bounds,seg.ports_eq,?_,?_⟩
    · intro w base holds
      obtain ⟨hs,back⟩ := seg.back w base holds
      refine ⟨hs,?_⟩
      intro input hp
      have le := back input (hp.trans (be input).symm)
      apply Vector.toList_inj.mp
      rw [Vector.toList_map]
      refine le.trans ?_
      apply List.ext_getElem (by simp [ks])
      intros; simp [ks,stockWord]
    · intro w aw h
      exact (seg.forward w aw h).imp_right (fun h => h.trans (be bytes))

end VerifierCircuit.Proof
