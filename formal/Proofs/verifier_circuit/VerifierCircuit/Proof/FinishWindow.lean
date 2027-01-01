module

public import VerifierCircuit.Proof.FinishPack
import Batteries.Control.Lemmas
import LeanPcs.Field

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

def bitWord (b : Bool) : UInt64 := if b then 1 else 0
def bitValues (v : UInt64) (start count : Nat) := (List.range count).map fun j => bitWord (v.toNat.testBit (start+j))

private def sumBits : List Bool → Nat → K
  | [],_ => 0
  | b :: bs,n => (if b then K.ofBits (2^n) else 0) + sumBits bs (n+1)

private theorem word_eval (w : Word → UInt64) (base : Base w) (i : Word) :
    eval w (.ofWord i) = ofK ⟨w i⟩ := by
  simp [eval,Val.ofWord,Val.fromLimbs,readExt,base.1,ofK]; rfl

private theorem bit_cases {v : UInt64} (h : IsBit ⟨v⟩) : v = 0 ∨ v = 1 :=
  h.imp (congrArg K.lane) (congrArg K.lane)

private theorem packed_sumBits (w : Word → UInt64) (base : Base w) (ids : List Word) (n : Nat)
    (ok : ∀ i ∈ ids, IsBit ⟨w i⟩) :
    packedLimbs w (ids.map Val.ofWord) n = sumBits (ids.map (fun i => w i == 1)) n := by
  induction ids generalizing n with
  | nil => rfl
  | cons a ids ih =>
    simp only [List.map_cons,packedLimbs,sumBits,word_eval w base,LeanVM.Parameters.ofK_def]
    rw [ih _ (fun i h => ok i (List.mem_cons_of_mem _ h))]
    rcases bit_cases (ok a (by simp)) with h | h <;> rw [h]
    · change (0 : K) * _ + _ = 0 + _; rw [zero_mul]
    · change (1 : K) * _ + _ = _ + _; rw [one_mul]; rfl

private theorem test_sumBits (bs : List Bool) (n j : Nat) (bound : n + bs.length ≤ 64) :
    (sumBits bs n).lane.toNat.testBit j = (decide (n ≤ j) && bs.getD (j-n) false) := by
  induction bs generalizing n with
  | nil => simp [sumBits]
  | cons b bs ih =>
    have lt : n < 64 := by simp only [List.length_cons] at bound; omega
    have hb : n+1+bs.length ≤ 64 := by simp only [List.length_cons] at bound; omega
    have p : 2^n < UInt64.size := Nat.pow_lt_pow_right (by decide) lt
    have mono : (K.ofBits (2 ^ n)).lane.toNat.testBit j = decide (n = j) := by
      change (UInt64.ofNat (2^n)).toNat.testBit j = _
      rw [UInt64.toNat_ofNat_of_lt' p,Nat.testBit_two_pow]
    have add (a b : K) : (a+b).lane.toNat.testBit j = (a.lane.toNat.testBit j ^^ b.lane.toNat.testBit j) := by
      change (a.lane ^^^ b.lane).toNat.testBit j = _
      rw [UInt64.toNat_xor,Nat.testBit_xor]
    simp only [sumBits,add,ih (n+1) hb]
    by_cases prev : j < n
    · have h' : ¬ n ≤ j := by omega
      have h'' : ¬ n+1 ≤ j := by omega
      cases b <;> simp [h',h'',mono,Nat.ne_of_gt prev]
    by_cases eq : j = n
    · subst j
      cases b <;> simp [mono]
    · have hj : n+1 ≤ j := by omega
      have hs : j-n = (j-(n+1))+1 := by omega
      cases b <;> simp [hs,hj,Nat.le_of_succ_le hj,mono,Ne.symm eq]

theorem packed_word_bit (w : Word → UInt64) (base : Base w) (ids : List Word) (start j : Nat)
    (fits : start + ids.length ≤ 64) (ok : ∀ i ∈ ids, IsBit ⟨w i⟩) :
    (packedLimbs w (ids.map Val.ofWord) start).lane.toNat.testBit j =
      (decide (start ≤ j) && (ids.map (fun i => w i == 1)).getD (j-start) false) := by
  rw [packed_sumBits w base ids start ok]
  exact test_sumBits _ _ _ (by simpa using fits)

private theorem bits_word_ext {x y : UInt64} (h : ∀ j < 64, x.toNat.testBit j = y.toNat.testBit j) : x = y := by
  apply UInt64.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq ?_)
  intro j hj
  simpa only [← BitVec.testBit_toNat,UInt64.toNat_toBitVec] using h j hj

/-- Zero low bits and the successive upper bits, in recorder order. -/
def Window (w : Word → UInt64) (i : Word) (start : Nat) (ids : List Word) : Prop :=
  (∀ j < start, (w i).toNat.testBit j = false) ∧ ids.map w = bitValues (w i) start ids.length

private theorem window_iff (w : Word → UInt64) (base : Base w) (i : Word) (n : Nat) (ids : List Word)
    (len : n + ids.length = 64) :
    ((∀ j ∈ ids, IsBit ⟨w j⟩) ∧ ofK (packedLimbs w (ids.map Val.ofWord) n) = eval w (.ofWord i)) ↔
      Window w i n ids := by
  rw [word_eval w base,LeanVM.Parameters.ofK_injective.eq_iff]
  let bs := ids.map (fun j => w j == 1)
  have eqAt (j : Nat) (ok : ∀ j ∈ ids, IsBit ⟨w j⟩) :
      (packedLimbs w (ids.map Val.ofWord) n).lane.toNat.testBit j = (decide (n ≤ j) && bs.getD (j-n) false) := by
    rw [packed_sumBits w base ids n ok]
    exact test_sumBits _ _ _ (by simpa using len.le)
  have get (k : Nat) (h : k < ids.length) : bs.getD k false = (w ids[k] == 1) := by
    simp [bs,List.getD_eq_getElem?_getD,h]
  constructor
  · rintro ⟨ok,packed⟩
    have atBit (j : Nat) : (w i).toNat.testBit j = (decide (n ≤ j) && bs.getD (j-n) false) := by
      have he := eqAt j ok
      rw [packed] at he
      exact he
    constructor
    · intro j hj
      simpa [Nat.not_le_of_gt hj] using atBit j
    · apply List.ext_getElem (by simp [bitValues])
      intro j hj hj'
      simp only [List.length_map] at hj
      have bx := atBit (n+j)
      simp only [Nat.le_add_right,decide_true,Bool.true_and,Nat.add_sub_cancel_left,get j hj] at bx
      simp only [bitValues,List.getElem_map,List.getElem_range,bitWord]
      rcases bit_cases (ok _ (List.getElem_mem hj)) with he | he <;> simp [he,bx]
  · rintro ⟨low,high⟩
    have atIndex (j : Nat) (hj : j < ids.length) : w ids[j] = bitWord ((w i).toNat.testBit (n+j)) := by
      have he := List.getElem_of_eq high (i := j) (by simpa using hj)
      simpa [bitValues] using he
    have ok (j : Word) (h : j ∈ ids) : IsBit ⟨w j⟩ := by
      obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp h
      rw [atIndex k hk]
      cases (w i).toNat.testBit (n+k) <;> first | exact Or.inl rfl | exact Or.inr rfl
    refine ⟨ok,congrArg K.ofLane (bits_word_ext ?_)⟩
    intro j hj
    rw [eqAt _ ok]
    by_cases h : n ≤ j
    · have k : j-n < ids.length := by omega
      rw [decide_eq_true h,Bool.true_and,get _ k,atIndex _ k,Nat.add_sub_of_le h]
      cases (w i).toNat.testBit j <;> rfl
    · simp [h,low j (by omega)]

theorem bits_replay {s : Builder} (hs : Allocated s) (i : Word) (hi : i < s.values.size) (n : Nat) (hn : n ≤ 64) :
    ∃ ids t, (bits i n).run s = some (ids.map Val.ofWord,t) ∧ ids.length = 64-n ∧
      (∀ j ∈ ids, j < t.values.size) ∧
      (∀ w, Agrees w t → ids.map w = bitValues (w i) n ids.length) ∧
      Checks s t (fun w => Window w i n ids) := by
  let bs := (List.range (64-n)).map fun j => (hints s i).toNat.testBit (n+j)
  obtain ⟨ids,u,bu,binds,chk⟩ := booleans_spec hs bs
  have len : ids.length = 64-n := by simpa [bs] using binds.length_eq.symm
  have fits : n + (ids.map Val.ofWord).length ≤ 64 := by simp [len]; omega
  have bounds (j : Word) (h : j ∈ ids) : j < u.values.size := by
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp h
    exact (binds.get (binds.length_eq.symm ▸ hk) hk).1
  have valBound (a : Val) (h : a ∈ ids.map Val.ofWord) : ValBound a u := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    rintro _ ⟨⟩ k hk
    simp at hk
    rcases hk with rfl | rfl
    · exact bounds _ hj
    · exact Nat.lt_trans Nat.zero_lt_one chk.allocated.base
  obtain ⟨v,r,pr,hr,ur,bv⟩ := pack_replay chk.allocated _ n fits valBound
  have ib : Bounded #v[i,0,0] r := by
    intro j hj
    simp at hj
    rcases hj with rfl | rfl
    · exact Nat.lt_of_lt_of_le hi (Nat.le_trans chk.size ur.size)
    · exact Nat.lt_trans Nat.zero_lt_one hr.base
  obtain ⟨t,he,assertion⟩ := assertEq_cells hr bv ib 0
  have he' : (v.assertEq (.ofWord i)).run r = some ((),t) := he
  have val : (Word.value i).run s = some (hints s i,s) := by simp [Word.value,hints,hi]
  refine ⟨ids,t,?_,len,?_,?_,?_⟩
  · unfold bits
    simp only [StateT.run_bind,val]
    change (do let (xs,u) ← (booleans bs).run s; let (v,r) ← (pack xs n).run u
               let (_,t) ← (v.assertEq (.ofWord i)).run r; pure (xs,t)) = _
    simp [bu,pr,he']
  · intro j hj
    exact Nat.lt_of_lt_of_le (bounds j hj) (Nat.le_trans ur.size assertion.checks.size)
  · intro w hw
    have aw := ur.agrees (assertion.checks.agrees hw)
    apply List.ext_getElem (by simp [bitValues])
    intro j hj hj'
    simp only [List.length_map] at hj
    have hbj : j < bs.length := by rw [binds.length_eq]; exact hj
    have eq := (binds.get hbj hj).2 w aw
    have wi := (chk.agrees aw) i hi
    simpa [bitValues,bitWord,bs,wi] using eq
  · have packed (w) (base : Base w) := (pack_reads w base _ n fits).read pr
    have write : Checks u r (fun _ => True) := ⟨hr,ur.size,ur.values,
      fun w base h => (packed w base h).1,ur.raw,fun w _ _ => by simpa only [and_true] using ur.copies w⟩
    apply (chk.comp write (R := fun w => ∀ j ∈ ids, IsBit ⟨w j⟩) (fun _ _ _ => by simp)).comp assertion.checks
    intro w base raw
    rw [(packed w base (assertion.raw_read w raw)).2]
    exact window_iff w base i n ids (by omega)

theorem bits_spec {s : Builder} (hs : Allocated s) (i : Word) (hi : i < s.values.size) (n : Nat) (hn : n ≤ 64) :
    ∃ ids t, (bits i n).run s = some (ids.map Val.ofWord,t) ∧ ids.length = 64-n ∧
      Checks s t (fun w => Window w i n ids) := by
  obtain ⟨ids,t,run,len,_,_,h⟩ := bits_replay hs i hi n hn
  exact ⟨ids,t,run,len,h⟩

theorem bits_start_le {s t : Builder} {i n : Nat} {xs : List Val}
    (run : (bits i n).run s = some (xs,t)) : n ≤ 64 := by
  by_contra! h
  have impossible {bs : List Val} {u : Builder} : (pack bs n).run u = none := by
    simp [pack,show ¬ n + bs.length ≤ 64 by omega]
  unfold bits at run
  simp only [StateT.run_bind] at run
  cases hv : (Word.value i).run s with
  | none => simp [hv] at run
  | some pair =>
    obtain ⟨v,u⟩ := pair
    simp only [hv] at run
    cases hb : (booleans ((List.range (64-n)).map fun j => v.toNat.testBit (n+j))).run u with
    | none => simp [hb] at run
    | some pair =>
      obtain ⟨bs,u'⟩ := pair
      simp [impossible] at run

end VerifierCircuit.Proof
