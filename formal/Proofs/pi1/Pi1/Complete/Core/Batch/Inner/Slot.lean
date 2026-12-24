-- New here: a `q_flock` slot term's weight against `C1` is the slot's multilinear extension at the term's point.
module

public import Pi1.Complete.Core.Batch.Inner.Compose

/-!
# A `q_flock` slot term's inner product

A slot term `c · q_flock_j(p)` is weighted on the batch's cube by the eq product of the cube point's bits
`slotBits …` with `p` (`rowFromProd`), the slot's bits `j` below them (`bitsV`) and `q_flock`'s selector
(`Pi1.Ids.contrib`). **`termReads_slot`**: summed against `C1`'s words, it is the slot's multilinear extension at `p`
(`Pi1.Complete.Core.slotAt`), for `q_flock` one aligned block of `C1`, the term read at its own point.
-/

@[expose] public section

namespace Pi1.Complete

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 UniSound UniStatement Finset Pi1.Sound.Code Pi1.Ids
open Pi1.Complete.Core

theorem foldl_zip_mul : ∀ (pt r : List E) (fr : ℕ) (c : E), fr + pt.length ≤ r.length →
    (pt.zip (r.drop fr)).foldl (fun acc (x : E × E) ↦ acc * (x.2 + x.1)) c =
      c * ∏ k ∈ range pt.length, (r.getD (fr + k) 0 + pt.getD k 0)
  | [], _, _, c, _ => by simp
  | p :: pt, r, fr, c, h => by
    have hfr : fr < r.length := by simp at h; omega
    rw [List.drop_eq_getElem_cons hfr, List.zip_cons_cons, List.foldl_cons,
      foldl_zip_mul pt r (fr + 1) _ (by simp at h; omega), List.length_cons, Finset.prod_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
    rw [List.getD_eq_getElem _ _ hfr]
    have e : ∀ k ∈ range pt.length, r.getD (fr + (k + 1)) 0 + pt.getD k 0 = r.getD (fr + 1 + k) 0 + pt.getD k 0 :=
      fun k _ ↦ by rw [show fr + (k + 1) = fr + 1 + k by omega]
    rw [Finset.prod_congr rfl e]
    ring

/-- **`rowFromProd` at a cube point** is `cubeEq` of the point's bits from `fr` on. -/
theorem rowFromProd_bits (x V fr : ℕ) (pt : List E) (h : fr + pt.length ≤ V) :
    rowFromProd (bitsE x V) pt fr = cubeEq pt pt.length (x / 2 ^ fr) := by
  unfold rowFromProd
  rw [foldl_zip_mul pt (opr (bitsE x V)) fr 1 (by simp [opr, bitsE]; omega), one_mul]
  unfold cubeEq
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hk' := Finset.mem_range.mp hk
  rw [List.getD_eq_getElem _ _ (by simp [opr, bitsE]; omega)]
  simp only [opr, bitsE, List.getElem_map, List.getElem_range, Nat.testBit_div_two_pow]
  rw [show k + fr = fr + k by omega]
  ring

/-- **`bitsV` at a cube point** keeps the points whose low bits are `j`'s. -/
theorem bitsV_bits (x V j sb : ℕ) (h : sb ≤ V) (hj : j < 2 ^ sb) :
    bitsV (bitsE x V) j sb = if x % 2 ^ sb = j then 1 else 0 := by
  unfold bitsV
  rw [foldl_mul_range]
  have hf : ∀ b ∈ range sb, (if j.testBit b then (bitsE x V)[b]! else (opr (bitsE x V))[b]!) =
      if x.testBit b = j.testBit b then 1 else 0 := by
    intro b hb
    have hb' : b < V := lt_of_lt_of_le (Finset.mem_range.mp hb) h
    rw [list_getElem!_eq_getD, list_getElem!_eq_getD, List.getD_eq_getElem _ _ (by simp [bitsE]; omega),
      List.getD_eq_getElem _ _ (by simp [opr, bitsE]; omega)]
    simp only [opr, bitsE, List.getElem_map, List.getElem_range]
    cases x.testBit b <;> cases j.testBit b <;> simp [CharTwo.add_self_eq_zero]
  rw [Finset.prod_congr rfl hf, Finset.prod_boole]
  have hiff : (∀ b ∈ range sb, x.testBit b = j.testBit b) ↔ x % 2 ^ sb = j := by
    constructor
    · intro hb
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_mod_two_pow]
      by_cases hi : i < sb
      · simp [hi, hb i (Finset.mem_range.mpr hi)]
      · simp only [hi, decide_false, Bool.false_and]
        exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hj (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm
    · intro he b hb
      rw [← he, Nat.testBit_mod_two_pow]
      simp [Finset.mem_range.mp hb]
  split_ifs with ha hb hb
  · rfl
  · exact absurd (hiff.mp ha) hb
  · exact absurd (hiff.mpr hb) ha
  · rfl

theorem shiftLeft_or_eq (i j sb : ℕ) (hj : j < 2 ^ sb) : (i <<< sb) ||| j = i * 2 ^ sb + j := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_or, Nat.shiftLeft_eq, mul_comm i, Nat.testBit_two_pow_mul_add i hj k, mul_comm (2 ^ sb) i]
  rw [show i * 2 ^ sb = 2 ^ sb * i + 0 by ring, Nat.testBit_two_pow_mul_add i (Nat.two_pow_pos sb) k]
  by_cases hk : k < sb
  · simp [hk]
  · simp only [hk, ↓reduceIte, Nat.testBit_lt_two_pow (lt_of_lt_of_le hj (Nat.pow_le_pow_right (by norm_num)
      (show sb ≤ k by omega))), Bool.or_false]

/-- **Reindexing by a slot**: the points of `2^(sb + m)` whose low `sb` bits are `j`. -/
theorem sum_slot (sb m j : ℕ) (hj : j < 2 ^ sb) (F : ℕ → E) :
    ∑ x ∈ range (2 ^ (sb + m)), (if x % 2 ^ sb = j then F x else 0) =
      ∑ i ∈ range (2 ^ m), F (i * 2 ^ sb + j) := by
  rw [← Finset.sum_filter]
  have hpos : 0 < 2 ^ sb := Nat.two_pow_pos sb
  have himg : (range (2 ^ (sb + m))).filter (fun x ↦ x % 2 ^ sb = j) =
      (range (2 ^ m)).image (fun i ↦ i * 2 ^ sb + j) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hx, hxj⟩
      refine ⟨x / 2 ^ sb, ?_, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul hpos, ← pow_add, add_comm]; exact hx
      · rw [← hxj]; exact Nat.div_add_mod' x (2 ^ sb)
    · rintro ⟨i, hi, rfl⟩
      refine ⟨?_, ?_⟩
      · calc i * 2 ^ sb + j < i * 2 ^ sb + 2 ^ sb := by omega
          _ = (i + 1) * 2 ^ sb := by ring
          _ ≤ 2 ^ m * 2 ^ sb := Nat.mul_le_mul_right _ hi
          _ = 2 ^ (sb + m) := by rw [← pow_add, add_comm]
      · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  rw [himg, Finset.sum_image]
  intro a _ b _ h
  have e : ∀ c, (c * 2 ^ sb + j) / 2 ^ sb = c := fun c ↦ by
    rw [add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hj, zero_add]
  have := congrArg (· / 2 ^ sb) h
  simp only [e] at this
  exact this

/-- **A slot term's inner product with `C1`** is the slot's multilinear extension at the term's point. -/
theorem termInner_slot (L : StackLayout) (rm : List E) (V : ℕ) (a : Array K) (j : ℕ) (p : List E) (tw : ℕ)
    (lq off : ℕ) (hqf : L.limbs .qflock = [(0, lq, off)]) (hal : off % 2 ^ lq = 0)
    (hin : off + 2 ^ lq ≤ 2 ^ L.vars) (hV : V ≤ 64) (hL : LimbsSmall L) (hLV : L.vars ≤ V)
    (hsize : a.size = 2 ^ L.vars) (hp : p.length ≤ lq) (hj : j < 2 ^ (lq - p.length)) :
    ∑ u ∈ range (2 ^ V), termW L rm V (.qflockSlot j) p tw u * stE (stkOf a) L.vars u = slotAt (L, a) j p := by
  set sb := lq - p.length
  have hlv : lv L .qflock = lq := by simp [lv, hqf]
  have hlqL : lq ≤ L.vars := by
    have := le_trans (Nat.le_add_left _ _) hin
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this
  have hW : ∀ u, termW L rm V (.qflockSlot j) p tw u =
      rowFromProd (bitsE u V) p sb * bitsV (bitsE u V) j sb * selT (bitsE u V) lq off 64 := by
    intro u
    unfold termW
    rw [weightAtE_eq _ L _ 0 rm (by simp [bitsE]; omega) hL]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.getD_cons_zero, contrib,
      slotG, partSum, hqf, hlv, one_mul]
    rw [limbVal_eq, hlv, limbBasis_zero, one_mul]
    ring
  simp_rw [hW]
  rw [block_sum V lq off (hlqL.trans hLV) (by omega)
    (fun u ↦ rowFromProd (bitsE u V) p sb * bitsV (bitsE u V) j sb) (stE (stkOf a) L.vars)]
  have hLpow : 2 ^ L.vars ≤ 2 ^ V := Nat.pow_le_pow_right (by norm_num) hLV
  have hoff : off % 2 ^ V / 2 ^ lq * 2 ^ lq = off := by
    rw [Nat.mod_eq_of_lt (by have := Nat.two_pow_pos lq; omega)]
    exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hal)
  rw [hoff]
  have hsb : sb + p.length = lq := by omega
  have hdvd : 2 ^ sb ∣ off := (Nat.pow_dvd_pow 2 (show sb ≤ lq by omega)).trans (Nat.dvd_of_mod_eq_zero hal)
  have hterm : ∀ x ∈ range (2 ^ lq), rowFromProd (bitsE (off + x) V) p sb * bitsV (bitsE (off + x) V) j sb *
      stE (stkOf a) L.vars (off + x) =
      if x % 2 ^ sb = j then cubeEq p p.length (x / 2 ^ sb) * ofK (a.getD (off + x) 0) else 0 := by
    intro x hx
    have hx' := Finset.mem_range.mp hx
    rw [rowFromProd_bits (off + x) V sb p (by omega), bitsV_bits (off + x) V j sb (by omega) hj,
      Nat.add_div_of_dvd_right hdvd, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, zero_add, Nat.mod_mod]
    have hoffp : (off / 2 ^ sb) % 2 ^ p.length = 0 := by
      obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hal
      rw [hc, ← hsb, pow_add, mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos sb), Nat.mul_mod_right]
    have hxs : x / 2 ^ sb < 2 ^ p.length := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos sb), ← pow_add, add_comm, hsb]
      exact hx'
    rw [cubeEq_off p p.length _ _ hoffp hxs]
    unfold stE stkOf
    have : off + x < 2 ^ L.vars := by omega
    split_ifs <;> simp_all
  rw [Finset.sum_congr rfl hterm, ← hsb, sum_slot sb p.length j hj]
  -- the slot's multilinear extension
  unfold slotAt
  have hstk : Spec.Pi1.Prover.stackK L a .qflock = a.extract off (off + 2 ^ lq) := by simp [Spec.Pi1.Prover.stackK, hqf]
  have hsz : (Spec.Pi1.Prover.stackK L a .qflock).size = 2 ^ lq := by
    rw [hstk]; exact size_extract_block a off lq (by rw [hsize]; exact hin)
  simp only [hsz, log2Ceil_pow]
  have hn : lq - (lq - p.length) = p.length := by omega
  rw [mleB_eq_sum _ p.length (by rw [Array.size_ofFn, hsz, log2Ceil_pow, hn]) p le_rfl]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  have hi2 : i < 2 ^ (Spec.Pi1.log2Ceil (Spec.Pi1.Prover.stackK L a .qflock).size -
      (Spec.Pi1.log2Ceil (Spec.Pi1.Prover.stackK L a .qflock).size - p.length)) := by
    rw [hsz, log2Ceil_pow, hn]; exact hi'
  rw [add_comm (i * 2 ^ sb), Nat.add_mul_div_right _ _ (Nat.two_pow_pos sb), Nat.div_eq_of_lt hj, zero_add,
    add_comm j]
  congr 2
  conv_rhs => rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp only [hi2, ↓reduceDIte, Option.getD_some]
  rw [shiftLeft_or_eq i j sb hj, hstk, extract_getD a off lq _ (by rw [hsize]; exact hin)
    (by calc i * 2 ^ sb + j < i * 2 ^ sb + 2 ^ sb := by omega
          _ = (i + 1) * 2 ^ sb := by ring
          _ ≤ 2 ^ p.length * 2 ^ sb := Nat.mul_le_mul_right _ hi'
          _ = 2 ^ lq := by rw [← pow_add, add_comm, hsb])]

/-- **A slot term reads its value**, on `C1`'s stack, read at its own point. -/
theorem termReads_slot (st : Stacks) (L : StackLayout) (rm : List E) (V : ℕ) (a : Array K) (tm : Term E)
    (mp : List E → List E) (j : ℕ) (hcol : tm.column = .qflockSlot j) (hmp : mp tm.point = tm.point)
    (lq off : ℕ) (hqf : L.limbs .qflock = [(0, lq, off)]) (hal : off % 2 ^ lq = 0)
    (hin : off + 2 ^ lq ≤ 2 ^ L.vars) (hV : V ≤ 64) (hL : LimbsSmall L) (hLV : L.vars ≤ V)
    (hsize : a.size = 2 ^ L.vars) (hp : tm.point.length ≤ lq) (hj : j < 2 ^ (lq - tm.point.length))
    (hst : st .c1 = (L, a)) : TermReads st L rm V a mp tm := by
  unfold TermReads termValue
  rw [hcol, hmp, termInner_slot L rm V a j tm.point tm.twist lq off hqf hal hin hV hL hLV hsize hp hj, hst]

end Pi1.Complete

end

/-- info: 'Pi1.Complete.termReads_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.termReads_slot
