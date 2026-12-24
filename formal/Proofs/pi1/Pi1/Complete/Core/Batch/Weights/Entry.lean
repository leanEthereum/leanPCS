-- New here: a term's entry in the prover's weight table is its contribution to `weightAtE` at the cube's points.
module

public import Pi1.Complete.Core.Batch.Weights.Table

/-!
# A term's entry on the cube

On a layout whose blocks are aligned and inside the stack, each limb of a column of the column's variables
(`LayoutGood`), at a point `u` of the batch's cube (`bitsE u V`, `V ≤ 64` at least the stack's variables), a term's
entry in the weight table (`termEntry`, zero past the stack) is its contribution to the verifier's weight
(`Pi1.Ids.contrib`): **`termEntry_eq_contrib`**. A row term's eq table is the eq product of its point's bits (twisted:
the coordinates' powers; the ring switch's: `Φ` of it, `Weights.Ring`); a selector is its block's indicator; a
`q_flock` slot reads its row's bits above the slot's and the slot's below (`TermGood`: a ring term's point has at
least its column's variables, a slot's point at most `q_flock`'s, and the slot fits below it).
-/

@[expose] public section

namespace Pi1.Complete.Weights

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Finset Pi1.Ids UniSound Pi1.Sound.Code

/-- **A layout's blocks** are aligned to their column's variables and inside the stack. -/
def LayoutGood (L : StackLayout) : Prop :=
  ∀ col, ∀ x ∈ L.limbs col, x.2.1 = lv L col ∧ 2 ^ x.2.1 ∣ x.2.2 ∧ x.2.2 + 2 ^ x.2.1 ≤ 2 ^ L.vars

/-- **A term the cube reads as the prover writes it**: a row term of the ring switch on a point of at least its
column's variables; a `q_flock` slot on `q_flock`'s one limb, at a point of at most its variables, the slot below the
point's bits. -/
structure TermGood (claim : Combined E) (L : StackLayout) (tm : Column × ℕ × ℕ × E) : Prop where
  ring : (∀ j, tm.1 ≠ .qflockSlot j) → tm.2.2.1 = ringTwist → lv L tm.1 ≤ (claim.points.getD tm.2.1 []).length
  slot : ∀ j, tm.1 = .qflockSlot j → ∃ off, L.limbs .qflock = [(0, lv L .qflock, off)] ∧
    (claim.points.getD tm.2.1 []).length ≤ lv L .qflock ∧
    j < 2 ^ (lv L .qflock - (claim.points.getD tm.2.1 []).length)

/-! ## Bits -/

theorem testBit_aligned (q w n k : ℕ) (hw : w < 2 ^ n) (hk : k < n) : (2 ^ n * q + w).testBit k = w.testBit k := by
  rw [Nat.testBit_two_pow_mul_add q hw k]
  simp [hk]

theorem div_eq_iff_block (u q P : ℕ) (hP : 0 < P) : u / P = q ↔ q * P ≤ u ∧ u < q * P + P := by
  constructor
  · rintro rfl
    exact ⟨Nat.div_mul_le_self u P, by
      have := Nat.lt_div_mul_add (a := u) hP
      linarith⟩
  · rintro ⟨h1, h2⟩
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hP).mpr (by linarith))
    · exact (Nat.le_div_iff_mul_le hP).mpr h1

/-- **A selector at a cube point** of an aligned block inside the cube: the block's indicator. -/
theorem selT_block (u V v off : ℕ) (hu : u < 2 ^ V) (hV : V ≤ v + 64) (hal : 2 ^ v ∣ off)
    (hin : off + 2 ^ v ≤ 2 ^ V) :
    selT (bitsE u V) v off 64 = if off ≤ u ∧ u < off + 2 ^ v then 1 else 0 := by
  rw [selT_bits u V v off hu hV]
  have hoff : off % 2 ^ V = off := Nat.mod_eq_of_lt (by have := Nat.one_le_two_pow (n := v); omega)
  rw [hoff]
  obtain ⟨q, rfl⟩ := hal
  have hP : 0 < 2 ^ v := by positivity
  rw [Nat.mul_div_cancel_left q hP]
  have hiff := div_eq_iff_block u q _ hP
  by_cases h : u / 2 ^ v = q
  · have h2 := hiff.mp h
    rw [ite_eq_left h, ite_eq_left ⟨by linarith [h2.1], by linarith [h2.2]⟩]
  · rw [ite_eq_right h, ite_eq_right (fun h2 ↦ h (hiff.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩))]

theorem bitN_eq (u k : ℕ) : bitN u k = if u.testBit k then 1 else 0 := rfl

/-- `1 + b + q` at a bit `b`: `q` on a set bit, `1 + q` else. -/
theorem one_add_bit (b : Bool) (q : E) :
    1 + (if b then (1 : E) else 0) + q = if b then q else 1 + q := by
  cases b
  · simp
  · simp only [↓reduceIte]
    rw [CharTwo.add_self_eq_zero, zero_add]

theorem getElem?_sqIter : ∀ (tw : ℕ) (pt : List E) (k : ℕ), (sqIter tw pt)[k]? = pt[k]?.map (· ^ 2 ^ tw)
  | 0, pt, k => by simp [sqIter]
  | tw + 1, pt, k => by
    rw [sqIter, List.getElem?_map, getElem?_sqIter tw pt k, Option.map_map]
    congr 1
    funext x
    simp only [Function.comp, ← sq, ← pow_mul, ← pow_succ]

theorem sqIter_bang (tw : ℕ) (pt : List E) (k : ℕ) : (sqIter tw pt)[k]! = (pt.getD k 0) ^ 2 ^ tw := by
  rw [getElem!_def, getElem?_sqIter, List.getD_eq_getElem?_getD]
  cases pt[k]? with
  | none => simp only [Option.map_none, Option.getD_none]; rw [zero_pow (by positivity)]; rfl
  | some v => rfl

theorem frob_eq_pow (x : E) (k : ℕ) : Tower.frob x k = x ^ 2 ^ k := by
  rw [Pi1.Ids.TowerNet.frob_eq_sqn, FlockSound.Uni.sqn_eq]

theorem limbSc_eq (x : ℕ × ℕ × ℕ) : limbSc x = Spec.Pi1.Prover.limbBasisE.getD x.1 0 := by
  unfold limbSc
  rcases x with ⟨_ | _ | _ | l, v, o⟩ <;> rfl

theorem getD_take' (l : List E) (n m : ℕ) (h : m < n) : (l.take n).getD m 0 = l.getD m 0 := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getD_map0 (a : Array E) (f : E → E) (i : ℕ) (hi : i < a.size) : (a.map f).getD i 0 = f (a.getD i 0) := by
  simp [Array.getD_eq_getD_getElem?, hi]

/-! ## The row terms -/

/-- The coordinates the prover reads of a point. -/
def coordsOf (pt : List E) (len : ℕ) : List E := (List.range len).map fun k ↦ pt.getD k 0

theorem length_coordsOf (pt : List E) (len : ℕ) : (coordsOf pt len).length = len := by simp [coordsOf]

theorem getD_coordsOf (pt : List E) (len k : ℕ) (hk : k < len) : (coordsOf pt len).getD k 0 = pt.getD k 0 := by
  simp [coordsOf, List.getD_eq_getElem?_getD, hk]

theorem size_rowTab (claim : Combined E) (images : Array E) (p len tw : ℕ) :
    (rowTab claim images p len tw).size = 2 ^ len := by
  unfold rowTab
  split_ifs <;> simp [size_eqTable]

/-- **A row's eq table at the block's word `i`** is the row's value at the cube point `u` whose low bits are
`i`'s. -/
theorem rowTab_eq_rowVal (claim : Combined E) (rm : List E) (p len tw V u i : ℕ) (hlen : len ≤ V)
    (hu : u < 2 ^ V) (hi : i < 2 ^ len) (hbits : ∀ k < len, i.testBit k = u.testBit k)
    (hring : tw = ringTwist → len ≤ (claim.points.getD p []).length) :
    (rowTab claim (linearImages (ringCoefficients rm)) p len tw).getD i 0 =
      rowVal (bitsE u V) rm (claim.points.getD p []) len tw := by
  set pt := claim.points.getD p [] with hpt
  have hr : (bitsE u V).length = V := bitsE_length' u V
  unfold rowTab rowVal
  by_cases htw : tw = ringTwist
  · simp only [htw, ↓reduceIte]
    rw [getD_map0 _ _ _ (by rw [size_eqTable]; simpa using hi), applyLinear_linearImages,
      show (List.range len).map (fun k ↦ pt.getD k 0) = coordsOf pt len from rfl, eqTable_getD _ _ (by
        rw [length_coordsOf]; exact hi), phi_eqProd]
    have hlp := hring htw
    have hopr : (opr (bitsE u V)).take len = ((bitsE u V).take len).map (1 + ·) := by
      simp only [opr, ← List.map_take]
    rw [hopr, Pi1.Ids.TowerNet.ringWeightE_eq (pt.take len) ((bitsE u V).take len) rm
      (by simp; omega)]
    have hl1 : (pt.take len).length = len := by simp; omega
    rw [length_coordsOf, hl1]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg _ (Finset.prod_congr rfl fun m hm ↦ ?_)
    have hm' := Finset.mem_range.mp hm
    rw [getD_coordsOf _ _ _ hm', getD_take' _ _ _ hm', getD_take' _ _ _ hm',
      bitsE_getD_lt u V m hu, bitN_eq, hbits m hm', one_add_bit]
  · simp only [htw, ↓reduceIte]
    rw [eqTable_getD _ _ (by simpa [length_coordsOf] using hi), rowProd_eq hr, eqProd]
    simp only [List.length_map, List.length_range]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    have hcoord : (List.map (fun x ↦ Tower.frob x tw)
        (List.map (fun k ↦ (claim.points.getD p []).getD k 0) (List.range len))).getD k 0 =
        ((claim.points.getD p []).getD k 0) ^ 2 ^ tw := by
      simp [List.getD_eq_getElem?_getD, hk', frob_eq_pow]
    rw [hcoord, sqIter_bang, oprF, ite_eq_left (show k < V by omega), bitsE_getD_lt u V k hu, bitN_eq, hbits k hk',
      one_add_bit]

/-- **A row term's entry is its contribution**, at a cube point inside the stack. -/
theorem termEntry_row_eq (claim : Combined E) (L : StackLayout) (rm : List E) (V : ℕ) (hV : V ≤ 64)
    (hLV : L.vars ≤ V) (hL : LayoutGood L) (tm : Column × ℕ × ℕ × E) (hcol : ∀ j, tm.1 ≠ .qflockSlot j)
    (hT : TermGood claim L tm) (u : ℕ) (hu : u < 2 ^ V) :
    (if u < 2 ^ L.vars then termEntry claim L (linearImages (ringCoefficients rm)) tm u else 0) =
      contrib (bitsE u V) rm L tm.1 (claim.points.getD tm.2.1 []) tm.2.2.1 tm.2.2.2 := by
  rw [contrib_row _ _ _ _ _ _ _ hcol]
  have hpow : 2 ^ L.vars ≤ 2 ^ V := Nat.pow_le_pow_right (by norm_num) hLV
  -- every limb's selector is its block's indicator
  have hsel : ∀ x ∈ L.limbs tm.1, selT (bitsE u V) (lv L tm.1) x.2.2 64 =
      if x.2.2 ≤ u ∧ u < x.2.2 + 2 ^ lv L tm.1 then 1 else 0 := fun x hx ↦ by
    obtain ⟨h1, h2, h3⟩ := hL tm.1 x hx
    rw [h1] at h2 h3
    exact selT_block u V (lv L tm.1) x.2.2 hu (by omega) h2 (by omega)
  have hpart : partSum (bitsE u V) L tm.1 = ((L.limbs tm.1).map fun x ↦
      if x.2.2 ≤ u ∧ u < x.2.2 + 2 ^ lv L tm.1 then Spec.Pi1.Prover.limbBasisE.getD x.1 0 else 0).sum := by
    unfold partSum
    congr 1
    refine List.map_congr_left fun x hx ↦ ?_
    rw [limbVal_eq, hsel x hx, limbSc_eq]
    split_ifs <;> ring
  rw [hpart, termEntry_row _ _ _ _ _ hcol, size_rowTab]
  split_ifs with hin
  · rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun x hx ↦ ?_
    obtain ⟨h1, h2, h3⟩ := hL tm.1 x hx
    rw [h1] at h2 h3
    split_ifs with hb
    · obtain ⟨q, hq⟩ := h2
      have hw : u - x.2.2 < 2 ^ lv L tm.1 := by omega
      have hlvL : lv L tm.1 ≤ L.vars := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (by omega)
      have hrow := rowTab_eq_rowVal claim rm tm.2.1 (lv L tm.1) tm.2.2.1 V u (u - x.2.2) (by omega) hu hw
        (fun k hk ↦ by
          have e : u = 2 ^ lv L tm.1 * q + (u - x.2.2) := by omega
          conv_rhs => rw [e]
          rw [testBit_aligned q _ _ k hw hk])
        (hT.ring hcol)
      rw [hrow]
      ring
    · ring
  · -- past the stack, every selector is zero
    symm
    have hz : ((L.limbs tm.1).map fun x ↦
        if x.2.2 ≤ u ∧ u < x.2.2 + 2 ^ lv L tm.1 then Spec.Pi1.Prover.limbBasisE.getD x.1 0 else 0).sum = 0 := by
      refine List.sum_eq_zero fun y hy ↦ ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      obtain ⟨h1, -, h3⟩ := hL tm.1 x hx
      rw [h1] at h3
      rw [ite_eq_right (by omega)]
    rw [hz, mul_zero, mul_zero]

/-! ## The `q_flock` slots -/

theorem qfOf_eq (L : StackLayout) (off : ℕ) (h : L.limbs .qflock = [(0, lv L .qflock, off)]) :
    qfOf L = (lv L .qflock, off) := by
  unfold qfOf
  rw [h]
  rfl

theorem bit_factor (a b : Bool) :
    (if a then (if b then (1 : E) else 0) else 1 + (if b then (1 : E) else 0)) = if b = a then 1 else 0 := by
  cases a <;> cases b <;> simp [CharTwo.add_self_eq_zero]

/-- **A word of a slot's row**: `off + j + 2^sb · m`, in an aligned block of `2^n = 2^(sb + l)` words, with `j < 2^sb`
and `m < 2^l`, lies in the block and has `j`'s low `sb` bits. -/
theorem slot_word_hit {off j m u sb l n : ℕ} (hal : 2 ^ n ∣ off) (hn : sb + l = n) (hj : j < 2 ^ sb)
    (hm : m < 2 ^ l) (he : off + j + 2 ^ sb * m = u) :
    (off ≤ u ∧ u < off + 2 ^ n) ∧ ∀ k ∈ range sb, u.testBit k = j.testBit k := by
  have h2n : 2 ^ sb * 2 ^ l = 2 ^ n := by rw [← pow_add, hn]
  have hb : 2 ^ sb * m + j < 2 ^ n := by
    rw [← h2n]
    have : 2 ^ sb * m + 2 ^ sb ≤ 2 ^ sb * 2 ^ l := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hm
    omega
  refine ⟨⟨by omega, by omega⟩, fun k hk ↦ ?_⟩
  have hk' := Finset.mem_range.mp hk
  obtain ⟨q, hq⟩ := hal
  have e : u = 2 ^ n * q + (2 ^ sb * m + j) := by omega
  rw [e, testBit_aligned q _ n k hb (by omega), testBit_aligned m j sb k hj hk']

/-- **The slot's word at `u`**: a word `u` of an aligned block of `2^n = 2^(sb + l)` words, with the low `sb` bits of
`j < 2^sb`, is `off + j + 2^sb · m` for an `m < 2^l` whose bits are `u`'s above `sb`. -/
theorem slot_word_of {off j u sb l n : ℕ} (hal : 2 ^ n ∣ off) (hn : sb + l = n) (hj : j < 2 ^ sb) (h1 : off ≤ u)
    (h2 : u < off + 2 ^ n) (hlow : ∀ k ∈ range sb, u.testBit k = j.testBit k) :
    ∃ m < 2 ^ l, off + j + 2 ^ sb * m = u ∧ ∀ i < l, m.testBit i = u.testBit (sb + i) := by
  have h2n : 2 ^ sb * 2 ^ l = 2 ^ n := by rw [← pow_add, hn]
  set w := u - off with hw
  have hwn : w < 2 ^ n := by omega
  obtain ⟨q, hq⟩ := hal
  have hu' : u = 2 ^ n * q + w := by omega
  have hwbits : ∀ k < n, w.testBit k = u.testBit k := fun k hk ↦ by rw [hu', testBit_aligned q w n k hwn hk]
  have hmod : w % 2 ^ sb = j := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_mod_two_pow]
    by_cases hk : k < sb
    · simp only [hk, decide_true, Bool.true_and]
      rw [hwbits k (by omega), hlow k (Finset.mem_range.mpr hk)]
    · simp only [hk, decide_false, Bool.false_and]
      exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hj (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm
  have hdm := Nat.div_add_mod w (2 ^ sb)
  rw [hmod] at hdm
  obtain ⟨m0, hm0⟩ : ∃ m0, w / 2 ^ sb = m0 := ⟨_, rfl⟩
  rw [hm0] at hdm
  refine ⟨m0, ?_, by omega, fun i hi ↦ ?_⟩
  · rw [← hm0, Nat.div_lt_iff_lt_mul (by positivity), mul_comm, h2n]; exact hwn
  · rw [← hm0, Nat.testBit_div_two_pow, hwbits _ (by omega), Nat.add_comm i sb]

/-- **A slot term's entry is its contribution**, at a cube point. -/
theorem termEntry_slot_eq (claim : Combined E) (L : StackLayout) (rm : List E) (V : ℕ) (hV : V ≤ 64)
    (hLV : L.vars ≤ V) (hL : LayoutGood L) (j p tw : ℕ) (c : E) (hT : TermGood claim L (.qflockSlot j, p, tw, c))
    (u : ℕ) (hu : u < 2 ^ V) :
    (if u < 2 ^ L.vars then termEntry claim L (linearImages (ringCoefficients rm)) (.qflockSlot j, p, tw, c) u
      else 0) = contrib (bitsE u V) rm L (.qflockSlot j) (claim.points.getD p []) tw c := by
  obtain ⟨off, hlimbs, hP, hj⟩ := hT.slot j rfl
  set P := claim.points.getD p [] with hPdef
  set n := lv L .qflock with hn
  set sb := n - P.length with hsb
  have hr : (bitsE u V).length = V := bitsE_length' u V
  obtain ⟨-, hal, hin⟩ := hL .qflock (0, n, off) (by rw [hlimbs]; exact List.mem_singleton_self _)
  dsimp only at hal hin
  have hnL : n ≤ L.vars := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (by omega)
  have hpow : 2 ^ L.vars ≤ 2 ^ V := Nat.pow_le_pow_right (by norm_num) hLV
  have hsbP : sb + P.length = n := by omega
  -- the model's side
  have hpart : partSum (bitsE u V) L .qflock = if off ≤ u ∧ u < off + 2 ^ n then 1 else 0 := by
    unfold partSum
    rw [hlimbs]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, limbVal, ↓reduceIte]
    exact selT_block u V n off hu (by omega) hal (by omega)
  have hbits : bitsV (bitsE u V) j sb = if ∀ k ∈ range sb, u.testBit k = j.testBit k then 1 else 0 := by
    rw [bitsV_eq hr, ← Finset.prod_boole]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    rw [bangF, oprF, ite_eq_left (show k < V by omega), ite_eq_left (show k < V by omega),
      bitsE_getD_lt u V k hu, bitN_eq, bit_factor]
  have hrow : rowFromProd (bitsE u V) P (n - P.length) =
      ∏ i ∈ range P.length, (if u.testBit (sb + i) then P.getD i 0 else 1 + P.getD i 0) := by
    rw [rowFromProd_eq hr, show min P.length (V - (n - P.length)) = P.length by omega]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [bitsE_getD_lt u V _ hu, bitN_eq, one_add_bit]
  have hcon : contrib (bitsE u V) rm L (.qflockSlot j) P tw c =
      (if off ≤ u ∧ u < off + 2 ^ n then 1 else 0) *
        (if ∀ k ∈ range sb, u.testBit k = j.testBit k then 1 else 0) *
        (c * ∏ i ∈ range P.length, (if u.testBit (sb + i) then P.getD i 0 else 1 + P.getD i 0)) := by
    show slotG (bitsE u V) L P * (c * bitsV (bitsE u V) j (n - P.length)) = _
    unfold slotG
    rw [hrow, hpart, hbits]
    ring
  rw [hcon]
  -- the prover's side
  have hentry : termEntry claim L (linearImages (ringCoefficients rm)) (.qflockSlot j, p, tw, c) u =
      ∑ m ∈ range (2 ^ P.length), (if off + j + 2 ^ sb * m = u then c * eqProd P m else 0) := by
    unfold termEntry
    rw [qfOf_eq L off hlimbs]
  rw [hentry]
  by_cases hH : (off ≤ u ∧ u < off + 2 ^ n) ∧ ∀ k ∈ range sb, u.testBit k = j.testBit k
  · obtain ⟨⟨h1, h2⟩, hlow⟩ := hH
    rw [ite_eq_left (show u < 2 ^ L.vars by omega), ite_eq_left (show off ≤ u ∧ u < off + 2 ^ n from ⟨h1, h2⟩),
      ite_eq_left hlow, one_mul, one_mul]
    obtain ⟨m0, hm0lt, he, hmbits⟩ := slot_word_of hal hsbP hj h1 h2 hlow
    rw [Finset.sum_eq_single m0 (fun m hm hne ↦ ?_) (fun h ↦ absurd (Finset.mem_range.mpr hm0lt) h),
      ite_eq_left he, eqProd]
    · exact congrArg _ (Finset.prod_congr rfl fun i hi ↦ by rw [hmbits i (Finset.mem_range.mp hi)])
    · refine ite_eq_right fun he' ↦ hne ?_
      have : 2 ^ sb * m = 2 ^ sb * m0 := by omega
      exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  · rw [show ((if off ≤ u ∧ u < off + 2 ^ n then (1 : E) else 0) *
        (if ∀ k ∈ range sb, u.testBit k = j.testBit k then 1 else 0)) = 0 by
      by_cases ha : off ≤ u ∧ u < off + 2 ^ n
      · rw [ite_eq_left ha, ite_eq_right (fun hb ↦ hH ⟨ha, hb⟩), mul_zero]
      · rw [ite_eq_right ha, zero_mul], zero_mul]
    split_ifs
    · exact Finset.sum_eq_zero fun m hm ↦ ite_eq_right fun he ↦
        hH (slot_word_hit hal hsbP hj (Finset.mem_range.mp hm) he)
    · rfl

/-! ## The whole table -/

/-- **A term's entry is its contribution**, at a cube point. -/
theorem termEntry_eq (claim : Combined E) (L : StackLayout) (rm : List E) (V : ℕ) (hV : V ≤ 64)
    (hLV : L.vars ≤ V) (hL : LayoutGood L) (tm : Column × ℕ × ℕ × E) (hT : TermGood claim L tm) (u : ℕ)
    (hu : u < 2 ^ V) :
    (if u < 2 ^ L.vars then termEntry claim L (linearImages (ringCoefficients rm)) tm u else 0) =
      contrib (bitsE u V) rm L tm.1 (claim.points.getD tm.2.1 []) tm.2.2.1 tm.2.2.2 := by
  obtain ⟨column, p, tw, c⟩ := tm
  by_cases hs : ∃ j, column = .qflockSlot j
  · obtain ⟨j, rfl⟩ := hs
    exact termEntry_slot_eq claim L rm V hV hLV hL j p tw c hT u hu
  · exact termEntry_row_eq claim L rm V hV hLV hL _ (fun j hj ↦ hs ⟨j, hj⟩) hT u hu

/-- **A weight table on the cube**: zero-extended to the batch's `2^V` words, its word `u` is the claim's weight at
the cube point `u` (`weightAtE`), on a layout whose blocks are aligned and inside the stack, every term read as
written (`TermGood`), `L.vars ≤ V ≤ 64`. -/
theorem weightTable_cube (claim : Combined E) (L : StackLayout) (rm : List E) (V : ℕ) (hV : V ≤ 64)
    (hLV : L.vars ≤ V) (hL : LayoutGood L) (hT : ∀ tm ∈ claim.terms, TermGood claim L tm) (u : ℕ)
    (hu : u < 2 ^ V) :
    (extendTo V (weightTable claim L rm)).getD u 0 = weightAtE claim L (bitsE u V) 0 rm := by
  have hsmall : LimbsSmall L := fun col x hx ↦ by
    obtain ⟨-, -, h3⟩ := hL col x hx
    have h1 : 2 ^ x.2.1 ≤ 2 ^ L.vars := by omega
    have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h1
    calc x.2.1 ≤ 64 := by omega
      _ < 2 ^ 62 := by norm_num
  rw [weightAtE_eq claim L (bitsE u V) 0 rm (by rw [bitsE_length']; exact hV) hsmall]
  have hext : (extendTo V (weightTable claim L rm)).getD u 0 =
      if u < 2 ^ L.vars then (weightTable claim L rm).getD u 0 else 0 := by
    unfold extendTo
    rw [Array.getD_eq_getD_getElem?, size_weightTable]
    by_cases h : u < 2 ^ L.vars
    · rw [Array.getElem?_append_left (by rw [size_weightTable]; exact h), ite_eq_left h,
        Array.getD_eq_getD_getElem?]
    · rw [Array.getElem?_append_right (by rw [size_weightTable]; omega), ite_eq_right h, Array.getElem?_replicate]
      split_ifs <;> rfl
  rw [hext]
  have : (if u < 2 ^ L.vars then (weightTable claim L rm).getD u 0 else 0) =
      (claim.terms.map fun tm ↦ if u < 2 ^ L.vars then
        termEntry claim L (linearImages (ringCoefficients rm)) tm u else 0).sum := by
    by_cases h : u < 2 ^ L.vars
    · simp only [h, ↓reduceIte]
      exact weightTable_getD claim L rm u h
    · simp [h]
  rw [this]
  congr 1
  exact List.map_congr_left fun tm htm ↦ termEntry_eq claim L rm V hV hLV hL tm (hT tm htm) u hu

end Pi1.Complete.Weights

end

/-- info: 'Pi1.Complete.Weights.weightTable_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Weights.weightTable_cube
