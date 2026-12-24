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

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Finset Pi1.Ids UniSound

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

theorem limbSc_eq (x : ℕ × ℕ × ℕ) : limbSc x = limbBasisE.getD x.1 0 := by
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
      if x.2.2 ≤ u ∧ u < x.2.2 + 2 ^ lv L tm.1 then limbBasisE.getD x.1 0 else 0).sum := by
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
        if x.2.2 ≤ u ∧ u < x.2.2 + 2 ^ lv L tm.1 then limbBasisE.getD x.1 0 else 0).sum = 0 := by
      refine List.sum_eq_zero fun y hy ↦ ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      obtain ⟨h1, -, h3⟩ := hL tm.1 x hx
      rw [h1] at h3
      rw [ite_eq_right (by omega)]
    rw [hz, mul_zero, mul_zero]

end Pi1.Complete.Weights

end
