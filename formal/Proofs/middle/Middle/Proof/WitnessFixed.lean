module

public import Middle.Proof.WitnessChain
public import Middle.Proof.TagBasis
public import Middle.Stack.Basis
public import Middle.Proof.PagesLayout

/-!
# The words of `F`

A column of `K` words is in `K` at a point of `K` (`polyAt_ofK`), and a column of basis-`B` coefficients reads back
its values at the tags (`columnK_tag`). The setup writes each column of `F` once and the columns are apart
(`fPlaced_spec`), so `F` holds the coefficients of each column's values (`ColumnHolds`).
-/

open LeanPCS

@[expose] public section

namespace Middle.Proof

open Spec.Field Spec.Middle Middle.Statement Finset LeanPcs.Field
open LeanPCS.Spec.Pi1 (bCoefficients)
open LeanPCS.Spec.VerifierCircuit (Circuit)

/-! ## Columns at the tags -/

/-- `ω_i` is the point of index `i` of the additive transform's basis. -/
theorem tag_eq_point (i : ℕ) : tag i = Spec.Membership.point i := by
  unfold tag Spec.Membership.point Spec.Membership.betaAt
  rw [tagBasis_eq]
  rfl

theorem foldl_mul_range_one (f : ℕ → E) : ∀ n, (List.range n).foldl (fun acc k ↦ acc * f k) 1 = ∏ k ∈ range n, f k
  | 0 => rfl
  | n + 1 => by rw [List.range_succ, List.foldl_append, foldl_mul_range_one f n, prod_range_succ]; rfl

theorem digitAt_ofK (t : K) : ∀ j, digitAt (ofK t) j = ofK (Spec.Membership.sMap^[j] t)
  | 0 => rfl
  | j + 1 => by
    rw [digitAt, digitAt_ofK t j, Function.iterate_succ_apply', Spec.Membership.sMap, ofK_add, ofK_mul, pow_two]

/-- The value in `K` of a column of `K` words at `t`. -/
def columnK (W : ℕ → ℕ → K) (column : Column) (t : K) : K :=
  Pi1.Stack.gv column.vars (fun l b ↦ if b then Spec.Membership.sMap^[l] t else 1 + Spec.Membership.sMap^[l] t)
    (fun k ↦ W column.stack (column.offset + k))

/-- **A column of `K` words is in `K` at a point of `K`.** -/
theorem polyAt_ofK (W : ℕ → ℕ → K) (column : Column) (t : K) :
    polyAt (fun g x ↦ ofK (W g x)) column (ofK t) = ofK (columnK W column t) := by
  unfold polyAt columnAt rowValue columnK Pi1.Stack.gv
  rw [ofK_sum, List.length_map, List.length_range]
  refine sum_congr rfl fun k _ ↦ ?_
  dsimp only
  rw [Keccak.eqAt, List.length_map, List.length_range, foldl_mul_range_one, ofK_mul, ofK_prod, mul_comm]
  congr 1
  refine prod_congr rfl fun l hl ↦ ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (mem_range.mp hl), Option.map_some,
    Option.getD_some, digitAt_ofK]
  split <;> simp [ofK_add]

/-- The basis-`B` coefficients interpolate their values at `r ≤ 36`, as `Pi1.Stack.basisValue_bCoefficients` at
`r ≤ 31`. -/
theorem gv_bCoefficients {r : ℕ} (hr : r ≤ 36) (v : Array K) (hv : v.size = 2 ^ r) {x : ℕ} (hx : x < 2 ^ r) :
    Pi1.Stack.gv r (fun l b ↦ if b then Spec.Membership.sMap^[l] (Spec.Membership.point x)
      else 1 + Spec.Membership.sMap^[l] (Spec.Membership.point x)) (fun k ↦ (bCoefficients r v).getD k 0) =
      v.getD x 0 := by
  have hr36 : r ≤ Spec.Membership.basisSize := hr
  have hB : Base.Ntt.CantorUpTo r := Base.Ntt.cantorUpTo hr36
  set d := Spec.Membership.coefficients r 0 v with hd_def
  have hd : d.size = 2 ^ r := by rw [hd_def, Base.Ntt.coefficients_size, hv]
  set y : ℕ → K := fun l ↦ Spec.Membership.sMap^[l] (Spec.Membership.point x) with hy
  have hbc : bCoefficients r v = (List.range r).foldl Pi1.Stack.ssStage d := rfl
  rw [hbc, Pi1.Stack.stages_gv r d hd r le_rfl, Pi1.Stack.gv]
  have h2 : ∀ k ∈ range (2 ^ r), d.getD k 0 * ∏ l ∈ range r,
      Pi1.Stack.conv r (fun l b ↦ if b then y l else 1 + y l) l (k.testBit l) =
        Base.Ntt.X r k (0 + Spec.Membership.point x) * d.getD k 0 := fun k _ ↦ by
    rw [mul_comm, zero_add, Base.Ntt.X]
    congr 1
    refine prod_congr rfl fun l hl ↦ ?_
    have hl' : l < r := mem_range.mp hl
    cases k.testBit l
    · simp only [Pi1.Stack.conv, hl', ↓reduceIte, Bool.false_eq_true]
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · simp only [Pi1.Stack.conv, hl', ↓reduceIte, hy]
  rw [sum_congr rfl h2, ← Base.Ntt.values_getD_K hB hr36 0 d hd hx, hd_def, Base.Ntt.values_coefficients_K r 0 v hv]

/-- **A column of basis-`B` coefficients reads back its values** at the tags. -/
theorem columnK_tag {W : ℕ → ℕ → K} {column : Column} (hr : column.vars ≤ 36) (v : Array K)
    (hv : v.size = 2 ^ column.vars)
    (hW : ∀ k < 2 ^ column.vars, W column.stack (column.offset + k) = (bCoefficients column.vars v).getD k 0) {x : ℕ}
    (hx : x < 2 ^ column.vars) : columnK W column (tag x) = v.getD x 0 := by
  rw [← gv_bCoefficients hr v hv hx, columnK, tag_eq_point, Pi1.Stack.gv, Pi1.Stack.gv]
  exact sum_congr rfl fun k hk ↦ by rw [hW k (mem_range.mp hk)]

/-! ## Written columns -/

/-- The words of a column are the basis-`B` coefficients of `values`. -/
def ColumnHolds (words : Array K) (column : Column) (values : List K) : Prop :=
  ∀ k < 2 ^ column.vars, words[column.offset + k]! = (bCoefficients column.vars values.toArray)[k]!

theorem size_foldl_set (o : ℕ) : ∀ (L : List (K × ℕ)) (words : Array K),
    (L.foldl (fun words (w, i) ↦ words.set! (o + i) w) words).size = words.size
  | [], _ => rfl
  | _ :: L, words => by rw [List.foldl_cons, size_foldl_set o L]; simp

theorem foldl_set_getElem! (o : ℕ) : ∀ (L : List K) (s : ℕ) (words : Array K) (q : ℕ),
    ((L.zipIdx s).foldl (fun words (w, i) ↦ words.set! (o + i) w) words)[q]! =
      if o + s ≤ q ∧ q < o + s + L.length ∧ q < words.size then L[q - o - s]! else words[q]!
  | [], s, words, q => by simp; omega
  | x :: L, s, words, q => by
    rw [List.zipIdx_cons, List.foldl_cons, foldl_set_getElem! o L (s + 1), getElem!_set!]
    simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, List.length_cons]
    by_cases hq : q = o + s
    · subst hq
      by_cases hs : o + s < words.size <;> simp [hs]
    · by_cases hlt : o + s < q
      · have h1 : q - o - s = (q - o - (s + 1)) + 1 := by omega
        rw [h1, List.getElem!_cons_succ]
        simp only [show o + s ≠ q from fun h ↦ hq h.symm, false_and, ite_false]
        congr 1
        simp only [eq_iff_iff]
        omega
      · simp only [show ¬ (o + (s + 1) ≤ q) by omega, show ¬ (o + s ≤ q) by omega, false_and, ite_false,
          show o + s ≠ q from fun h ↦ hq h.symm]

/-- **A written column** has its coefficients and leaves the other words. -/
theorem writeColumn_getElem! (words : Array K) (column : Column) (values : List K) (q : ℕ) :
    (writeColumn words column values)[q]! = if column.offset ≤ q ∧ q < column.offset + values.length ∧ q < words.size
      then (bCoefficients column.vars values.toArray)[q - column.offset]! else words[q]! := by
  have hsize := Pi1.Stack.bCoefficients_size column.vars values.toArray
  unfold writeColumn
  rw [← Array.foldl_toList, Array.toList_zipIdx, foldl_set_getElem!]
  simp only [add_zero, Nat.sub_zero, toList_getElem!, Array.length_toList, hsize, List.size_toArray]

theorem size_writeColumn (words : Array K) (column : Column) (values : List K) :
    (writeColumn words column values).size = words.size := by
  unfold writeColumn
  rw [← Array.foldl_toList, Array.toList_zipIdx, size_foldl_set]

theorem columnHolds_write {words : Array K} {column : Column} {values : List K}
    (hlen : values.length = 2 ^ column.vars) (hsize : column.offset + 2 ^ column.vars ≤ words.size) :
    ColumnHolds (writeColumn words column values) column values := fun k hk ↦ by
  rw [writeColumn_getElem!, ite_eq_left ⟨by omega, by omega, by omega⟩, Nat.add_sub_cancel_left]

theorem columnHolds_write_apart {words : Array K} {column target : Column} {values v : List K}
    (hap : ColumnsApart column target) (hlen : values.length = 2 ^ column.vars) (h : ColumnHolds words target v) :
    ColumnHolds (writeColumn words column values) target v := fun k hk ↦ by
  rw [writeColumn_getElem!, ite_eq_right (by unfold ColumnsApart at hap; omega), h k hk]

theorem columnHolds_set {words : Array K} {target : Column} {v : List K} {q : ℕ} (x : K)
    (hq : q < target.offset ∨ target.offset + 2 ^ target.vars ≤ q) (h : ColumnHolds words target v) :
    ColumnHolds (words.set! q x) target v := fun k hk ↦ by
  rw [getElem!_set!, ite_eq_right (by omega), h k hk]

/-- **A fold of writes** to the target with its values and to columns apart from it gives the target its values. -/
theorem columnHolds_foldl {α : Type} (L : List α) (step : Array K → α → Array K) (col : α → Column)
    (vals : α → List K) {target : Column} {v : List K}
    (hstep : ∀ words, ∀ a ∈ L, step words a = writeColumn words (col a) (vals a))
    (hL : ∀ a ∈ L, (col a = target ∧ vals a = v) ∨ ColumnsApart (col a) target)
    (hlen : ∀ a ∈ L, (vals a).length = 2 ^ (col a).vars) :
    ∀ {words : Array K}, target.offset + 2 ^ target.vars ≤ words.size →
      (ColumnHolds words target v ∨ ∃ a ∈ L, col a = target) → ColumnHolds (L.foldl step words) target v := by
  induction L with
  | nil => intro words _ h; simpa only [List.foldl_nil, List.not_mem_nil, false_and, exists_false, or_false] using h
  | cons a L ih =>
    intro words hsize h
    rw [List.foldl_cons, hstep words a List.mem_cons_self]
    have hsize' : target.offset + 2 ^ target.vars ≤ (writeColumn words (col a) (vals a)).size := by
      rwa [size_writeColumn]
    refine ih (fun w a' ha' ↦ hstep w a' (List.mem_cons_of_mem _ ha'))
      (fun a' ha' ↦ hL a' (List.mem_cons_of_mem _ ha')) (fun a' ha' ↦ hlen a' (List.mem_cons_of_mem _ ha')) hsize' ?_
    rcases hL a List.mem_cons_self with ⟨hc, hv⟩ | hap
    · left
      rw [hc, hv]
      exact columnHolds_write (by rw [← hv, hlen a List.mem_cons_self, hc]) hsize
    · rcases h with h | ⟨a', ha', hc'⟩
      · exact Or.inl (columnHolds_write_apart hap (hlen a List.mem_cons_self) h)
      · rcases List.mem_cons.mp ha' with rfl | ha'
        · exact absurd hap (by rw [hc']; unfold ColumnsApart; have := Nat.two_pow_pos target.vars; omega)
        · exact Or.inr ⟨a', ha', hc'⟩

/-! ## The columns of `F` -/

variable (c : Circuit) (bytecode : List UInt64)

theorem blockVars_getElem! {x : ℕ} (hx : x < 61) : (blockVars c)[x]! = varsAt c x := by
  rw [blockVars, copyLists_length, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_take_of_lt hx,
    allLists_getElem? c (by omega)]
  rfl

theorem blockVars_length : (blockVars c).length = 61 := by
  simp only [blockVars, copyLists_length, List.map_take, List.length_take, List.length_map, allLists_length,
    Nat.reduceLeDiff, inf_of_le_left]

theorem fSizes_length : (fSizes c bytecode).length = 70 := by
  simp only [fSizes, List.reduceReplicate, List.append_assoc, List.cons_append, List.nil_append, List.length_append,
    blockVars_length, List.length_cons, List.length_nil, zero_add, Nat.reduceAdd]

theorem fSizes_getElem! {k : ℕ} (hk : k < 70) : (fSizes c bytecode)[k]! =
    if k < 61 then varsAt c k else if k < 64 then constantVars c else if k < 68 then gateVarsOf c
    else if k = 68 then recordVars c + 1 else bits bytecode.length := by
  have h61 := blockVars_length c
  rw [fSizes, List.getElem!_eq_getElem?_getD]
  rcases (show k < 61 ∨ (61 ≤ k ∧ k < 64) ∨ (64 ≤ k ∧ k < 68) ∨ k = 68 ∨ k = 69 by omega) with
    h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl | rfl
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD, blockVars_getElem! c h, ite_eq_left h]
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_append_right (by omega), List.getElem?_replicate]
    simp only [show k - (blockVars c).length < 3 by omega, ↓reduceIte, Nat.default_eq_zero, Option.getD_some,
      show ¬k < 61 by omega, h2]
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega),
      List.getElem?_replicate]
    simp only [List.reduceReplicate, List.length_append, h61, List.length_cons, List.length_nil, zero_add,
      Nat.reduceAdd, show k - (61 + 3) < 4 by omega, ↓reduceIte, Nat.default_eq_zero, Option.getD_some,
      show ¬k < 61 by omega, show ¬k < 64 by omega, h2]
  · rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.reduceReplicate, List.append_assoc, List.cons_append, List.nil_append, List.length_append, h61,
      List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, tsub_self, Order.lt_two_iff, zero_le, getElem?_pos,
      List.getElem_cons_zero, Nat.default_eq_zero, Option.getD_some, Nat.reduceLT, ↓reduceIte, lt_self_iff_false]
  · rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.reduceReplicate, List.append_assoc, List.cons_append, List.nil_append, List.length_append, h61,
      List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Nat.reduceSub, Order.lt_two_iff, Std.le_refl,
      getElem?_pos, List.getElem_cons_succ, List.getElem_cons_zero, Nat.default_eq_zero, Option.getD_some, Nat.reduceLT,
      ↓reduceIte, Nat.succ_ne_self]

/-- **The columns of `F`** have their sizes in `F`, end before its end, and are apart. -/
theorem fPlaced_spec : (fPlaced c bytecode).1.length = 70 ∧
    (∀ k < 70, (fPlaced c bytecode).1[k]!.stack = Spec.Middle.f ∧
      (fPlaced c bytecode).1[k]!.vars = (fSizes c bytecode)[k]! ∧
      (fPlaced c bytecode).1[k]!.offset + 2 ^ (fSizes c bytecode)[k]! ≤ (fPlaced c bytecode).2) ∧
    ∀ k < 70, ∀ k' < 70, k ≠ k' → ColumnsApart (fPlaced c bytecode).1[k]! (fPlaced c bytecode).1[k']! := by
  have h := place_spec Spec.Middle.f 0 (fSizes c bytecode)
  rw [fSizes_length] at h
  exact h

theorem zip_map_self {α β : Type} (g : α → β) : ∀ l : List α, l.zip (l.map g) = l.map fun x ↦ (x, g x)
  | [] => rfl
  | x :: l => by simp only [List.map_cons, List.zip_cons_cons, zip_map_self g l]

theorem columnHolds_setFold {α : Type} (L : List α) (step : Array K → α → Array K) (pos : α → ℕ) (x : α → K)
    {target : Column} {v : List K} (hstep : ∀ words, ∀ a ∈ L, step words a = words.set! (pos a) (x a))
    (hpos : ∀ a ∈ L, pos a < target.offset ∨ target.offset + 2 ^ target.vars ≤ pos a) :
    ∀ {words : Array K}, ColumnHolds words target v → ColumnHolds (L.foldl step words) target v := by
  induction L with
  | nil => exact fun h ↦ h
  | cons a L ih =>
    intro words h
    rw [List.foldl_cons, hstep words a List.mem_cons_self]
    exact ih (fun w a' ha' ↦ hstep w a' (List.mem_cons_of_mem _ ha'))
      (fun a' ha' ↦ hpos a' (List.mem_cons_of_mem _ ha')) (columnHolds_set _ (hpos a List.mem_cons_self) h)

theorem size_foldl {α : Type} (L : List α) (step : Array K → α → Array K)
    (hstep : ∀ words, ∀ a ∈ L, (step words a).size = words.size) :
    ∀ words : Array K, (L.foldl step words).size = words.size := by
  induction L with
  | nil => exact fun _ ↦ rfl
  | cons a L ih =>
    intro words
    rw [List.foldl_cons, ih (fun w a' ha' ↦ hstep w a' (List.mem_cons_of_mem _ ha')), hstep words a List.mem_cons_self]

theorem size_foldl_writeColumn {α : Type} (L : List α) (col : α → Column) (vals : α → List K) (w : Array K) :
    (L.foldl (fun w a ↦ writeColumn w (col a) (vals a)) w).size = w.size :=
  size_foldl L _ (fun _ _ _ ↦ size_writeColumn _ _ _) w

/-- The tags of `σ` of copy block `x`. -/
def sigmaColumn (x : ℕ) : List K :=
  (List.range (2 ^ varsAt c x)).map fun i ↦ tag (sigmaOf c)[(offsetsOf c)[x]! + i]!

/-- Limb `j` of the constants. -/
def constantColumn (j : ℕ) : List K :=
  (List.range (2 ^ constantVars c)).map fun r ↦ K.ofLane (((constantsOf c)[r]?.map (·[j]!)).getD 0)

/-- The mask of gate operand `x`, `1` at a word node. -/
def maskColumn (x : ℕ) : List K :=
  (List.range (2 ^ gateVarsOf c)).map fun i ↦ K.ofLane (if let some (.word _) := (allLists c)[x]!.2[i]! then 1 else 0)

/-- The shuffle number of each row of the record table. -/
def levColumn : List K := (halfLevels c ++ halfLevels c).map fun l ↦ K.ofLane l.toUInt64

theorem mem_sigmaStage {a : Block × List K} (ha : a ∈ (blocksOf c bytecode).zip (sigmaValues c bytecode)) :
    ∃ y < 61, a.1.sigma = (fPlaced c bytecode).1[y]! ∧ a.2 = sigmaColumn c y := by
  rw [sigmaValues, zip_map_self, blocksOf, List.map_map, List.mem_map] at ha
  obtain ⟨y, hy, rfl⟩ := ha
  rw [List.mem_range, blockVars_length] at hy
  refine ⟨y, hy, rfl, ?_⟩
  simp only [Function.comp_apply, sigmaColumn, blockVars_getElem! c hy]

theorem mem_constantStage {a : Column × ℕ}
    (ha : a ∈ (limbsFrom (fPlaced c bytecode).1 61).zipIdx) :
    ∃ j < 3, a.1 = (fPlaced c bytecode).1[61 + j]! ∧ a.2 = j := by
  obtain ⟨hlen, -, -⟩ := fPlaced_spec c bytecode
  rw [List.mem_iff_getElem] at ha
  obtain ⟨j, hj, rfl⟩ := ha
  simp only [List.length_zipIdx, limbsFrom, List.length_take, List.length_drop, hlen] at hj
  refine ⟨j, by omega, ?_, by simp only [List.getElem_zipIdx, zero_add]⟩
  simp only [List.getElem_zipIdx, limbsFrom, List.getElem_take, List.getElem_drop]
  rw [getElem!_pos _ _ (by omega)]

theorem mem_maskStage {a : List K × Column}
    (ha : a ∈ ((List.range 4).map (maskColumn c)).zip
      ((List.range 4).map fun x ↦ (fPlaced c bytecode).1[64 + x]!)) :
    ∃ x < 4, a.1 = maskColumn c x ∧ a.2 = (fPlaced c bytecode).1[64 + x]! := by
  rw [List.mem_iff_getElem] at ha
  obtain ⟨x, hx, rfl⟩ := ha
  simp only [List.length_zip, List.length_map, List.length_range, min_self] at hx
  exact ⟨x, hx, by simp, by simp⟩

/-- The values of column `t` of `F`. -/
def fixedColumn (t : ℕ) : List K :=
  if t < 61 then sigmaColumn c t else if t < 64 then constantColumn c (t - 61) else if t < 68 then maskColumn c (t - 64)
  else levColumn c

theorem halfLevels_length : (halfLevels c).length = 2 ^ recordVars c := by
  have h1 := le_two_pow_bits ((c.shuffles.toList.map (·.src.length)).sum)
  have h2 : 2 ^ bits ((c.shuffles.toList.map (·.src.length)).sum) ≤ 2 ^ recordVars c :=
    Nat.pow_le_pow_right two_pos (le_max_left _ _)
  have h3 : (c.shuffles.toList.zipIdx.map fun x ↦ x.1.src.length) = c.shuffles.toList.map (·.src.length) := by
    conv_rhs => rw [← List.zipIdx_map_fst 0 c.shuffles.toList, List.map_map]
    rfl
  simp only [halfLevels, List.rightpad, List.length_append, List.length_replicate, List.length_flatMap]
  simp only [h3]
  omega

theorem fixedColumn_length {t : ℕ} (ht : t < 69) :
    (fixedColumn c t).length = 2 ^ (fPlaced c bytecode).1[t]!.vars := by
  rw [((fPlaced_spec c bytecode).2.1 t (by omega)).2.1, fSizes_getElem! c bytecode (by omega)]
  unfold fixedColumn
  split_ifs <;> simp [sigmaColumn, constantColumn, maskColumn, levColumn, halfLevels_length, pow_succ] <;> omega

theorem fixedOf_size : (fixedOf c bytecode).size = 2 ^ stackVars (fPlaced c bytecode).2 := by
  unfold fixedOf
  dsimp only
  rw [size_foldl _ _ (fun _ _ _ ↦ by simp), size_writeColumn, size_foldl _ _ (fun _ _ _ ↦ size_writeColumn _ _ _),
    size_foldl _ _ (fun _ _ _ ↦ size_writeColumn _ _ _), size_foldl _ _ (fun _ _ _ ↦ size_writeColumn _ _ _),
    Array.size_replicate]

theorem fPlaced_end {t : ℕ} (ht : t < 70) :
    (fPlaced c bytecode).1[t]!.offset + 2 ^ (fPlaced c bytecode).1[t]!.vars ≤ 2 ^ stackVars (fPlaced c bytecode).2 := by
  obtain ⟨-, hcol, -⟩ := fPlaced_spec c bytecode
  rw [(hcol t ht).2.1]
  have h1 := (hcol t ht).2.2
  have h2 := le_two_pow_bits (fPlaced c bytecode).2
  have h3 : 2 ^ bits (fPlaced c bytecode).2 ≤ 2 ^ stackVars (fPlaced c bytecode).2 :=
    Nat.pow_le_pow_right two_pos (le_max_left _ _)
  omega

/-- **`F` holds the coefficients of each column's values.** -/
theorem fixedOf_columnHolds (hbytecode : bytecode.length = 2 ^ bits bytecode.length) {t : ℕ} (ht : t < 69) :
    ColumnHolds (fixedOf c bytecode) (fPlaced c bytecode).1[t]! (fixedColumn c t) := by
  obtain ⟨-, hcol, hap⟩ := fPlaced_spec c bytecode
  set f := (fPlaced c bytecode).1
  have hcases : ∀ t' < 70, t' ≠ t → ColumnsApart f[t']! f[t]! := fun t' ht' hne ↦ hap t' ht' t (by omega) hne
  have hend := fPlaced_end c bytecode (t := t) (by omega)
  have hlen := fun t' (ht' : t' < 69) ↦ fixedColumn_length c bytecode ht'
  have hpick : ∀ t' < 69, (f[t']! = f[t]! ∧ fixedColumn c t' = fixedColumn c t) ∨ ColumnsApart f[t']! f[t]! := by
    intro t' ht'
    by_cases h : t' = t
    · exact Or.inl ⟨by rw [h], by rw [h]⟩
    · exact Or.inr (hcases t' (by omega) h)
  have hcolumn : ∀ t' < 69, fixedColumn c t' = if t' < 61 then sigmaColumn c t' else if t' < 64 then
      constantColumn c (t' - 61) else if t' < 68 then maskColumn c (t' - 64) else levColumn c := fun _ _ ↦ rfl
  unfold fixedOf
  dsimp only
  simp only [blockVars_length, Nat.reduceAdd]
  refine columnHolds_setFold bytecode.zipIdx _ (fun a ↦ f[69]!.offset + a.2) (fun a ↦ K.ofLane a.1)
    (fun _ _ _ ↦ rfl) (fun a ha ↦ ?_) ?_
  · have h69 := hcases 69 (by omega) (by omega)
    have hv : f[69]!.vars = bits bytecode.length := by
      rw [(hcol 69 (by omega)).2.1, fSizes_getElem! c bytecode (by omega)]
      rfl
    have ha2 := List.snd_lt_of_mem_zipIdx ha
    unfold ColumnsApart at h69
    rw [hv, ← hbytecode] at h69
    omega
  have hlev : (levColumn c).length = 2 ^ f[68]!.vars := by simpa [hcolumn] using hlen 68 (by omega)
  have hsize3 : ∀ w : Array K, w.size = 2 ^ stackVars (fPlaced c bytecode).2 →
      f[t]!.offset + 2 ^ f[t]!.vars ≤ w.size := fun w hw ↦ by rw [hw]; exact hend
  by_cases h68 : t = 68
  · subst h68
    exact columnHolds_write hlev (hsize3 _ (by simp only [size_foldl_writeColumn, Array.size_replicate]))
  refine columnHolds_write_apart (hcases 68 (by omega) (Ne.symm h68)) hlev ?_
  have hmask : ∀ x < 4, fixedColumn c (64 + x) = maskColumn c x := fun x hx ↦ by
    rw [hcolumn (64 + x) (by omega), ite_eq_right (show ¬ 64 + x < 61 by omega),
      ite_eq_right (show ¬ 64 + x < 64 by omega), ite_eq_left (show 64 + x < 68 by omega), Nat.add_sub_cancel_left]
  have hconst : ∀ j < 3, fixedColumn c (61 + j) = constantColumn c j := fun j hj ↦ by
    rw [hcolumn (61 + j) (by omega), ite_eq_right (show ¬ 61 + j < 61 by omega),
      ite_eq_left (show 61 + j < 64 by omega), Nat.add_sub_cancel_left]
  have hsigma : ∀ y < 61, fixedColumn c y = sigmaColumn c y := fun y hy ↦ by
    rw [hcolumn y (by omega), ite_eq_left hy]
  refine columnHolds_foldl _ _ (fun a ↦ a.2) (fun a ↦ a.1) ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ _ ↦ rfl
  · intro a ha
    obtain ⟨x, hx, h1, h2⟩ := mem_maskStage c bytecode ha
    rw [h1, h2, ← hmask x hx]
    exact hpick (64 + x) (by omega)
  · intro a ha
    obtain ⟨x, hx, h1, h2⟩ := mem_maskStage c bytecode ha
    rw [h1, h2, ← hmask x hx, hlen (64 + x) (by omega)]
  · exact hsize3 _ (by simp only [size_foldl_writeColumn, Array.size_replicate])
  by_cases hm : 64 ≤ t
  · refine Or.inr ⟨(maskColumn c (t - 64), f[t]!), ?_, rfl⟩
    rw [List.mem_iff_getElem]
    refine ⟨t - 64, by simp; omega, ?_⟩
    simp only [List.getElem_zip, List.getElem_map, List.getElem_range]
    congr 2
    omega
  refine Or.inl (columnHolds_foldl _ _ (fun a ↦ a.1) (fun a ↦ constantColumn c a.2) ?_ ?_ ?_ ?_ ?_)
  · exact fun _ _ _ ↦ rfl
  · intro a ha
    obtain ⟨j, hj, h1, h2⟩ := mem_constantStage c bytecode ha
    rw [h1, h2, ← hconst j hj]
    exact hpick (61 + j) (by omega)
  · intro a ha
    obtain ⟨j, hj, h1, h2⟩ := mem_constantStage c bytecode ha
    rw [h1, h2, ← hconst j hj, hlen (61 + j) (by omega)]
  · exact hsize3 _ (by simp only [size_foldl_writeColumn, Array.size_replicate])
  by_cases hk : 61 ≤ t
  · refine Or.inr ⟨(f[t]!, t - 61), ?_, rfl⟩
    rw [List.mk_mem_zipIdx_iff_getElem?, limbsFrom, List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop,
      show 61 + (t - 61) = t by omega, List.getElem?_eq_getElem (by rw [(fPlaced_spec c bytecode).1]; omega),
      getElem!_pos]
  refine Or.inl (columnHolds_foldl _ _ (fun a ↦ a.1.sigma) (fun a ↦ a.2) ?_ ?_ ?_ ?_ ?_)
  · exact fun _ _ _ ↦ rfl
  · intro a ha
    obtain ⟨y, hy, h1, h2⟩ := mem_sigmaStage c bytecode ha
    rw [h1, h2, ← hsigma y hy]
    exact hpick y (by omega)
  · intro a ha
    obtain ⟨y, hy, h1, h2⟩ := mem_sigmaStage c bytecode ha
    rw [h1, h2, ← hsigma y hy, hlen y (by omega)]
  · exact hsize3 _ Array.size_replicate
  have hlt : t < ((blocksOf c bytecode).zip (sigmaValues c bytecode)).length := by
    simp only [blocksOf, List.getElem!_eq_getElem?_getD, Nat.default_eq_zero, blockVars_length, sigmaValues,
      List.map_map, List.length_zip, List.length_map, List.length_range, min_self]; omega
  refine Or.inr ⟨_, List.getElem_mem hlt, ?_⟩
  simp only [blocksOf, List.getElem!_eq_getElem?_getD, Nat.default_eq_zero, List.getElem_zip, List.getElem_map,
    List.getElem_range, f]

/-- **A column of `F` reads back its values** at the tags. -/
theorem polyAt_setupFixed (hbytecode : bytecode.length = 2 ^ bits bytecode.length) (W : ℕ → ℕ → K)
    (hW : ∀ x < (fixedOf c bytecode).size, W Spec.Middle.f x = (fixedOf c bytecode)[x]!) {t : ℕ} (ht : t < 69)
    (hvars : (fPlaced c bytecode).1[t]!.vars ≤ 36) {i : ℕ} (hi : i < 2 ^ (fPlaced c bytecode).1[t]!.vars) :
    polyAt (fun g x ↦ ofK (W g x)) (fPlaced c bytecode).1[t]! (ofK (tag i)) = ofK (fixedColumn c t)[i]! := by
  have hlen := fixedColumn_length c bytecode ht
  rw [polyAt_ofK, columnK_tag hvars (fixedColumn c t).toArray (by simpa using hlen) (fun k hk ↦ ?_) hi]
  · simp only [List.getElem!_eq_getElem?_getD, Array.getD_eq_getD_getElem?, List.getElem?_toArray]
    rfl
  · have hend := fPlaced_end c bytecode (t := t) (by omega)
    rw [((fPlaced_spec c bytecode).2.1 t (by omega)).1, hW _ (by rw [fixedOf_size]; omega),
      fixedOf_columnHolds c bytecode hbytecode ht k hk, Array.getElem!_eq_getD]
    rfl

end Middle.Proof

end
