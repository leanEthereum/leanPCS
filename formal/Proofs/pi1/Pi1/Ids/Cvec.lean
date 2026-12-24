-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Ids.Functionals
public import Pi1.Ids.MainTree
public import Pi1.Ids.BusRel
-- The tables' column names are strings; the kernel evaluates their tests with the core string functions' bodies.
import all Init.Data.String.Basic
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.Repr
public import Std.Data.String.ToNat
public import Pi1.Ids.EvalTables
public import LeanVM.ToMathlib.List

@[expose] public section

/-!
# The constraint vectors' vanishing gives the Keccak VM's constraints (`BusModelG.cvec_ok`)

Where every entry of every row's constraint vector (`cvecOf`) vanishes on the constraint domain, the row counts fit
(`cvecOf` is `[1]` otherwise), and each constraint `(M_i, W_i)` of `constraintsP` has `M_i = 1` on its table's rows
(`liftP_eval`), so `W_i(ω_x) = 0` there, `W_i(ω_x)` being the constraint on `C1`'s row `x` read in `K` (`c1P_eval`):
`JUMP`'s two, the counters' inverse, the `SHA3` lanes' copies (a copy reads `q_flock`'s word `slot + 2^11 x`:
`slotP_eval`, by the coordinate functionals, `eval_yP_pointE`), the public lines. On the Keccak VM's stack read off
`C1` (`kvStack`), these are `ConstraintsVanish`, `CountsNonzero`, `PublicLinesHold` and the copies `CopiesK`
(**`cvec_ok`**).
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound Spec Spec.Pi1 Spec.KeccakVm Pi1.Stack Pi1.Sound.Code Finset Polynomial

/-! ## The polynomials at the domain's points -/

/-- **`w_m / w_r` is one** on the first `2^r` points. -/
theorem liftP_eval {r m x : ℕ} (hx : x < 2 ^ r) (hx32 : x < 2 ^ 32) : (liftP r m).eval (pointE x) = 1 := by
  unfold liftP
  rw [eval_list_prod, List.map_map]
  refine List.prod_eq_one fun y hy ↦ ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
  have hj' := (List.mem_range'_1.mp hj).1
  have h0 : x >>> j = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hj'))
  simp only [Function.comp_apply, Polynomial.eval_add, Polynomial.eval_one]
  rw [eval_digitP_pointE j hx32, h0, pointE_zero, zero_add]

/-- **`eq` at a point of bits** is the indicator of that point. -/
theorem cubeEq_bits {n i j : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n) :
    cubeEq ((List.range n).map fun l ↦ if j.testBit l then (1 : E) else 0) n i = if i = j then 1 else 0 := by
  unfold cubeEq
  have hf : ∀ k ∈ range n, (1 + ((List.range n).map fun l ↦ if j.testBit l then (1 : E) else 0).getD k 0 +
      if i.testBit k then 1 else 0) = if i.testBit k = j.testBit k then 1 else 0 := by
    intro k hk
    rw [getD_map_range _ (Finset.mem_range.mp hk)]
    cases i.testBit k <;> cases j.testBit k <;> simp [CharTwo.add_self_eq_zero]
  rw [Finset.prod_congr rfl hf]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨k, hk, hne⟩ : ∃ k < n, i.testBit k ≠ j.testBit k := by
      by_contra hc
      simp only [not_exists, not_and, not_not] at hc
      refine h (Nat.eq_of_testBit_eq fun k ↦ ?_)
      by_cases hk : k < n
      · exact hc k hk
      · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by norm_num) (by omega))),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hj (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hk) (by simp [hne])

/-- `q_flock` is listed once in `C1`'s columns. -/
theorem c1Columns_qflock_filter {S : Shape} (hs : S ∈ Security.Pi1.shapes) :
    (c1Columns S).filter (fun x ↦ x.1 == Column.qflock) =
      [(.qflock, S.heights.getD opSha3 0 + qflockRowBits, false)] := by
  rcases Pi1.Sound.Inst.shape_cases hs with rfl | rfl <;> decide +kernel

/-- **`q_flock`'s word `slot` at `y(ω_x)`** is its word `slot + 2^11 x`. -/
theorem slotP_eval {S : Shape} (hs : S ∈ Security.Pi1.shapes) (c : Stk) {slot x : ℕ} (hslot : slot < 2 ^ 11)
    (hx : x < 2 ^ S.heights.getD opSha3 0) :
    (slotP S c slot).eval (pointE x) = ofK (c (qfOff S + (slot + 2 ^ 11 * x))) := by
  have hκ : S.heights.getD opSha3 0 ≤ 21 := by
    rcases Pi1.Sound.Inst.shape_cases hs with rfl | rfl <;> decide
  have hq : qflockRowBits = 11 := rfl
  obtain ⟨off, hl, hin⟩ := limbs_single _ _ _ (c1Columns_qflock_filter hs)
  rw [hq] at hl hin
  have hlo : (layoutOf S .c1).limbs .qflock = [(0, S.heights.getD opSha3 0 + 11, off)] := hl
  have hin' : off + 2 ^ (S.heights.getD opSha3 0 + 11) ≤ 2 ^ (layoutOf S .c1).vars := hin
  have hoff : qfOff S = off := by
    unfold qfOff
    rw [hlo]
    rfl
  have hsb : slotBitsOf S = 11 := by
    unfold slotBitsOf
    rw [hlo]
    show S.heights.getD opSha3 0 + 11 - S.heights.getD opSha3 0 = 11
    omega
  have hj : slot + 2 ^ 11 * x < 2 ^ (S.heights.getD opSha3 0 + 11) := by
    rw [pow_add]
    have : 2 ^ 11 * x + 2 ^ 11 ≤ 2 ^ 11 * 2 ^ S.heights.getD opSha3 0 := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ hx
    rw [mul_comm (2 ^ S.heights.getD opSha3 0)]
    omega
  have hbit : ∀ l, (slot + 2 ^ 11 * x).testBit l = if l < 11 then slot.testBit l else x.testBit (l - 11) := by
    intro l
    rw [add_comm]
    exact Nat.testBit_two_pow_mul_add x hslot l
  unfold slotP colPoly
  rw [hlo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  simp only [limbScale, ite_true, map_one, one_mul]
  rw [hsb, eval_mlP _ (S.heights.getD opSha3 0 + 11) _ (pointE x)
    ((List.range (S.heights.getD opSha3 0 + 11)).map fun l ↦ if (slot + 2 ^ 11 * x).testBit l then (1 : E) else 0)
    (fun l hl' ↦ ?_)]
  · rw [Finset.sum_congr rfl fun i hi ↦ by rw [cubeEq_bits (Finset.mem_range.mp hi) hj]]
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' (range _) (slot + 2 ^ 11 * x)]
    simp only [Finset.mem_range, hj, ite_true]
    unfold stE
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), hoff]
  · rw [getD_map_range _ hl', hbit l]
    by_cases h11 : l < 11
    · simp only [h11, ↓reduceIte, eval_C]
    · simp only [h11, ↓reduceIte]
      rw [eval_yP_pointE (functionalsCorrect_of hs) (by omega) (by omega) hx]

/-! ## `C1`'s columns at the points -/

section Cols

variable {S : Shape} (hs : S ∈ Security.Pi1.shapes) (c : Stk)

include hs in
theorem c1P_table_eval {o i x : ℕ} (ho : o < 6) (hi : i < (tables.getD o default).width)
    (hx : x < 2 ^ S.heights.getD o 0) :
    (c1P S c (.table o i)).eval (pointE x) = ofK (c1Val S c (.table o i) (S.heights.getD o 0) x) :=
  c1P_eval c ((c1Single_of hs).1 o ho i hi) (((smallShape_of hs).1 o ho).trans (by norm_num)) hx

include hs in
theorem c1P_inverse_eval {o x : ℕ} (ho : o < 6) (hx : x < 2 ^ S.heights.getD o 0) :
    (c1P S c (.inverse o)).eval (pointE x) = ofK (c1Val S c (.inverse o) (S.heights.getD o 0) x) :=
  c1P_eval c ((c1Single_of hs).2.1 o ho) (((smallShape_of hs).1 o ho).trans (by norm_num)) hx

include hs in
theorem c1P_memory_eval {k x : ℕ} (hk : k < 4) (hx : x < 2 ^ S.logMemory) :
    (c1P S c (.memory k)).eval (pointE x) = ofK (c1Val S c (.memory k) S.logMemory x) :=
  c1P_eval c ((c1Single_of hs).2.2.1 k hk) ((smallShape_of hs).2.1.trans (by norm_num)) hx

end Cols

theorem height_le_rW (S : Shape) (o : ℕ) : S.heights.getD o 0 ≤ S.constraintVars := by
  unfold Shape.constraintVars
  rw [List.getD_eq_getElem?_getD]
  cases h : S.heights[o]? with
  | none => exact Nat.zero_le _
  | some v => exact (List.foldl_max_ge _ _).2 v (List.mem_of_getElem? h)

theorem logMemory_le_rW (S : Shape) : S.logMemory ≤ S.constraintVars := (List.foldl_max_ge _ _).1

/-! ## The lanes' slots, `JUMP`'s columns, the counters -/

theorem sha3Columns_length : sha3Columns.length = 86 := by decide

theorem drop_in (l : ℕ) : (("in_" ++ Nat.repr l).drop 3).toString = Nat.repr l := by
  rw [← String.toList_inj]
  simp

theorem drop_out (l : ℕ) : (("out_" ++ Nat.repr l).drop 4).toString = Nat.repr l := by
  rw [← String.toList_inj]
  simp

theorem keccakSlot_in (l : ℕ) : keccakSlot ("in_" ++ Nat.repr l) = some (4 * l + 2) := by
  have h1 : ("in_" ++ Nat.repr l).startsWith "in_" = true := by simp
  simp only [keccakSlot, h1, ↓reduceIte, drop_in, Nat.toNat?_repr, Option.map_some, portSlot]

theorem keccakSlot_out (l : ℕ) : keccakSlot ("out_" ++ Nat.repr l) = some (4 * l) := by
  have h1 : ("out_" ++ Nat.repr l).startsWith "in_" = false := by simp
  have h2 : ("out_" ++ Nat.repr l).startsWith "out_" = true := by simp
  simp only [keccakSlot, h1, h2, Bool.false_eq_true, ↓reduceIte, drop_out, Nat.toNat?_repr, Option.map_some,
    portSlot]

theorem repr_inj {a b : ℕ} (h : Nat.repr a = Nat.repr b) : a = b := by
  have := congrArg String.toNat? h
  rw [Nat.toNat?_repr, Nat.toNat?_repr] at this
  exact Option.some.inj this

theorem in16 : "in_" ++ Nat.repr 16 = "in_16" := by decide +kernel

theorem in_beq_in16 (l : ℕ) : ("in_" ++ Nat.repr l == "in_16") = decide (l = 16) := by
  by_cases h : l = 16
  · subst h
    simp only [decide_true, beq_iff_eq]
    exact in16
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro he
    have h2 : "in_" ++ Nat.repr l = "in_" ++ Nat.repr 16 := he.trans in16.symm
    have h3 : Nat.repr l = Nat.repr 16 := by
      rw [← String.toList_inj] at h2 ⊢
      simpa using h2
    exact h (repr_inj h3)

theorem out_beq_in16 (l : ℕ) : ("out_" ++ Nat.repr l == "in_16") = false := by
  rw [beq_eq_false_iff_ne]
  intro he
  have := congrArg String.toList he
  simp at this

theorem sha3Columns_in (l : ℕ) (hl : l < 25) : sha3Columns.getD (9 + l) "" = "in_" ++ Nat.repr l := by
  unfold sha3Columns
  rw [List.getD_eq_getElem?_getD, List.append_assoc, List.append_assoc, List.append_assoc,
    List.getElem?_append_right (by simp), List.getElem?_append_left (by simp [hl])]
  simp [hl]
  rfl

theorem sha3Columns_out (l : ℕ) (hl : l < 25) : sha3Columns.getD (34 + l) "" = "out_" ++ Nat.repr l := by
  unfold sha3Columns
  rw [List.getD_eq_getElem?_getD, List.append_assoc, List.append_assoc, List.append_assoc,
    List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega),
    List.getElem?_append_left (by simp; omega)]
  simp only [List.length_cons, List.length_nil, List.length_map, List.length_range]
  rw [show 34 + l - (8 + 1) - 25 = l by omega]
  simp [hl]
  rfl

/-- **The input lanes' slots**: `in_l` is column `9 + l`, at `q_flock`'s word `4 l + 2`, `END_BIT` in lane `16`. -/
theorem lanes_in (l : Fin 25) : keccakSlot (sha3Columns.getD (9 + l.val) "") = some (4 * l.val + 2) ∧
    K.ofLane (keccakSlotOffset (sha3Columns.getD (9 + l.val) "")) = _root_.KeccakVm.laneOffset l := by
  rw [sha3Columns_in l.val l.isLt]
  refine ⟨keccakSlot_in l.val, ?_⟩
  unfold keccakSlotOffset _root_.KeccakVm.laneOffset
  rw [in_beq_in16]
  by_cases h : l.val = 16
  · simp [h, _root_.KeccakVm.endLane, endBit, _root_.KeccakVm.endBit]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, show ¬ l.val = _root_.KeccakVm.endLane from h]
    rfl

/-- **The output lanes' slots**: `out_l` is column `34 + l`, at `q_flock`'s word `4 l`. -/
theorem lanes_out (l : Fin 25) : keccakSlot (sha3Columns.getD (34 + l.val) "") = some (4 * l.val) ∧
    K.ofLane (keccakSlotOffset (sha3Columns.getD (34 + l.val) "")) = 0 := by
  rw [sha3Columns_out l.val l.isLt]
  refine ⟨keccakSlot_out l.val, ?_⟩
  unfold keccakSlotOffset
  rw [out_beq_in16]
  rfl

theorem jump_idx : colIndex jumpColumns "b" = 13 ∧ colIndex jumpColumns "v_cond" = 5 ∧
    colIndex jumpColumns "w" = 12 := by decide +kernel

set_option maxRecDepth 100000 in
/-- **The instance's count columns are the verifier's counters**, table by table. -/
theorem counts_eq : ∀ j : Fin 6,
    (_root_.KeccakVm.KeccakIsa.counts ⟨j.val + 3, by omega⟩).map (·.val) = (tables.getD j.val default).countColumns := by
  decide +kernel

/-! ## The rows' constraints -/

/-- **What the constraint quotient gives on `C1`'s rows.** -/
structure RowConstraints (S : Shape) (pw : List E) (c : Stk) : Prop where
  jump : ∀ x < 2 ^ S.heights.getD opJump 0,
    c1Val S c (.table opJump 13) (S.heights.getD opJump 0) x +
        c1Val S c (.table opJump 5) (S.heights.getD opJump 0) x *
          c1Val S c (.table opJump 12) (S.heights.getD opJump 0) x = 0 ∧
      c1Val S c (.table opJump 5) (S.heights.getD opJump 0) x *
        (c1Val S c (.table opJump 13) (S.heights.getD opJump 0) x + 1) = 0
  counters : ∀ o < 6, ∀ x < 2 ^ S.heights.getD o 0,
    c1Val S c (.inverse o) (S.heights.getD o 0) x *
      ((tables.getD o default).countColumns.map fun j ↦ c1Val S c (.table o j) (S.heights.getD o 0) x).prod = 1
  copies : ∀ x < 2 ^ S.heights.getD opSha3 0, ∀ l : Fin 25,
    c1Val S c (.table opSha3 (9 + l.val)) (S.heights.getD opSha3 0) x =
        c (qfOff S + (4 * l.val + 2) + 2 ^ qflockRowBits * x) + _root_.KeccakVm.laneOffset l ∧
      c1Val S c (.table opSha3 (34 + l.val)) (S.heights.getD opSha3 0) x =
        c (qfOff S + 4 * l.val + 2 ^ qflockRowBits * x)
  lines : ∀ k < 3, ofK (c1Val S c (.memory k) S.logMemory 0) = ((linesOf pw).getD k (0, 0)).1 ∧
    ofK (c1Val S c (.memory k) S.logMemory 1) = ((linesOf pw).getD k (0, 0)).2

theorem eK_eq (u : UInt64) : eK u = ofK (K.ofLane u) := rfl

/-- In characteristic two, `ofK a + ofK b + ofK d = 0` is `a = b + d`. -/
theorem eq_of_ofK3 {a b d : K} (h : ofK a + ofK b + ofK d = 0) : a = b + d := by
  rw [← ofK_add, ← ofK_add] at h
  have : a + b + d = 0 := ofK_injective (h.trans ofK_zero'.symm)
  rw [add_assoc] at this
  exact CharTwo.add_eq_zero.mp this

theorem ofK_listProd (l : List K) : ofK l.prod = (l.map ofK).prod := map_list_prod (algebraMap K E) l

theorem mem_zipIdx_get {α : Type} (l : List α) (i : ℕ) (hi : i < l.length) : (l[i], i) ∈ l.zipIdx :=
  List.mem_iff_getElem.mpr ⟨i, by simpa using hi, by simp [List.getElem_zipIdx]⟩

theorem tables_mem {o : ℕ} (ho : o < 6) : tables.getD o default ∈ tables := by
  rw [List.getD_eq_getElem _ _ (by rw [tables_lengthE]; exact ho)]
  exact List.getElem_mem _

theorem sha3_table : tables.getD opSha3 default = ⟨opSha3, sha3Columns, flushesSha3⟩ := rfl

theorem jump_table : tables.getD opJump default = ⟨opJump, jumpColumns, flushesJump⟩ := rfl

/-- A `SHA3` lane's copy is one of the table's constraints. -/
theorem copy_mem (S : Shape) (c : Stk) {col slot : ℕ} (hcol : col < 86)
    (hslot : keccakSlot (sha3Columns.getD col "") = some slot) :
    (liftP (S.heights.getD opSha3 0) S.constraintVars,
      c1P S c (.table opSha3 col) + slotP S c slot + C (eK (keccakSlotOffset (sha3Columns.getD col "")))) ∈
        tableConstraintsP S c (tables.getD opSha3 default) := by
  rw [sha3_table]
  dsimp only [tableConstraintsP]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_left_of_eq_true _ _ (eq_true rfl), List.nil_append]
  refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨(sha3Columns.getD col "", col), ?_, ?_⟩)
  · rw [List.getD_eq_getElem _ _ (by rw [sha3Columns_length]; exact hcol)]
    exact mem_zipIdx_get _ _ _
  · simp only [hslot, Option.map_some]

/-- **The tables' constraints vanish on their rows**: each table's constraint, lifted to the rows' variables, is zero
at every row of the table's height. -/
def TablesVanish (S : Shape) (c : Stk) : Prop :=
  ∀ o < 6, ∀ W, (liftP (S.heights.getD o 0) S.constraintVars, W) ∈ tableConstraintsP S c (tables.getD o default) →
    ∀ x < 2 ^ S.heights.getD o 0, W.eval (pointE x) = 0

/-- The constraints vanishing on the rows' cube make the tables' vanish on their rows. -/
theorem tablesVanish_of {S : Shape} (hs : S ∈ Security.Pi1.shapes) {c : Stk} {pw : List E}
    (hzero : ∀ mw ∈ constraintsP S c pw, ∀ x < 2 ^ S.constraintVars, (mw.1 * mw.2).eval (pointE x) = 0) :
    TablesVanish S c := by
  intro o ho W hW x hx
  have hx' : x < 2 ^ S.constraintVars :=
    lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (height_le_rW S o))
  have hx32 : x < 2 ^ 32 :=
    lt_of_lt_of_le hx' (Nat.pow_le_pow_right (by norm_num) (by have := (smallShape_of hs).2.2.2.1; omega))
  have := hzero _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, tables_mem ho, hW⟩)) x hx'
  rwa [Polynomial.eval_mul, liftP_eval hx hx32, one_mul] at this

/-- **`JUMP`'s two constraints** hold on its rows. -/
theorem jump_rows {S : Shape} (hs : S ∈ Security.Pi1.shapes) {c : Stk} (htab : TablesVanish S c) :
    ∀ x < 2 ^ S.heights.getD opJump 0,
      c1Val S c (.table opJump 13) (S.heights.getD opJump 0) x +
          c1Val S c (.table opJump 5) (S.heights.getD opJump 0) x *
            c1Val S c (.table opJump 12) (S.heights.getD opJump 0) x = 0 ∧
        c1Val S c (.table opJump 5) (S.heights.getD opJump 0) x *
          (c1Val S c (.table opJump 13) (S.heights.getD opJump 0) x + 1) = 0 := by
  intro x hx
  obtain ⟨hb, hv, hw⟩ := jump_idx
  have hmem1 : (liftP (S.heights.getD opJump 0) S.constraintVars,
      c1P S c (.table opJump 13) + c1P S c (.table opJump 5) * c1P S c (.table opJump 12)) ∈
        tableConstraintsP S c (tables.getD opJump default) := by
    rw [jump_table]
    dsimp only [tableConstraintsP]
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), hb, hv, hw]
    simp
  have hmem2 : (liftP (S.heights.getD opJump 0) S.constraintVars,
      c1P S c (.table opJump 5) * (c1P S c (.table opJump 13) + 1)) ∈
        tableConstraintsP S c (tables.getD opJump default) := by
    rw [jump_table]
    dsimp only [tableConstraintsP]
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), hb, hv]
    simp
  have e1 := htab opJump (by decide) _ hmem1 x hx
  have e2 := htab opJump (by decide) _ hmem2 x hx
  have hw' : ∀ i < 14, (c1P S c (.table opJump i)).eval (pointE x) =
      ofK (c1Val S c (.table opJump i) (S.heights.getD opJump 0) x) := fun i hi ↦
    c1P_table_eval hs c (by decide) (by rw [jump_table]; simpa [Table.width, jumpColumns] using hi) hx
  simp only [Polynomial.eval_add, Polynomial.eval_mul, eval_one] at e1 e2
  rw [hw' 13 (by norm_num), hw' 5 (by norm_num), hw' 12 (by norm_num)] at e1
  rw [hw' 13 (by norm_num), hw' 5 (by norm_num)] at e2
  refine ⟨ofK_injective ?_, ofK_injective ?_⟩
  · rw [ofK_add, ofK_mul, ofK_zero']
    exact e1
  · rw [ofK_mul, ofK_add, ofK_one, ofK_zero']
    exact e2

/-- **The counters**: on each table's rows, the inverse column times the counter columns' product is one. -/
theorem counters_rows {S : Shape} (hs : S ∈ Security.Pi1.shapes) {c : Stk} (htab : TablesVanish S c) :
    ∀ o < 6, ∀ x < 2 ^ S.heights.getD o 0,
      c1Val S c (.inverse o) (S.heights.getD o 0) x *
        ((tables.getD o default).countColumns.map fun j ↦ c1Val S c (.table o j) (S.heights.getD o 0) x).prod = 1 := by
  intro o ho x hx
  have hop := Pi1.Ids.tables_opcodeE o ho
  have hmem : (liftP (S.heights.getD o 0) S.constraintVars, c1P S c (.inverse o) *
      ((tables.getD o default).countColumns.map fun j ↦ c1P S c (.table o j)).prod + 1) ∈
        tableConstraintsP S c (tables.getD o default) := by
    dsimp only [tableConstraintsP]
    rw [hop]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  have e := htab o ho _ hmem x hx
  rw [Polynomial.eval_add, Polynomial.eval_mul, eval_one, eval_list_prod, List.map_map,
    c1P_inverse_eval hs c ho hx] at e
  have hc : ∀ j ∈ (tables.getD o default).countColumns,
      (Polynomial.eval (pointE x) ∘ fun j ↦ c1P S c (.table o j)) j =
        ofK (c1Val S c (.table o j) (S.heights.getD o 0) x) := by
    intro j hj
    have : j < (tables.getD o default).width := by
      unfold Table.countColumns at hj
      exact List.mem_range.mp (List.mem_filter.mp hj).1
    exact c1P_table_eval hs c ho this hx
  rw [List.map_congr_left hc] at e
  refine ofK_injective ?_
  rw [ofK_mul, ofK_one, ofK_listProd, List.map_map]
  exact CharTwo.add_eq_zero.mp e

/-- **The lanes' copies**: on `SHA3`'s rows, its 25 input and 25 output lanes are `q_flock`'s, the input's with its
offset. -/
theorem copies_rows {S : Shape} (hs : S ∈ Security.Pi1.shapes) {c : Stk} (htab : TablesVanish S c) :
    ∀ x < 2 ^ S.heights.getD opSha3 0, ∀ l : Fin 25,
      c1Val S c (.table opSha3 (9 + l.val)) (S.heights.getD opSha3 0) x =
          c (qfOff S + (4 * l.val + 2) + 2 ^ qflockRowBits * x) + _root_.KeccakVm.laneOffset l ∧
        c1Val S c (.table opSha3 (34 + l.val)) (S.heights.getD opSha3 0) x =
          c (qfOff S + 4 * l.val + 2 ^ qflockRowBits * x) := by
  intro x hx l
  have hq : qflockRowBits = 11 := rfl
  have hwid : ∀ col < 86, col < (tables.getD opSha3 default).width := fun col h ↦ by
    rw [sha3_table]
    simpa [Table.width, sha3Columns_length] using h
  obtain ⟨hin, hino⟩ := lanes_in l
  obtain ⟨hout, houto⟩ := lanes_out l
  have hl := l.isLt
  have e1 := htab opSha3 (by decide) _ (copy_mem S c (by omega) hin) x hx
  have e2 := htab opSha3 (by decide) _ (copy_mem S c (by omega) hout) x hx
  rw [Polynomial.eval_add, Polynomial.eval_add, c1P_table_eval hs c (by decide) (hwid _ (by omega)) hx,
    slotP_eval hs c (by omega) hx, eval_C, eK_eq, hino] at e1
  rw [Polynomial.eval_add, Polynomial.eval_add, c1P_table_eval hs c (by decide) (hwid _ (by omega)) hx,
    slotP_eval hs c (by omega) hx, eval_C, eK_eq, houto] at e2
  refine ⟨(eq_of_ofK3 e1).trans ?_, (eq_of_ofK3 e2).trans ?_⟩
  · rw [hq]
    congr 2
    omega
  · rw [hq, add_zero]
    congr 1
    omega

/-- **The public lines**: the memory's first two rows of its three public columns are the public words' lines. -/
theorem lines_rows {S : Shape} (hs : S ∈ Security.Pi1.shapes) {c : Stk} {pw : List E}
    (hzero : ∀ mw ∈ constraintsP S c pw, ∀ x < 2 ^ S.constraintVars, (mw.1 * mw.2).eval (pointE x) = 0) :
    ∀ k < 3, ofK (c1Val S c (.memory k) S.logMemory 0) = ((linesOf pw).getD k (0, 0)).1 ∧
      ofK (c1Val S c (.memory k) S.logMemory 1) = ((linesOf pw).getD k (0, 0)).2 := by
  intro k hk
  have h1 : 1 ≤ S.logMemory := (smallShape_of hs).2.2.2.2.2
  have hlen : (linesOf pw).length = 3 := rfl
  have hmem : (liftP 1 S.constraintVars,
      c1P S c (.memory k) + C ((linesOf pw).getD k (0, 0)).1 +
        X * C (((linesOf pw).getD k (0, 0)).1 + ((linesOf pw).getD k (0, 0)).2)) ∈
          constraintsP S c pw := by
    refine List.mem_append_right _ (List.mem_map.mpr ⟨((linesOf pw).getD k (0, 0), k), ?_, rfl⟩)
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hk)]
    exact mem_zipIdx_get _ _ _
  have hrW : 1 ≤ S.constraintVars := h1.trans (logMemory_le_rW _)
  have e0 := hzero _ hmem 0 (Nat.two_pow_pos _)
  have e1 := hzero _ hmem 1 (Nat.one_lt_two_pow (by omega))
  rw [Polynomial.eval_mul, liftP_eval (by norm_num) (by norm_num), one_mul] at e0 e1
  simp only [Polynomial.eval_add, Polynomial.eval_mul, eval_C, eval_X] at e0 e1
  rw [c1P_memory_eval hs c (by omega) (Nat.two_pow_pos _), pointE_zero, zero_mul, add_zero] at e0
  rw [c1P_memory_eval hs c (by omega) (Nat.one_lt_two_pow (by omega)), pointE_one, one_mul] at e1
  refine ⟨CharTwo.add_eq_zero.mp e0, CharTwo.add_eq_zero.mp ?_⟩
  set a := ((linesOf pw).getD k (0, 0)).1
  set b := ((linesOf pw).getD k (0, 0)).2
  have : ofK (c1Val S c (.memory k) S.logMemory 1) + a + (a + b) =
      ofK (c1Val S c (.memory k) S.logMemory 1) + b := by
    rw [← add_assoc, add_assoc _ a a, CharTwo.add_self_eq_zero, add_zero]
  rw [← this]
  exact e1

/-- **The constraint vectors' vanishing gives the rows' constraints.** -/
theorem rowConstraints_of (D : Dep) (hs : D.shape ∈ Security.Pi1.shapes) (s : St4) (c : Stk)
    (hfit : CountsFit D.shape s.2)
    (hall : ∀ x < 2 ^ D.shape.constraintVars, ∀ v ∈ cvecOf D s c x, v = 0) :
    RowConstraints D.shape (publicWords s.1) c := by
  have hzero : ∀ mw ∈ constraintsP D.shape c (publicWords s.1), ∀ x < 2 ^ D.shape.constraintVars,
      (mw.1 * mw.2).eval (pointE x) = 0 := fun mw hmw x hx ↦ hall x hx _ (by
    unfold cvecOf
    rw [ite_eq_left_of_eq_true _ _ (eq_true hfit)]
    exact List.mem_map_of_mem hmw)
  have htab := tablesVanish_of hs hzero
  exact ⟨jump_rows hs htab, counters_rows hs htab, copies_rows hs htab, lines_rows hs hzero⟩

/-! ## The Keccak VM's relation on `C1`'s stack -/

section Jump

open Lv42.Arithmetization

theorem jumpRow_size : size JumpRow = 12 := rfl

theorem jump_width_base : (Lv42.Protocol.LeanIsa.baseComponent 4).width = 14 := by decide +kernel

/-- **`JUMP`'s Clean constraints at a row**, from its two residuals (`b + v_cond w`, `v_cond (b + 1)`). -/
theorem jump_constraintsHold_row (row : Fin (Lv42.Protocol.LeanIsa.baseComponent 4).width → K) (data : ProverData K)
    (h1 : row ⟨13, by rw [jump_width_base]; omega⟩ + row ⟨5, by rw [jump_width_base]; omega⟩ *
      row ⟨12, by rw [jump_width_base]; omega⟩ = 0)
    (h2 : row ⟨5, by rw [jump_width_base]; omega⟩ * (row ⟨13, by rw [jump_width_base]; omega⟩ + 1) = 0) :
    (Lv42.Protocol.LeanIsa.baseComponent 4).operations.ConstraintsHold
      (Environment.fromArray (Array.ofFn row) data) := by
  show ((Lv42.Flat.component jumpTable) : Air.Flat.Component K).operations.ConstraintsHold _
  rw [Air.Flat.Component.constraintsHold_iff, Lv42.Flat.rowOperations_component]
  have hget : ∀ (i : ℕ) (hi : i < 14), (Environment.fromArray (Array.ofFn row) data).get i =
      row ⟨i, by rw [jump_width_base]; exact hi⟩ := by
    intro i hi
    show ((Array.ofFn row)[i]?).getD 0 = _
    rw [Array.getElem?_ofFn]
    simp [jump_width_base, hi]
  have hv : (eval (Environment.fromArray (Array.ofFn row) data)
      (varFromOffset JumpRow 0 : Var JumpRow K)).vcond =
        (Environment.fromArray (Array.ofFn row) data).get 5 := by
    rw [eval_varFromOffset_valueFromOffset]
    simp [valueFromOffset, explicit_provable_type, circuit_norm]
  refine (Lv42.Arithmetization.jump_constraints_iff (varFromOffset JumpRow 0)
    (Environment.fromArray (Array.ofFn row) data) (size JumpRow) _ rfl
    ((Environment.fromArray (Array.ofFn row) data).get 12) ((Environment.fromArray (Array.ofFn row) data).get 13)
    (by rw [jumpRow_size]) (by rw [jumpRow_size])).mpr ?_
  rw [hv, hget 5 (by omega), hget 12 (by omega), hget 13 (by omega)]
  exact ⟨h1, h2⟩

end Jump

section Kv

variable (D : Dep) (hp : D.program.Valid) (s : St4) (c : Stk)

/-- **A cell of a table of `C1`'s Keccak VM stack**: `C1`'s value at `rowPosition`. -/
theorem cell_kvStack (j : ℕ) (hj : j + 3 < 9) (x : Fin (2 ^ (instK D hp s).τ ⟨j + 3, hj⟩))
    (i : Fin ((instK D hp s).width ⟨j + 3, hj⟩)) :
    ((instK D hp s).column (stackK D hp s c) ⟨⟨j + 3, hj⟩, i⟩).values.get x =
      c1Val D.shape c (.table j i.val) (D.shape.heights.getD j 0)
        (rowPosition ((sizesK D s).rows ⟨j, by omega⟩) (D.shape.heights.getD j 0) x.val) :=
  (column_kvStack (KeccakVmProofs.progOf D.program hp) (sizesK D s) D.shape c ⟨⟨j + 3, hj⟩, i⟩ x).trans
    (Vector.getElem_ofFn ..)

/-- **`ConstraintsVanish`** from `JUMP`'s two constraints on every row of `C1`. -/
theorem constraintsVanish_of (hR : RowConstraints D.shape (publicWords s.1) c) :
    (instK D hp s).ConstraintsVanish (stackK D hp s c) := by
  intro j C hC x
  rcases j with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | j, hj⟩
  · exact absurd hC List.not_mem_nil
  · exact absurd hC List.not_mem_nil
  · exact absurd hC List.not_mem_nil
  · change C ∈ (Lv42.Protocol.LeanIsa.baseTable 0).constraints at hC
    rw [List.eq_nil_of_length_eq_zero (Lv42.Protocol.LeanIsa.baseTable_constraints_nil 0 (by decide))] at hC
    exact absurd hC List.not_mem_nil
  · change C ∈ (Lv42.Protocol.LeanIsa.baseTable 1).constraints at hC
    rw [List.eq_nil_of_length_eq_zero (Lv42.Protocol.LeanIsa.baseTable_constraints_nil 1 (by decide))] at hC
    exact absurd hC List.not_mem_nil
  · change C ∈ (Lv42.Protocol.LeanIsa.baseTable 2).constraints at hC
    rw [List.eq_nil_of_length_eq_zero (Lv42.Protocol.LeanIsa.baseTable_constraints_nil 2 (by decide))] at hC
    exact absurd hC List.not_mem_nil
  · change C ∈ (Lv42.Protocol.LeanIsa.baseTable 3).constraints at hC
    rw [List.eq_nil_of_length_eq_zero (Lv42.Protocol.LeanIsa.baseTable_constraints_nil 3 (by decide))] at hC
    exact absurd hC List.not_mem_nil
  · have hpos : rowPosition ((sizesK D s).rows ⟨4, by omega⟩) (D.shape.heights.getD 4 0) x.val <
        2 ^ D.shape.heights.getD 4 0 := rowPosition_lt x.isLt
    obtain ⟨h1, h2⟩ := hR.jump _ hpos
    let row : Fin (Lv42.Protocol.LeanIsa.baseComponent 4).width → K := fun i ↦
      c1Val D.shape c (.table 4 i.val) (D.shape.heights.getD 4 0)
        (rowPosition ((sizesK D s).rows ⟨4, by omega⟩) (D.shape.heights.getD 4 0) x.val)
    have hrow : (instK D hp s).row (stackK D hp s c) ⟨4 + 3, hj⟩ x = row := by
      funext i
      exact cell_kvStack D hp s c 4 hj x i
    change C ∈ (Lv42.Protocol.LeanIsa.baseTable 4).constraints at hC
    change C.eval ((instK D hp s).row (stackK D hp s c) ⟨4 + 3, hj⟩ x) = 0
    rw [hrow]
    have hl := List.isEmpty_iff.mp (Lv42.Protocol.LeanIsa.base_lookups 4)
    exact (LeanVM.Protocol.toM3_constraints_iff (Lv42.Protocol.LeanIsa.baseComponent 4)
      Lv42.Arithmetization.channelSep Lv42.Arithmetization.channelDir Lv42.Protocol.LeanIsa.counted hl row
      (fun _ _ ↦ #[])).mpr (jump_constraintsHold_row row _ h1 h2) C hC
  · exact absurd hC List.not_mem_nil
  · have h9 : (instK D hp s).ntab = 9 := rfl
    omega

/-- **`CountsNonzero`** from the counters' inverse `z · Π c = 1` on every row of `C1`. -/
theorem countsNonzero_of (hR : RowConstraints D.shape (publicWords s.1) c) :
    (instK D hp s).CountsNonzero (stackK D hp s c) := by
  intro j i hi x _hx
  rcases j with ⟨_ | _ | _ | j, hj⟩
  · exact absurd hi List.not_mem_nil
  · exact absurd hi List.not_mem_nil
  · exact absurd hi List.not_mem_nil
  · have h9 : (instK D hp s).ntab = 9 := rfl
    have hj6 : j < 6 := by omega
    have hmem : i.val ∈ (tables.getD j default).countColumns := by
      rw [← counts_eq ⟨j, hj6⟩]
      exact List.mem_map_of_mem hi
    rw [cell_kvStack D hp s c j hj x i]
    intro h0
    have hc := hR.counters j hj6 _ (rowPosition_lt (count := (sizesK D s).rows ⟨j, hj6⟩) x.isLt)
    rw [List.prod_eq_zero (List.mem_map.mpr ⟨i.val, hmem, h0⟩), mul_zero] at hc
    exact zero_ne_one hc

theorem publicWords_lane (b : Bytes) (k : Fin 4) :
    (publicWords b).getD k.val 0 = ofK ((KeccakVmProofs.inputOf b).lanes k) := by
  rw [publicWords, getD_map_range _ k.isLt]
  rfl

/-- **`PublicLinesHold`** from the public lines on `C1`. -/
theorem publicLinesHold_of (hs : D.shape ∈ Security.Pi1.shapes) (hR : RowConstraints D.shape (publicWords s.1) c) :
    (instK D hp s).PublicLinesHold (inputK D hp s) (stackK D hp s c) := by
  have h1 : 1 ≤ D.shape.logMemory := (smallShape_of hs).2.2.2.2.2
  have hm : ∀ (k : Fin 4) (x : ℕ) (hx : x < 2 ^ (sizesK D s).logMem),
      ((instK D hp s).column (stackK D hp s c) (_root_.KeccakVm.KeccakIsa.memCol k)).values.get ⟨x, hx⟩ =
        c1Val D.shape c (.memory k.val) D.shape.logMemory x := by
    intro k x hx
    refine (column_kvStack (KeccakVmProofs.progOf D.program hp) (sizesK D s) D.shape c
      (_root_.KeccakVm.KeccakIsa.memCol k) ⟨x, hx⟩).trans ?_
    refine (Vector.getElem_ofFn ..).trans ?_
    show basisValue _ (max D.shape.logMemory 1) x = _
    rw [max_eq_left h1]
    rfl
  intro l hl
  have hls : ((instK D hp s).publicLines (inputK D hp s)).toList =
      [⟨_root_.KeccakVm.KeccakIsa.memCol 0, (inputK D hp s).lanes 0, (inputK D hp s).lanes 2, false,
          (sizesK D s).logMem_pos⟩,
        ⟨_root_.KeccakVm.KeccakIsa.memCol 1, (inputK D hp s).lanes 1, (inputK D hp s).lanes 3, false,
          (sizesK D s).logMem_pos⟩,
        ⟨_root_.KeccakVm.KeccakIsa.memCol 2, 0, 0, false, (sizesK D s).logMem_pos⟩] := rfl
  rw [hls] at hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · obtain ⟨e0, e1⟩ := hR.lines 0 (by norm_num)
    refine ⟨(hm 0 0 _).trans (ofK_injective ?_), (hm 0 1 _).trans (ofK_injective ?_)⟩
    · exact e0.trans (publicWords_lane s.1 0)
    · exact e1.trans (publicWords_lane s.1 2)
  · obtain ⟨e0, e1⟩ := hR.lines 1 (by norm_num)
    refine ⟨(hm 1 0 _).trans (ofK_injective ?_), (hm 1 1 _).trans (ofK_injective ?_)⟩
    · exact e0.trans (publicWords_lane s.1 1)
    · exact e1.trans (publicWords_lane s.1 3)
  · obtain ⟨e0, e1⟩ := hR.lines 2 (by norm_num)
    refine ⟨(hm 2 0 _).trans (ofK_injective ?_), (hm 2 1 _).trans (ofK_injective ?_)⟩
    · exact e0.trans (ofK_zero'.symm)
    · exact e1.trans (ofK_zero'.symm)

end Kv

/-- **`cvec_ok`**: the constraint vectors' vanishing gives the Keccak VM's constraints, counts nonzero and public lines
on `C1`'s stack, and the lanes' copies. -/
theorem cvec_ok (D : Dep) (hp : D.program.Valid) (hs : D.shape ∈ Security.Pi1.shapes) (s : St4) (c : Stk)
    (hall : ∀ x < 2 ^ D.shape.constraintVars, ∀ v ∈ cvecOf D s c x, v = 0) :
    (instK D hp s).ConstraintsVanish (stackK D hp s c) ∧ (instK D hp s).CountsNonzero (stackK D hp s c) ∧
      (instK D hp s).PublicLinesHold (inputK D hp s) (stackK D hp s c) ∧ CopiesK D s c := by
  have hfit : CountsFit D.shape s.2 := by
    by_contra hn
    exact one_ne_zero (hall 0 (Nat.two_pow_pos _) 1 (by simp [cvecOf, hn]))
  have hR := rowConstraints_of D hs s c hfit hall
  exact ⟨constraintsVanish_of D hp s c hR, countsNonzero_of D hp s c hR, publicLinesHold_of D hp s c hs hR,
    hfit, hR.copies⟩

end Pi1.Ids

end

/-- info: 'Pi1.Ids.slotP_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.slotP_eval

/-- info: 'Pi1.Ids.rowConstraints_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.rowConstraints_of

/-- info: 'Pi1.Ids.cvec_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.cvec_ok
