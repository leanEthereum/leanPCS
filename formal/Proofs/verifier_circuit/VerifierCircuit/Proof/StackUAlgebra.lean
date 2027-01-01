module

public import VerifierCircuit.Proof.StackUReads
public import VerifierCircuit.Proof.RingSwitchUWindow
public import VerifierCircuit.Proof.BusTableUCells
import Mathlib.Data.List.Forall2
import Batteries.Control.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

/-! # The stock weights of a block and their readings

The weight of a block with an aligned index is the equality weight of its index bits above its size
(`eqEval_aligned`), also when the index splits into a candidate and window bits (`eqAbove_grouped`). Zeros past the
point of a class leave `eqAbove` and the stacked weight of a claim unchanged (`eqAbove_append_zeros`,
`stackPoint_append_zeros`). The folds of the circuit read as `eqEval` (`eqFold_reads`, `stackedWeight_reads`), a one-hot
selection as the value at its entry (`oneHotSelect_value`), a lookup as the value that it finds (`Reads.option`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- A lookup reads as the value that it finds. -/
theorem Reads.option {α : Type} (w : Word → UInt64) (o : Option α) :
    Reads w (liftM o : Build α) (fun a => o = some a) := by
  constructor
  intro s a t run raw
  cases o with
  | none => cases run
  | some b =>
    cases run
    exact ⟨raw, rfl⟩

/-- `mapM` relates each input to its output by the reading of each step. -/
theorem Reads.forall₂ {α β : Type} {w : Word → UInt64} {f : α → Build β} {R : α → β → Prop}
    (xs : List α) (hf : ∀ x ∈ xs, Reads w (f x) (R x)) : Reads w (xs.mapM f) (List.Forall₂ R xs) := by
  induction xs with
  | nil => exact Reads.pure w [] .nil
  | cons x xs ih =>
    rw [List.mapM_cons]
    refine (hf x List.mem_cons_self).bind (Q := fun y out => ∃ ys, out = y :: ys ∧ List.Forall₂ R xs ys)
      (fun y => (ih fun z hz => hf z (List.mem_cons_of_mem _ hz)).map (y :: ·) fun ys h => ⟨ys, rfl, h⟩) ?_
    rintro y _ hy ⟨ys, rfl, h⟩
    exact .cons hy h

/-- The runs of a `mapM` over a vector are the runs of the `mapM` over its list. -/
theorem vectorMapM_map {α β : Type} {n : Nat} (f : α → Build β) (v : Vector α n) (s : Builder) :
    (fun r => (r.1.toList, r.2)) <$> (v.mapM f).run s = (v.toList.mapM f).run s := by
  have eq : Vector.toList <$> v.mapM f = v.toList.mapM f := by
    rw [← show Array.toList <$> (Vector.toArray <$> v.mapM f) = v.toList.mapM f by
      rw [Vector.toArray_mapM, Array.toList_mapM]; rfl, Functor.map_map]
    rfl
  rw [← eq, StateT.run_map]

/-- A run of a `mapM` over a vector is a run of the `mapM` over its list. -/
theorem vectorMapM_run {α β : Type} {n : Nat} {f : α → Build β} (v : Vector α n) {s t : Builder} {out : Vector β n}
    (run : (v.mapM f).run s = some (out, t)) : (v.toList.mapM f).run s = some (out.toList, t) := by
  rw [← vectorMapM_map, run]
  rfl

/-- A `mapM` over a vector relates the inputs and the outputs as lists. -/
theorem Reads.vectorMapM {α β : Type} {n : Nat} {w : Word → UInt64} {f : α → Build β} {P : List β → Prop}
    (v : Vector α n) (h : Reads w (v.toList.mapM f) P) : Reads w (v.mapM f) (fun out => P out.toList) :=
  ⟨fun run raw => h.read (vectorMapM_run v run) raw⟩


open LeanVM.Protocol.Verifier (Placement Layout)

private theorem shiftRight_mod_two (x i : Nat) : (x >>> i) % 2 = if x.testBit i then 1 else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  by_cases h : x / 2 ^ i % 2 = 1
  · simp [h]
  · simp [h]
    omega

/-- The bits of a multiple of `2^s` below `s` are zeros. -/
theorem selectorPoint_low (N s m : Nat) (aligned : 2 ^ s ∣ N) (le : m ≤ s) :
    LeanVM.Protocol.Verifier.selectorPoint N m = List.replicate m 0 := by
  obtain ⟨q, rfl⟩ := aligned
  rw [List.eq_replicate_iff]
  refine ⟨by simp [LeanVM.Protocol.Verifier.selectorPoint], fun x hx => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  obtain ⟨r, rfl⟩ : ∃ r, s = j + 1 + r := ⟨s - j - 1, by have := List.mem_range.mp hj; omega⟩
  rw [show 2 ^ (j + 1 + r) * q = 2 ^ j * (2 * (2 ^ r * q)) by ring, Nat.shiftRight_eq_div_pow,
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), Nat.mul_mod_right]
  rfl

/-- The bits below `k` of `2^k q + W` with `W < 2^k` are those of `W`. -/
private theorem selectorPoint_low_bits (q W k m : Nat) (window : W < 2 ^ k) (le : m ≤ k) :
    LeanVM.Protocol.Verifier.selectorPoint (2 ^ k * q + W) m = LeanVM.Protocol.Verifier.selectorPoint W m := by
  unfold LeanVM.Protocol.Verifier.selectorPoint
  refine List.map_congr_left fun j hj => ?_
  have := List.mem_range.mp hj
  rw [shiftRight_mod_two, shiftRight_mod_two, Nat.testBit_two_pow_mul_add _ window]
  simp only [show j < k by omega, ite_true]

/-- The bits of an index inside the cube of `n` coordinates, read on `n + k` coordinates, end with `k` zeros. -/
private theorem selectorPoint_fits (N n k : Nat) (fits : N < 2 ^ n) :
    LeanVM.Protocol.Verifier.selectorPoint N (n + k) = LeanVM.Protocol.Verifier.selectorPoint N n ++ List.replicate k 0
        := by
  rw [selectorPoint_append, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt fits,
    selectorPoint_low 0 k k (Nat.dvd_zero _) le_rfl]

private theorem selectorPoint_length (N m : Nat) : (LeanVM.Protocol.Verifier.selectorPoint N m).length = m := by
  simp [LeanVM.Protocol.Verifier.selectorPoint]

private theorem eqEval_zero_zero (m : Nat) :
    LeanVM.Protocol.Verifier.eqEval (List.replicate m 0) (List.replicate m 0) = 1 := by
  simpa [LeanVM.Protocol.Verifier.eqEval] using eqEval_zeros [] [] [] [] m rfl

private theorem eqEval_nil (left : List E) : LeanVM.Protocol.Verifier.eqEval left [] = 1 := by
  simp [LeanVM.Protocol.Verifier.eqEval]

/-- `eqEval` reads the right point only as far as the left one. -/
theorem eqEval_take_right (left right : List E) (k : Nat) (le : left.length ≤ k) :
    LeanVM.Protocol.Verifier.eqEval left (right.take k) = LeanVM.Protocol.Verifier.eqEval left right := by
  unfold LeanVM.Protocol.Verifier.eqEval
  rw [List.zipWith_eq_zipWith_take_min, List.zipWith_eq_zipWith_take_min (l₂ := right), List.take_take,
    List.length_take]
  congr 3 <;> omega

/-- `eqEval` reads the left point only as far as the right one. -/
theorem eqEval_take_left (left right : List E) (k : Nat) (le : right.length ≤ k) :
    LeanVM.Protocol.Verifier.eqEval (left.take k) right = LeanVM.Protocol.Verifier.eqEval left right := by
  unfold LeanVM.Protocol.Verifier.eqEval
  rw [List.zipWith_eq_zipWith_take_min, List.zipWith_eq_zipWith_take_min (l₁ := left), List.take_take,
    List.length_take]
  congr 3 <;> omega

/-- The product `Π (1 + N_k + [s ≤ k] x_k)` of a multiple `N` of `2^s` is the equality weight of the bits of `N` from
`s` up and the coordinates of `xs` from `s` up. -/
theorem eqEval_aligned (N s : Nat) (xs : List E) (aligned : 2 ^ s ∣ N) :
    LeanVM.Protocol.Verifier.eqEval (LeanVM.Protocol.Verifier.selectorPoint N xs.length) (List.replicate (min s
                                                                                                           xs.length) 0
                                                                                                               ++
                                                                                                                   xs.drop s) =
      LeanVM.Protocol.Verifier.eqEval (LeanVM.Protocol.Verifier.selectorPoint (N >>> s) (xs.length - s)) (xs.drop s) :=
          by
  rcases le_total s xs.length with le | le
  · have split := selectorPoint_append N s (xs.length - s)
    rw [Nat.add_sub_cancel' le, selectorPoint_low N s s aligned le_rfl] at split
    rw [Nat.min_eq_left le, split, eqEval_append _ _ _ _ (by simp), eqEval_zero_zero, one_mul]
  · rw [Nat.min_eq_right le, List.drop_eq_nil_of_le le, List.append_nil, Nat.sub_eq_zero_of_le le,
      selectorPoint_low N s _ aligned le, eqEval_zero_zero, eqEval_nil]

/-- The weight of a block whose index is `U + W 2^size`, with `W` below `2^width` and `U` a multiple of
`2^(size + width)`, is the equality weight of `W` at the coordinates from the size, times that of `U` above them. -/
theorem eqAbove_grouped (p : Placement) (U W width : Nat) (xs : List E) (window : W < 2 ^ width)
    (aligned : 2 ^ (p.variableCount + width) ∣ U) (index : p.index = U + W * 2 ^ p.variableCount) :
    LeanVM.Protocol.Verifier.eqEval (LeanVM.Protocol.Verifier.selectorPoint W width) ((xs.drop p.variableCount).take
                                                                                       width) *
      LeanVM.Protocol.Verifier.eqEval (LeanVM.Protocol.Verifier.selectorPoint (U >>> (p.variableCount + width))
        (xs.length - (p.variableCount + width))) (xs.drop (p.variableCount + width)) = p.eqAbove xs := by
  obtain ⟨q, rfl⟩ := aligned
  have shifted : p.index >>> p.variableCount = 2 ^ width * q + W := by
    rw [index, Nat.shiftRight_eq_div_pow, show 2 ^ (p.variableCount + width) * q + W * 2 ^ p.variableCount =
      2 ^ p.variableCount * (2 ^ width * q + W) by ring, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  have high : (2 ^ (p.variableCount + width) * q) >>> (p.variableCount + width) = q := by
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  rw [high, Placement.eqAbove, shifted, ← List.drop_drop,
    show xs.length - (p.variableCount + width) = (xs.drop p.variableCount).length - width by simp; omega,
    show xs.length - p.variableCount = (xs.drop p.variableCount).length by simp]
  generalize xs.drop p.variableCount = ys
  rcases le_total width ys.length with le | le
  · have split := selectorPoint_append (2 ^ width * q + W) width (ys.length - width)
    rw [Nat.add_sub_cancel' le, selectorPoint_low_bits q W width width window le_rfl, Nat.shiftRight_eq_div_pow,
      Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt window, Nat.add_zero] at split
    rw [split]
    conv_rhs => rw [← List.take_append_drop width ys]
    rw [eqEval_append _ _ _ _ (by simp [selectorPoint_length]; omega), List.take_append_drop]
  · rw [List.drop_eq_nil_of_le le, Nat.sub_eq_zero_of_le le, List.take_of_length_le le, eqEval_nil, mul_one,
      selectorPoint_low_bits q W width _ window le, ← eqEval_take_left _ ys ys.length le_rfl]
    congr 1
    simp only [LeanVM.Protocol.Verifier.selectorPoint, ← List.map_take, List.take_range, Nat.min_eq_left le]

/-- Zero coordinates past the point leave `eqAbove` unchanged, for an index inside the cube of the point. -/
theorem eqAbove_append_zeros (p : Placement) (y : List E) (k : Nat) (fits : p.index < 2 ^ y.length) :
    p.eqAbove (y ++ List.replicate k 0) = p.eqAbove y := by
  unfold Placement.eqAbove
  rcases le_total p.variableCount y.length with le | le
  · have inside : p.index >>> p.variableCount < 2 ^ (y.length - p.variableCount) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
        Nat.sub_add_cancel le]
      exact fits
    rw [List.drop_append_of_le_length le, List.length_append, List.length_replicate,
      show y.length + k - p.variableCount = (y.length - p.variableCount) + k by omega,
      selectorPoint_fits _ _ _ inside, eqEval_append _ _ _ _ (by simp [selectorPoint_length]),
      eqEval_zero_zero, mul_one]
  · have zero : p.index >>> p.variableCount = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le fits (Nat.pow_le_pow_right (by decide) le))
    rw [zero, List.drop_append, List.drop_eq_nil_of_le le, List.nil_append, List.drop_replicate,
      selectorPoint_low 0 _ _ (Nat.dvd_zero _) le_rfl, Nat.sub_eq_zero_of_le le, List.length_append,
      List.length_replicate, show y.length + k - p.variableCount = k - (p.variableCount - y.length) by omega,
      eqEval_zero_zero]
    rfl

/-- Zero coordinates past the point leave the stacked weight of a claim unchanged, for a placement inside the cube of
the point. -/
theorem stackPoint_append_zeros (p : Placement) (point y : List E) (k : Nat) (hpoint : point.length = p.variableCount)
    (le : p.variableCount ≤ y.length) (fits : p.index < 2 ^ y.length) :
    LeanVM.Protocol.Verifier.eqEval (p.stackPoint point (y.length + k)) (y ++ List.replicate k 0) =
      LeanVM.Protocol.Verifier.eqEval (p.stackPoint point y.length) y := by
  have inside : p.index >>> p.variableCount < 2 ^ (y.length - p.variableCount) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel le]
    exact fits
  unfold Placement.stackPoint
  rw [show y.length + k - p.variableCount = (y.length - p.variableCount) + k by omega,
    selectorPoint_fits _ _ _ inside, ← List.append_assoc,
    eqEval_append _ _ _ _ (by simp [selectorPoint_length, hpoint]; omega), eqEval_zero_zero, mul_one]


private theorem eqEval_prod (left right : List E) :
    LeanVM.Protocol.Verifier.eqEval left right = (List.zipWith (fun x z ↦ 1 + x + z) left right).prod := by
  rw [LeanVM.Protocol.Verifier.eqEval, List.prod_eq_foldl]

/-- Two runs of zeros have the equality weight one, whatever their lengths. -/
theorem eqEval_replicate_zeros (k m : Nat) :
    LeanVM.Protocol.Verifier.eqEval (List.replicate k 0) (List.replicate m 0) = 1 := by
  rw [eqEval_prod, List.zipWith_replicate]
  simp

/-- `eqEval` of two points with a first coordinate each. -/
theorem eqEval_cons_cons (a b : E) (left right : List E) :
    LeanVM.Protocol.Verifier.eqEval (a :: left) (b :: right) = (1 + a + b) * LeanVM.Protocol.Verifier.eqEval left right
        := by
  rw [eqEval_prod, eqEval_prod, List.zipWith_cons_cons, List.prod_cons]

private theorem eq_fold (w : Word → UInt64) (left right : List Val) (c : E) :
    (left.zip right).foldl (fun a t => a * (1 + eval w t.1 + eval w t.2)) c =
      c * LeanVM.Protocol.Verifier.eqEval (left.map (eval w)) (right.map (eval w)) := by
  induction left generalizing right c with
  | nil => simp [LeanVM.Protocol.Verifier.eqEval]
  | cons x left ih =>
    cases right with
    | nil => simp [LeanVM.Protocol.Verifier.eqEval]
    | cons y right =>
      simp only [List.zip_cons_cons, List.foldl_cons, List.map_cons, eqEval_cons_cons, ih]
      ring

private theorem stacked_fold (w : Word → UInt64) (bits point x : List Val) (c : E) :
    ((bits.zip point).zip x).foldl (fun a t => a * (1 + eval w t.1.2 + eval w t.1.1 + eval w t.2)) c =
      c * LeanVM.Protocol.Verifier.eqEval (List.zipWith (· + ·) (point.map (eval w)) (bits.map (eval w))) (x.map (eval
                                                                                                                   w))
                                                                                                                       := by
  induction bits generalizing point x c with
  | nil => simp [LeanVM.Protocol.Verifier.eqEval]
  | cons b bits ih =>
    cases point with
    | nil => simp [LeanVM.Protocol.Verifier.eqEval]
    | cons p point =>
      cases x with
      | nil => simp [LeanVM.Protocol.Verifier.eqEval]
      | cons y x =>
        simp only [List.zip_cons_cons, List.foldl_cons, List.map_cons, List.zipWith_cons_cons, eqEval_cons_cons, ih]
        ring

/-- A fold of the factors `1 + x + y` reads as `eqEval`, cut at the shorter point. -/
theorem eqFold_reads (w : Word → UInt64) (base : BaseWords w) (f : Val → Val × Val → Build Val)
    (hf : ∀ acc x y, f acc (x, y) = do acc.mul (← (← (Val.constant 1).add x).add y)) (left right : List Val) :
    Reads w ((left.zip right).foldlM f (.constant 1))
      (fun v => eval w v = LeanVM.Protocol.Verifier.eqEval (left.map (eval w)) (right.map (eval w))) := by
  refine (Reads.fold w f (eval w) (fun a t => a * (1 + eval w t.1 + eval w t.2)) (fun acc t => ?_) _ _).imp
    fun v hv => by rw [hv, eq_fold, eval_constant, one_mul]
  obtain ⟨x, y⟩ := t
  rw [hf]
  refine Reads.calc (v := eval w) (fun a => eval w acc * (a + eval w y))
    ((Emits.reads (add_emits w base.oneExt (.constant 1) x)).imp fun a h => h.trans (by rw [eval_constant])) fun a => ?_
  refine Reads.calc (v := eval w) (fun b => eval w acc * b) (Emits.reads (add_emits w base.oneExt a y)) fun b => ?_
  exact mul_reads w base.oneExt base.zeroExt acc b

/-- `stackedWeight` reads as `eqEval` of the claim's point plus the index bits against `x`, at equal lengths. -/
theorem stackedWeight_reads (w : Word → UInt64) (base : BaseWords w) (bits point x : List Val) :
    Reads w (stackedWeight bits point x) (fun v => bits.length = point.length ∧ point.length = x.length ∧
      eval w v = LeanVM.Protocol.Verifier.eqEval (List.zipWith (· + ·) (point.map (eval w)) (bits.map (eval w)))
        (x.map (eval w))) := by
  unfold stackedWeight
  refine Reads.guarded _ fun ⟨bitsLength, pointLength⟩ => ?_
  refine (Reads.fold w _ (eval w) (fun a t => a * (1 + eval w t.1.2 + eval w t.1.1 + eval w t.2))
    (fun acc t => ?_) _ _).imp fun v hv => ⟨bitsLength, pointLength, by rw [hv, stacked_fold, eval_constant, one_mul]⟩
  obtain ⟨⟨bit, p⟩, y⟩ := t
  refine Reads.calc (v := eval w) (fun a => eval w acc * (a + eval w bit + eval w y))
    ((Emits.reads (add_emits w base.oneExt (.constant 1) p)).imp fun a h => h.trans (by rw [eval_constant])) fun a => ?_
  refine Reads.calc (v := eval w) (fun b => eval w acc * (b + eval w y))
    (Emits.reads (add_emits w base.oneExt a bit)) fun b => ?_
  refine Reads.calc (v := eval w) (fun c => eval w acc * c) (Emits.reads (add_emits w base.oneExt b y)) fun c => ?_
  exact mul_reads w base.oneExt base.zeroExt acc c

/-- The coordinates of the point above a window read as their products with the window above. -/
theorem aboveMasked_reads (w : Word → UInt64) (base : BaseWords w) (above point : List Val) :
    Reads w (masked above point) (fun m =>
      m.map (eval w) = List.zipWith (· * ·) (above.map (eval w)) (point.map (eval w))) := by
  unfold masked
  refine (Reads.mapList (fun ax : Val × Val => eval w ax.1 * eval w ax.2) (eval w)
    (fun ax => mul_reads w base.oneExt base.zeroExt ax.1 ax.2) (above.zip point)).imp fun m h => ?_
  rw [h, List.zipWith_map, List.map_zip_eq_zipWith]
  rfl

/-- `select` reads as the value at the entry of `v`, for each `v` that the one-hot reads as. -/
theorem oneHotSelect_value (w : Word → UInt64) (base : BaseWords w) (o : OneHot) (values : List Val) :
    Reads w (o.select values) (fun x => values.length = o.entries.length ∧
      ∀ v, OneHotReads w o v → eval w x = eval w (values.getD (v - o.low) default)) := by
  have weighted := select_reads w base o values
  constructor
  intro s x t run raw
  have length : values.length = o.entries.length := by
    unfold OneHot.select at run
    by_contra h
    simp only [h, guard, ite_false, StateT.run_bind, StateT.run_failure] at run
    cases run
  refine ⟨(weighted.read run raw).1, length, fun v ⟨low, below, entries⟩ => ?_⟩
  have one : (o.entries.map (eval w)).sum = 1 := by
    rw [entries, indicator, List.sum_map_ite_eq, List.count_eq_one_of_mem List.nodup_range
      (List.mem_range.mpr (by omega))]
    simp
  rw [(weighted.read run raw).2 one, weighted_indicator w o.entries values (v - o.low) (by rw [entries, length])
    (by omega), List.getElem_eq_getD default]

/-- The coordinates of `xs` from `s` up, zeros below. -/
theorem range_mask (s : Nat) (xs : List E) :
    (List.range xs.length).map (fun k => if s ≤ k then xs.getD k 0 else 0) =
      List.replicate (min s xs.length) 0 ++ xs.drop s := by
  apply List.ext_getElem (by simp; omega)
  intro k hk _
  simp only [List.length_map, List.length_range] at hk
  simp only [List.getElem_map, List.getElem_range, List.getElem_append, List.length_replicate, List.getElem_replicate,
    List.getElem_drop]
  split_ifs with h h'
  · omega
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    congr 1
    omega
  · rfl
  · omega

theorem zipWith_zeros (bits : List E) :
    List.zipWith (· + ·) (List.replicate bits.length 0) bits = bits := by
  induction bits with
  | nil => rfl
  | cons b bits ih => simp [List.replicate_succ, ih]

theorem selectorPoint_take (N m n : Nat) (le : n ≤ m) :
    (LeanVM.Protocol.Verifier.selectorPoint N m).take n = LeanVM.Protocol.Verifier.selectorPoint N n := by
  simp only [LeanVM.Protocol.Verifier.selectorPoint, ← List.map_take, List.take_range, Nat.min_eq_left le]

/-- The coordinates of `xs` times a window above `v` are the coordinates from `v` up, zeros below. -/
theorem zipWith_above (v : Nat) (above xs : List E)
    (values : above = (List.range above.length).map fun k => if v ≤ k then 1 else 0) (fits : xs.length ≤ above.length) :
    List.zipWith (· * ·) above xs = List.replicate (min v xs.length) 0 ++ xs.drop v := by
  rw [← range_mask]
  apply List.ext_getElem (by simp; omega)
  intro k hk _
  simp only [List.length_zipWith] at hk
  rw [List.getElem_zipWith, List.getElem_map, List.getElem_range]
  conv_lhs => rw [List.getElem_of_eq values (by omega : k < above.length)]
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show k < xs.length by omega), Option.getD_some]
  split <;> simp

/-- Outputs related to inputs by an equation map as the inputs. -/
theorem forall₂_map_eq {α β γ : Type} {f : β → γ} {g : α → γ} {xs : List α} {ys : List β}
    (h : List.Forall₂ (fun a b => f b = g a) xs ys) : ys.map f = xs.map g := by
  induction h with
  | nil => rfl
  | cons head _ ih => rw [List.map_cons, List.map_cons, head, ih]

/-- The output at an index of an input. -/
theorem forall₂_lookup {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ {i : Nat} {x : α}, xs[i]? = some x →
      ∃ y, ys[i]? = some y ∧ R x y
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons r _, 0, _, h => ⟨_, rfl, by simp at h; exact h ▸ r⟩
  | _, _, .cons _ rest, i + 1, _, h => forall₂_lookup rest (by simpa using h)

/-- The output at an index of a vector of inputs. -/
theorem forall₂_vector {α β : Type} {n : Nat} {R : α → β → Prop} {v : Vector α n} {u : Vector β n}
    (h : List.Forall₂ R v.toList u.toList) (c : Fin n) : R v[c] u[c] := by
  simpa using h.get (i := c) (by simp) (by simp)

end VerifierCircuit.Proof
