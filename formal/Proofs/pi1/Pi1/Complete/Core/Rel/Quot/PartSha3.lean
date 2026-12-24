-- New here: `Q_W`'s part of the `SHA3` table, with its lane copies, is exact (π1's quotients, completeness).
module

public import Pi1.Complete.Core.Rel.Quot.Part
public import Pi1.Complete.Core.Rel.Quot.Coord
public import Pi1.Complete.Core.Rel.Quot.Cube

/-!
# `Q_W`'s part of the `SHA3` table

The lane copies add `Σ_j g_j lane_j + V(y(x))` to the numerator, `V` the multilinear of the rows' table
`Σ_j g_j (q_flock[row, slot_j] + offset_j)` and `y` the coordinates (`cubePoly`). On the domain `y(ω_i)` is `i`'s
bits, so `V(y(ω_i))` is row `i`'s entry and the numerator vanishes when every lane is its `q_flock` word plus its
offset; on a piece's coset `y(ω_(first+i)) = δ + bits(i)` and `shiftedCube` computes `V` there.
**`constraintPartSha3_exact`**.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open Finset Polynomial QuotientSecurity

namespace Pi1.Complete.Core.Quot

open LeanVM.Parameters Spec.Membership Spec.Pi1.Prover
open Membership.Completeness.Novel (nov natDegree_nov_lt)
open Membership.Completeness.Honest (getD_ofFn)

/-- The rows' table of the lane copies' constants (`constraintPartQuotient`'s `rowsTable`). -/
def rowsTableOf (part : ConstraintPart) (z : Array K) : Array E :=
  Array.ofFn (n := 2 ^ part.r) fun i ↦
    part.copies.foldl (fun acc (g, _, slot, offset) ↦
      acc + g * ofK (z.getD ((i.val <<< Spec.Pi1.qflockRowBits) ||| slot) 0 + K.ofLane offset)) 0

/-- `y_l` at `r`'s functionals, a polynomial. -/
noncomputable def Yl (r l : ℕ) : E[X] :=
  Ypoly ((Spec.Pi1.coordinateFunctionals r).getD l #[]) (Spec.Pi1.coordinateFunctionals r).size

/-- **`V(y(x))`**: the multilinear of `rows` at the coordinates, a polynomial. -/
noncomputable def cubePoly (r : ℕ) (rows : Array E) : E[X] :=
  ∑ k ∈ range (2 ^ r), C (rows.getD k 0) * ∏ l ∈ range r, (if k.testBit l then Yl r l else 1 + Yl r l)

theorem cubePoly_eval (r : ℕ) (rows : Array E) (x : K) :
    (cubePoly r rows).eval (ofK x) =
      mleE (fun k ↦ rows.getD k 0) r (fun l ↦ ofK ((coordinatesK x (Spec.Pi1.coordinateFunctionals r)).getD l 0)) := by
  unfold cubePoly mleE
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eval_mul, eval_C, eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  have hY : (Yl r l).eval (ofK x) = ofK ((coordinatesK x (Spec.Pi1.coordinateFunctionals r)).getD l 0) := by
    unfold Yl; rw [Ypoly_eval, coordinatesK_getD]
  split_ifs
  · exact hY
  · rw [eval_add, eval_one, hY]

theorem cubePoly_natDegree (r : ℕ) (rows : Array E) : (cubePoly r rows).natDegree ≤ r * 2 ^ (r - 1) := by
  unfold cubePoly
  refine natDegree_sum_le_of_forall_le _ _ fun k _ ↦ (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  have hY : ∀ l, (Yl r l).natDegree ≤ 2 ^ (r - 1) := fun l ↦ by
    unfold Yl; rw [size_coordinateFunctionals]; exact Ypoly_natDegree _ _
  calc ∑ l ∈ range r, (if k.testBit l then Yl r l else 1 + Yl r l).natDegree
      ≤ ∑ _l ∈ range r, 2 ^ (r - 1) := Finset.sum_le_sum fun l _ ↦ by
        split_ifs
        · exact hY l
        · exact (natDegree_add_le _ _).trans (max_le (by rw [natDegree_one]; positivity) (hY l))
    _ = r * 2 ^ (r - 1) := by simp

/-- `y(ω_i)` is `i`'s bits; `y(ω_(first + i)) = δ + bits(i)`. -/
theorem coords_shift {r first i : ℕ} (hok : coordOK r = true) (hr : r ≤ basisSize) {p : ℕ} (hp : p ≤ r)
    (hdiv : 2 ^ p ∣ first) (hi : i < 2 ^ p) (l : ℕ) (hl : l < r) :
    ofK ((coordinatesK (point (first + i)) (Spec.Pi1.coordinateFunctionals r)).getD l 0) =
      qsh (coordinatesK (point first) (Spec.Pi1.coordinateFunctionals r)) l i := by
  have hir : i < 2 ^ r := lt_of_lt_of_le hi (Nat.pow_le_pow_right (by norm_num) hp)
  rw [point_add_of_dvd hdiv hi, coordinatesK_getD, ycoord_add, ← coordinatesK_getD, ← coordinatesK_getD,
    coords_point hok hr hir hl, ofK_add']
  unfold qsh
  split_ifs <;> simp [ofK_one', ofK_zero', add_comm]

/-- The lane copies' sum, from a zip with their own lanes. -/
theorem foldl_zip_map {β : Type} (f : (E × ℕ × ℕ × UInt64) → β) (val : β → E) :
    ∀ (l : List (E × ℕ × ℕ × UInt64)) (acc : E),
      (l.zip (l.map f)).foldl (fun acc ((g, _), v) ↦ acc + g * val v) acc =
        l.foldl (fun acc x ↦ acc + x.1 * val (f x)) acc
  | [], acc => rfl
  | x :: l, acc => by
    rw [List.map_cons, List.zip_cons_cons, List.foldl_cons, List.foldl_cons, foldl_zip_map f val l]

/-- **The lane copies' numerator**: `Σ_j g_j lane_j + V(y(x))`. -/
noncomputable def copiesNum (part : ConstraintPart) (columns : Array (Array K)) (z : Array K) : E[X] :=
  part.copies.foldl (fun acc x ↦ acc + C x.1 * colP part.r columns x.2.1) 0 + cubePoly part.r (rowsTableOf part z)

/-- **The `SHA3` part's numerator.** -/
noncomputable def sha3Num (part : ConstraintPart) (columns : Array (Array K)) (inverse z : Array K) : E[X] :=
  partNum part columns inverse + copiesNum part columns z

theorem foldl_copies_eval (r : ℕ) (columns : Array (Array K)) (x : K) (vals : ℕ → E)
    (hv : ∀ c, (colP r columns c).eval (ofK x) = vals c) :
    ∀ (l : List (E × ℕ × ℕ × UInt64)) (acc : E[X]),
      (l.foldl (fun acc x ↦ acc + C x.1 * colP r columns x.2.1) acc).eval (ofK x) =
        l.foldl (fun acc y ↦ acc + y.1 * vals y.2.1) (acc.eval (ofK x))
  | [], acc => rfl
  | y :: l, acc => by
    rw [List.foldl_cons, List.foldl_cons, foldl_copies_eval r columns x vals hv l, eval_add, eval_mul, eval_C, hv]

theorem mleE_congr (v : ℕ → E) (n : ℕ) {pt pt' : ℕ → E} (h : ∀ l < n, pt l = pt' l) : mleE v n pt = mleE v n pt' := by
  unfold mleE
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  exact Finset.prod_congr rfl fun l hl ↦ by rw [h l (Finset.mem_range.mp hl)]

theorem rowsTableOf_size (part : ConstraintPart) (z : Array K) : (rowsTableOf part z).size = 2 ^ part.r :=
  Array.size_ofFn

/-- **The cube on a piece's coset** is `V(y(x))`. -/
theorem cube_piece {part : ConstraintPart} {z : Array K} (hok : coordOK part.r = true) (hr : part.r ≤ 32)
    {first p : ℕ} (hp : p ≤ part.r) (hdiv : 2 ^ p ∣ first) {i : ℕ} (hi : i < 2 ^ p) :
    (shiftedCube (rowsTableOf part z) (coordinatesK (pointK first) (Spec.Pi1.coordinateFunctionals part.r)) p).getD
        i 0 = (cubePoly part.r (rowsTableOf part z)).eval (ofK (point (first + i))) := by
  have hr36 : part.r ≤ basisSize := by unfold basisSize; omega
  rw [shiftedCube_getD (rowsTableOf_size part z) hp _ hi, cubePoly_eval]
  apply mleE_congr
  intro l hl
  rw [coords_shift hok hr36 hp hdiv hi l hl]
  rfl

/-- **The cube on the domain**: `V(y(ω_i))` is row `i`'s entry. -/
theorem cube_domain {part : ConstraintPart} {z : Array K} (hok : coordOK part.r = true) (hr : part.r ≤ 32)
    {i : ℕ} (hi : i < 2 ^ part.r) :
    (cubePoly part.r (rowsTableOf part z)).eval (ofK (point i)) = (rowsTableOf part z).getD i 0 := by
  have hr36 : part.r ≤ basisSize := by unfold basisSize; omega
  rw [cubePoly_eval, mleE_congr (pt' := fun l ↦ if i.testBit l then 1 else 0) _ _ (fun l hl ↦ by
    rw [coords_point hok hr36 hi hl]; split_ifs <;> simp [ofK_one', ofK_zero']), mleE_bits _ _ hi]

theorem foldl_copies_eval' (r : ℕ) (columns : Array (Array K)) (x : K) :
    ∀ (l : List (E × ℕ × ℕ × UInt64)) {vals : (E × ℕ × ℕ × UInt64) → E},
      (∀ y ∈ l, vals y = (colP r columns y.2.1).eval (ofK x)) → ∀ (acc : E[X]),
      l.foldl (fun acc y ↦ acc + y.1 * vals y) (acc.eval (ofK x)) =
        (l.foldl (fun acc y ↦ acc + C y.1 * colP r columns y.2.1) acc).eval (ofK x)
  | [], _, _, acc => rfl
  | y :: l, vals, hv, acc => by
    rw [List.foldl_cons, List.foldl_cons, hv y (by simp),
      show acc.eval (ofK x) + y.1 * (colP r columns y.2.1).eval (ofK x) =
        (acc + C y.1 * colP r columns y.2.1).eval (ofK x) by rw [eval_add, eval_mul, eval_C]]
    exact foldl_copies_eval' r columns x l (fun y' hy' ↦ hv y' (by simp [hy'])) _

/-- **The `SHA3` part's pieces** are its numerator's values over `w_r`. -/
theorem partPieceSha3_spec {part : ConstraintPart} {columns : Array (Array K)} {inverse z : Array K}
    (hne : part.copies ≠ []) (hok : coordOK part.r = true) (hr : part.r ≤ 32)
    (hsz : ∀ c ∈ usedCols part, (columns.getD c #[]).size = 2 ^ part.r)
    (hszc : ∀ x ∈ part.copies, (columns.getD x.2.1 #[]).size = 2 ^ part.r) (hinv : inverse.size = 2 ^ part.r)
    {first p : ℕ} (hp : p ≤ part.r) (hdiv : 2 ^ p ∣ first) (hlt : first + 2 ^ p ≤ 2 ^ basisSize) :
    (partPiece part columns inverse z first p).size = 2 ^ p ∧ ∀ i < 2 ^ p,
      (partPiece part columns inverse z first p).getD i 0 =
        (sha3Num part columns inverse z).eval (ofK (point (first + i))) * wInv part.r (first + i) := by
  refine ⟨Array.size_ofFn, fun i hi ↦ ?_⟩
  have hr36 : part.r ≤ basisSize := by unfold basisSize; omega
  have hv : ∀ c, (columns.getD c #[]).size = 2 ^ part.r →
      ofK ((valuesOnK part.r (columns.getD c #[]) first p).getD i 0) =
        (colP part.r columns c).eval (ofK (point (first + i))) := by
    intro c hc
    rw [valuesOnK_getD hr36 _ hc hdiv hlt hi]
    unfold colP
    rw [memPoly_eval]
  have hiv : ofK ((valuesOnK part.r inverse first p).getD i 0) =
      (memPoly part.r inverse).eval (ofK (point (first + i))) := by
    rw [valuesOnK_getD hr36 _ hinv hdiv hlt hi, memPoly_eval]
  have hie : part.copies.isEmpty = false := by
    cases h : part.copies with
    | nil => exact absurd h hne
    | cons _ _ => rfl
  unfold partPiece
  simp only [hie, Bool.false_eq_true, ↓reduceIte]
  rw [getD_ofFn _ hi]
  simp only
  congr 1
  unfold sha3Num
  rw [eval_add]
  congr 1
  · unfold partNum counterNum
    rw [eval_add, eval_mul, eval_C, eval_add, eval_one, List.foldl_map,
      foldl_mul_eval part.r columns (point (first + i))
        (fun c ↦ (valuesOnK part.r (columns.getD c #[]) first p).getD i 0) _
        (fun c hc ↦ (hv c (hsz c (List.mem_append_left _ hc))).symm), ← hiv]
    congr 1
    unfold jumpNum
    rcases hj : part.jump with _ | ⟨g1, g2⟩
    · simp
    · simp only [Option.isSome_some, ↓reduceIte, List.map_cons, List.map_nil, List.getD_cons_zero,
        List.getD_cons_succ]
      have hb := hv (Spec.KeccakVm.colIndex (Spec.KeccakVm.tables.getD part.t default).columns "b")
        (hsz _ (by simp [usedCols, hj]))
      have hc := hv (Spec.KeccakVm.colIndex (Spec.KeccakVm.tables.getD part.t default).columns "v_cond")
        (hsz _ (by simp [usedCols, hj]))
      have hw := hv (Spec.KeccakVm.colIndex (Spec.KeccakVm.tables.getD part.t default).columns "w")
        (hsz _ (by simp [usedCols, hj]))
      rw [eval_add, eval_mul, eval_C, eval_add, eval_mul, eval_mul, eval_C, eval_mul, eval_add, eval_one, ← hb, ← hc,
        ← hw]
  · unfold copiesNum
    rw [eval_add]
    congr 1
    · have hz := foldl_zip_map (fun x ↦ valuesOnK part.r (columns.getD x.2.1 #[]) first p)
        (fun v ↦ ofK (v.getD i 0)) part.copies 0
      refine hz.trans ?_
      have := foldl_copies_eval' part.r columns (point (first + i)) part.copies
        (vals := fun x ↦ ofK ((valuesOnK part.r (columns.getD x.2.1 #[]) first p).getD i 0))
        (fun x hx ↦ hv x.2.1 (hszc x hx)) 0
      rw [eval_zero] at this
      exact this
    · exact cube_piece hok hr hp hdiv hi

theorem copies_foldl_congr_mem {α : Type} (f g : α → E) : ∀ (l : List α), (∀ x ∈ l, f x = g x) → ∀ acc : E,
    l.foldl (fun acc x ↦ acc + f x) acc = l.foldl (fun acc x ↦ acc + g x) acc
  | [], _, acc => rfl
  | x :: l, h, acc => by
    rw [List.foldl_cons, List.foldl_cons, h x (by simp)]
    exact copies_foldl_congr_mem f g l (fun y hy ↦ h y (by simp [hy])) _

theorem foldl_lanes_natDegree (r : ℕ) (columns : Array (Array K)) (n : ℕ) (hn : 2 ^ r - 1 < n) :
    ∀ (l : List (E × ℕ × ℕ × UInt64)) (acc : E[X]), acc.natDegree < n →
      (l.foldl (fun acc x ↦ acc + C x.1 * colP r columns x.2.1) acc).natDegree < n
  | [], acc, h => h
  | x :: l, acc, h => by
    rw [List.foldl_cons]
    refine foldl_lanes_natDegree r columns n hn l _ (natDegree_lt_add h ((natDegree_C_mul_le _ _).trans_lt ?_))
    have := natDegree_nov_lt r (fun j ↦ ofK ((columns.getD x.2.1 #[]).getD j 0))
    unfold colP memPoly
    omega

/-- **`Q_W`'s part of the `SHA3` table is exact**: besides a table's facts, every lane is its `q_flock` word plus its
offset on every row, and the count covers `V(y(x))`'s degree `r 2^(r−1)`. -/
theorem constraintPartSha3_exact (part : ConstraintPart) (cols : Array (Array K)) (invVals z : Array K)
    (hne : part.copies ≠ []) (hok : coordOK part.r = true) (hr : part.r ≤ 32)
    (hc : part.count + 2 ^ part.r ≤ 2 ^ 32)
    (hidx : ∀ c ∈ usedCols part, c < cols.size) (hidxc : ∀ x ∈ part.copies, x.2.1 < cols.size)
    (hdegC : (2 ^ part.r - 1) * (1 + (Spec.KeccakVm.tables.getD part.t default).countColumns.length) <
      part.count + 2 ^ part.r)
    (hdegJ : part.jump.isSome → 2 * (2 ^ part.r - 1) < part.count + 2 ^ part.r)
    (hdegS : part.r * 2 ^ (part.r - 1) < part.count + 2 ^ part.r)
    (hjumpRow : ∀ g1 g2, part.jump = some (g1, g2) → ∀ i < 2 ^ part.r,
      let index := Spec.KeccakVm.colIndex (Spec.KeccakVm.tables.getD part.t default).columns
      let cell := fun c ↦ (cols.getD c #[]).getD i 0
      cell (index "b") + cell (index "v_cond") * cell (index "w") = 0 ∧
        cell (index "v_cond") * (cell (index "b") + 1) = 0)
    (hinvRow : ∀ i < 2 ^ part.r, (Spec.KeccakVm.tables.getD part.t default).countColumns.foldl
      (fun acc c ↦ acc * (cols.getD c #[]).getD i 0) (invVals.getD i 0) = 1)
    (hcopyRow : ∀ i < 2 ^ part.r, ∀ x ∈ part.copies, (cols.getD x.2.1 #[]).getD i 0 =
      z.getD ((i <<< Spec.Pi1.qflockRowBits) ||| x.2.2.1) 0 + K.ofLane x.2.2.2) :
    ∃ q : ℕ → E, (∀ a, part.count ≤ a → q a = 0) ∧
      sha3Num part (cols.map (novelK part.r)) (novelK part.r invVals) z = nov 0 basisSize q * digitPoly part.r ∧
      (constraintPartQuotient part (cols.map (novelK part.r)) (novelK part.r invVals) z).novel =
        Array.ofFn (n := T (prefixSizes part.count (part.r - 2))) (fun a ↦ q a.val) ∧
      (constraintPartQuotient part (cols.map (novelK part.r)) (novelK part.r invVals) z).holds = true ∧
      (constraintPartQuotient part (cols.map (novelK part.r)) (novelK part.r invVals) z).fits = true := by
  have hr36 : part.r ≤ basisSize := by unfold basisSize; omega
  obtain ⟨hdeg0, hvan0, hgetD⟩ := partNum_facts part cols invVals hr hidx hdegC hdegJ hjumpRow hinvRow
  have hgetDc : ∀ x ∈ part.copies, (cols.map (novelK part.r)).getD x.2.1 #[] = novelK part.r (cols.getD x.2.1 #[]) := by
    intro x hx
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem (hidxc x hx)]
    rfl
  have hdeg : (sha3Num part (cols.map (novelK part.r)) (novelK part.r invVals) z).natDegree <
      part.count + 2 ^ part.r := by
    unfold sha3Num copiesNum
    refine natDegree_lt_add hdeg0 (natDegree_lt_add ?_ ((cubePoly_natDegree _ _).trans_lt hdegS))
    exact foldl_lanes_natDegree _ _ _ (by omega) _ _ (by rw [natDegree_zero]; positivity)
  have hvan : ∀ j < 2 ^ part.r,
      (sha3Num part (cols.map (novelK part.r)) (novelK part.r invVals) z).eval (ofK (point j)) = 0 := by
    intro j hj
    unfold sha3Num copiesNum
    rw [eval_add, hvan0 j hj, zero_add, eval_add, cube_domain hok hr hj]
    have hl := foldl_copies_eval' part.r (cols.map (novelK part.r)) (point j) part.copies
      (vals := fun x ↦ ofK ((cols.getD x.2.1 #[]).getD j 0))
      (fun x hx ↦ by unfold colP; rw [hgetDc x hx, memPoly_eval, novelK_eval hr36 _ hj]) 0
    rw [eval_zero] at hl
    rw [← hl, rowsTableOf, getD_ofFn _ hj]
    have hrow : (part.copies.foldl (fun acc x ↦ acc + x.1 * ofK ((cols.getD x.2.1 #[]).getD j 0)) 0) =
        part.copies.foldl (fun acc (x : E × ℕ × ℕ × UInt64) ↦
          acc + x.1 * ofK (z.getD ((j <<< Spec.Pi1.qflockRowBits) ||| x.2.2.1) 0 + K.ofLane x.2.2.2)) 0 :=
      copies_foldl_congr_mem _ _ _ (fun x hx ↦ by rw [hcopyRow j hj x hx]) 0
    rw [hrow]
    exact CharTwo.add_self_eq_zero _
  rw [constraintPartQuotient_eq]
  exact prefixQuotient_exact (r := part.r) (d := part.r)
    (N := sha3Num part (cols.map (novelK part.r)) (novelK part.r invVals) z) hr le_rfl hc hvan hdeg
    (fun first p hp hdiv _ hlt ↦ partPieceSha3_spec hne hok hr
      (fun c hc ↦ by rw [hgetD c hc, novelK_size]) (fun x hx ↦ by rw [hgetDc x hx, novelK_size])
      (novelK_size _ _) hp hdiv hlt)

end Pi1.Complete.Core.Quot

end

/-- info: 'Pi1.Complete.Core.Quot.constraintPartSha3_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.constraintPartSha3_exact

/-- info: 'Pi1.Complete.Core.Quot.partPieceSha3_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.partPieceSha3_spec

/-- info: 'Pi1.Complete.Core.Quot.cube_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.cube_piece

/-- info: 'Pi1.Complete.Core.Quot.cube_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.cube_domain
