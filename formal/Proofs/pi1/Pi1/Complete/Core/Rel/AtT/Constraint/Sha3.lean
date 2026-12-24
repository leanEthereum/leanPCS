-- New here: `SHA3`'s part of `Q_W` against the verifier's read, at `t` (completeness).
module

public import Pi1.Complete.Core.Rel.AtT.Constraint.Honest
public import Pi1.Complete.Core.Rel.Quot.PartSha3

/-!
# `SHA3`'s part at `t`

The verifier reads `SHA3`'s lane copies at `y = coordinatesAtE t` (`slotAt`, `q_flock`'s slot multilinear); the
prover's numerator has `V(y(x))`, the multilinear of the rows' table at the coordinate polynomials (`cubePoly`,
`Rel.Quot.PartSha3`). At `t`:

* **`coordinatesAtE_getD`**: the verifier's coordinate `l` is `Y_l(t)` (`Yl`);
* **`cubePoly_evalE`**: `V(y(t))` is the rows' multilinear at those coordinates;
* **`mle_rows`**: the rows' multilinear is `Σ_j g_j (q_j(y) + offset_j)`, the multilinear's weights summing to one;
* **`tableNum_eq_sha3Num`**: `SHA3`'s read is its part's numerator (`sha3Num`) at `t`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset Polynomial QuotientSecurity

namespace Pi1.Complete.Core.AtT

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Pi1.Sound.Code Pi1.Complete.Core.Values
open Pi1.Complete.Core.Quot (colP memPoly partNum jumpNum counterNum Yl Ypoly cubePoly rowsTableOf copiesNum sha3Num)

/-! ## The coordinates at `t` -/

theorem iterate_square (x : E) : ∀ m : ℕ, (fun y : E ↦ y * y)^[m] x = x ^ (2 ^ m)
  | 0 => by simp
  | m + 1 => by
    rw [Function.iterate_succ_apply', iterate_square x m, pow_succ, pow_mul]
    ring

/-- The Frobenius list `t, t², t⁴, …` of `count` terms. -/
theorem successorsTakeE_square (x : E) (count : ℕ) :
    successorsTakeE x (fun y ↦ y * y) count = (List.range count).map fun m ↦ x ^ (2 ^ m) := by
  unfold successorsTakeE
  split_ifs with h
  · subst h; rfl
  · rw [foldl_succ_fst (fun y : E ↦ y * y)]
    simp only [Array.toList_append, List.nil_append]
    exact List.map_congr_left fun m _ ↦ iterate_square x m

theorem esum_eq_sum (l : List E) : UniStatement.esum l = l.sum := by
  unfold UniStatement.esum
  rw [List.sum_eq_foldl]

theorem sum_filter_zero (l : List (K × E)) :
    ((l.filter fun p ↦ p.1 ≠ 0).map fun p ↦ ofK p.1 * p.2).sum = (l.map fun p ↦ ofK p.1 * p.2).sum := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    by_cases hp : p.1 = 0
    · rw [List.filter_cons_of_neg (by simp [hp]), ih, List.map_cons, List.sum_cons, hp, Quot.ofK_zero', zero_mul,
        zero_add]
    · rw [List.filter_cons_of_pos (by simp [hp]), List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]

theorem sum_zip_map (row : List K) : ∀ (f : ℕ → E) (n : ℕ),
    ((row.zip ((List.range n).map f)).map fun p ↦ ofK p.1 * p.2).sum =
      ∑ m ∈ range (min row.length n), ofK (row.getD m 0) * f m := by
  induction row with
  | nil => intro f n; simp
  | cons a row ih =>
    intro f n
    rcases n with _ | n
    · simp
    · rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.zip_cons_cons, List.map_cons, List.sum_cons,
        ih (f ∘ Nat.succ) n, List.length_cons, Nat.succ_min_succ, Finset.sum_range_succ']
      simp only [Function.comp_apply, List.getD_cons_succ, List.getD_cons_zero]
      ring

theorem sum_filter_of_zero {α : Type} (P : α → Bool) (f : α → E) (h : ∀ x, P x = false → f x = 0) :
    ∀ (l : List α), ((l.filter P).map f).sum = (l.map f).sum
  | [] => rfl
  | x :: l => by
    by_cases hx : P x = true
    · rw [List.filter_cons_of_pos hx, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        sum_filter_of_zero P f h l]
    · rw [List.filter_cons_of_neg hx, List.map_cons, List.sum_cons, h x (by simpa using hx), zero_add,
        sum_filter_of_zero P f h l]

/-- **The verifier's coordinate `l` at `t`** is `Y_l(t)`. -/
theorem coordinatesAtE_getD (t : E) {r l : ℕ} (hl : l < r) :
    (coordinatesAtE t (coordinateFunctionals r)).getD l 0 = (Yl r l).eval t := by
  have hsize := Pi1.Complete.Core.Quot.size_coordinateFunctionals r
  unfold coordinatesAtE Yl Ypoly
  rw [successorsTakeE_square, List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList,
    Array.getElem?_eq_getElem (by omega), Option.map_some, Option.getD_some, esum_eq_sum,
    sum_filter_of_zero _ _ (fun p hp ↦ by
      obtain ⟨a, x⟩ := p
      simp only [decide_eq_false_iff_not, not_not] at hp
      simp [hp, Quot.ofK_zero'])]
  rw [show (((coordinateFunctionals r)[l]).toList.zip
      ((List.range (coordinateFunctionals r).size).map fun m ↦ t ^ (2 ^ m))).map (fun x ↦ match x with
        | (a, x) => ofK a * x) =
      (((coordinateFunctionals r)[l]).toList.zip
      ((List.range (coordinateFunctionals r).size).map fun m ↦ t ^ (2 ^ m))).map (fun p ↦ ofK p.1 * p.2) from rfl,
    sum_zip_map, Polynomial.eval_finsetSum, Array.length_toList,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, List.getD_eq_getElem?_getD,
    Array.getElem?_toList, Array.getD_eq_getD_getElem?]

/-- **`V(y(t))`**: the rows' multilinear at the coordinates `Y_l(t)`. -/
theorem cubePoly_evalE (r : ℕ) (rows : Array E) (t : E) :
    (cubePoly r rows).eval t = Quot.mleE (fun k ↦ rows.getD k 0) r (fun l ↦ (Yl r l).eval t) := by
  unfold cubePoly Quot.mleE
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  split_ifs
  · rfl
  · rw [Polynomial.eval_add, Polynomial.eval_one]

/-! ## The rows' multilinear -/

/-- **The multilinear's weights sum to one.** -/
theorem sum_weights : ∀ (r : ℕ) (pt : ℕ → E),
    ∑ k ∈ range (2 ^ r), ∏ l ∈ range r, (if k.testBit l then pt l else 1 + pt l) = 1
  | 0, _ => by simp
  | r + 1, pt => by
    have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
    rw [pow_succ, mul_comm (2 ^ r) 2, Values.sum_range_two_mulE]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (sum_weights r (fun l ↦ pt (l + 1)))
    rw [Finset.prod_range_succ', Finset.prod_range_succ']
    have h0 : (2 * i).testBit 0 = false := by simp [Nat.testBit_zero]
    have h1 : (2 * i + 1).testBit 0 = true := by simp [Nat.testBit_zero]
    simp only [Pi1.Stack.testBit_two_mul, Pi1.Stack.testBit_two_mul_add_one, h0, h1, Bool.false_eq_true,
      ↓reduceIte]
    linear_combination (∏ l ∈ range r, if i.testBit l then pt (l + 1) else 1 + pt (l + 1)) * pt 0 * h2

theorem mleE_add (r : ℕ) (pt : ℕ → E) (u v : ℕ → E) :
    Quot.mleE (fun k ↦ u k + v k) r pt = Quot.mleE u r pt + Quot.mleE v r pt := by
  unfold Quot.mleE
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ add_mul _ _ _

theorem mleE_affine (r : ℕ) (pt : ℕ → E) (g c : E) (a : ℕ → E) :
    Quot.mleE (fun k ↦ g * (a k + c)) r pt = g * (Quot.mleE a r pt + c) := by
  unfold Quot.mleE
  have hw := sum_weights r pt
  calc ∑ k ∈ range (2 ^ r), g * (a k + c) * ∏ l ∈ range r, (if k.testBit l then pt l else 1 + pt l)
      = ∑ k ∈ range (2 ^ r), (g * (a k * ∏ l ∈ range r, (if k.testBit l then pt l else 1 + pt l)) +
          g * c * ∏ l ∈ range r, (if k.testBit l then pt l else 1 + pt l)) :=
        Finset.sum_congr rfl fun k _ ↦ by ring
    _ = g * ∑ k ∈ range (2 ^ r), a k * ∏ l ∈ range r, (if k.testBit l then pt l else 1 + pt l) +
          g * c * ∑ k ∈ range (2 ^ r), ∏ l ∈ range r, (if k.testBit l then pt l else 1 + pt l) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = _ := by rw [hw]; ring

/-- **The multilinear of a combination**: `Σ_j g_j (a_j + c_j)` rows give `Σ_j g_j (mle(a_j) + c_j)`. -/
theorem mleE_combination {α : Type} (r : ℕ) (pt : ℕ → E) (g : α → E) (a : α → ℕ → E) (c : α → E) :
    ∀ (l : List α), Quot.mleE (fun k ↦ (l.map fun x ↦ g x * (a x k + c x)).sum) r pt =
      (l.map fun x ↦ g x * (Quot.mleE (a x) r pt + c x)).sum
  | [] => by simp [Quot.mleE]
  | x :: l => by
    simp only [List.map_cons, List.sum_cons]
    rw [mleE_add, mleE_affine, mleE_combination r pt g a c l]

/-- The rows' table is a combination over the copies. -/
theorem rowsTableOf_getD (part : ConstraintPart) (z : Array K) {k : ℕ} (hk : k < 2 ^ part.r) :
    (rowsTableOf part z).getD k 0 = (part.copies.map fun cp ↦ cp.1 *
      (ofK (z.getD ((k <<< qflockRowBits) ||| cp.2.2.1) 0) + ofK (K.ofLane cp.2.2.2))).sum := by
  unfold rowsTableOf
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp only [hk, ↓reduceDIte, Option.getD_some]
  generalize part.copies = cs
  suffices h : ∀ (a : E), cs.foldl (fun acc (x : E × ℕ × ℕ × UInt64) ↦ match x with
      | (g, _, slot, offset) => acc + g * ofK (z.getD ((k <<< qflockRowBits) ||| slot) 0 + K.ofLane offset)) a =
      a + (cs.map fun cp ↦ cp.1 *
        (ofK (z.getD ((k <<< qflockRowBits) ||| cp.2.2.1) 0) + ofK (K.ofLane cp.2.2.2))).sum by
    rw [h, zero_add]
  induction cs with
  | nil => intro a; simp
  | cons x cs ih =>
    intro a
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
    obtain ⟨g, c, slot, offset⟩ := x
    simp only [Quot.ofK_add']
    ring

theorem mleE_congr {r : ℕ} {v v' pt pt' : ℕ → E} (hv : ∀ k < 2 ^ r, v k = v' k) (hpt : ∀ l < r, pt l = pt' l) :
    Quot.mleE v r pt = Quot.mleE v' r pt' := by
  unfold Quot.mleE
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hv k (Finset.mem_range.mp hk)]
  congr 1
  refine Finset.prod_congr rfl fun l hl ↦ ?_
  rw [hpt l (Finset.mem_range.mp hl)]

/-! ## `q_flock`'s slot read -/

/-- **`q_flock`'s slot `j` read at `y`** (`r` coordinates, `q_flock` of `2^(r + 11)` words `z`) is the multilinear
of the slot's words. -/
theorem slotAt_eq (s : StackWords) (z : Array K) (j : ℕ) (y : List E) {r : ℕ}
    (hq : stackK s.1 s.2 .qflock = z) (hz : z.size = 2 ^ (r + qflockRowBits)) (hy : y.length = r) :
    slotAt s j y = Quot.mleE (fun k ↦ ofK (z.getD ((k <<< qflockRowBits) ||| j) 0)) r (fun l ↦ y.getD l 0) := by
  unfold slotAt
  simp only
  rw [hq, hz, Values.log2Ceil_pow, hy,
    show r + qflockRowBits - (r + qflockRowBits - r) = r by omega,
    show r + qflockRowBits - r = qflockRowBits by omega, Values.mleB_eq]
  rw [Array.size_ofFn, Values.log2Ceil_pow, ← hy, List.take_length,
    Values.mleE_eq y _ (by rw [Array.size_map, Array.size_ofFn])]
  unfold Quot.mleE
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k < 2 ^ y.length := Finset.mem_range.mp hk
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_ofFn]
  simp only [hk', ↓reduceDIte, Option.map_some, Option.getD_some]

theorem length_coordinatesAtE (t : E) (fs : Array (Array K)) : (coordinatesAtE t fs).length = fs.size := by
  unfold coordinatesAtE; simp

/-- A lane's offset as the verifier adds it is the prover's constant. -/
theorem offsetE_eq (offset : UInt64) : offsetE offset = ofK (K.ofLane offset) := by
  unfold offsetE
  split_ifs with h
  · rfl
  · rw [not_not] at h; rw [h]; exact Quot.ofK_zero'

/-! ## `SHA3`'s part at `t` -/

theorem partOf_t (shape : Shape) (gamma : E) (table : KeccakVm.Table) (p : E) :
    (partOf shape gamma table p).t = table.opcode := by
  unfold partOf; by_cases h : table.opcode = opJump <;> simp [h]

theorem partOf_r (shape : Shape) (gamma : E) (table : KeccakVm.Table) (p : E) :
    (partOf shape gamma table p).r = shape.heights.getD table.opcode 0 := by
  unfold partOf; by_cases h : table.opcode = opJump <;> simp [h]

theorem foldl_copies_poly (r : ℕ) (cols : Array (Array K)) (t : E) :
    ∀ (l : List (E × ℕ × ℕ × UInt64)) (A : E[X]),
      (l.foldl (fun acc x ↦ acc + C x.1 * colP r cols x.2.1) A).eval t =
        A.eval t + (l.map fun x ↦ x.1 * (colP r cols x.2.1).eval t).sum
  | [], A => by simp
  | x :: l, A => by
    rw [List.foldl_cons, foldl_copies_poly r cols t l, List.map_cons, List.sum_cons, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C]
    ring

/-- **`V(y(t))` is the copies' slot reads**: the rows' multilinear at `Y(t)` is `Σ_j g_j (q_j(y(t)) + offset_j)`. -/
theorem cube_eq_slots (s : StackWords) (part : ConstraintPart) (z : Array K) (t : E) {r : ℕ} (hpr : part.r = r)
    (hq : stackK s.1 s.2 .qflock = z) (hz : z.size = 2 ^ (r + qflockRowBits)) :
    Quot.mleE (fun k ↦ (rowsTableOf part z).getD k 0) r (fun l ↦ (Yl r l).eval t) =
      (part.copies.map fun cp ↦ cp.1 *
        (slotAt s cp.2.2.1 (coordinatesAtE t (coordinateFunctionals r)) + offsetE cp.2.2.2)).sum := by
  have hylen : (coordinatesAtE t (coordinateFunctionals r)).length = r := by
    rw [length_coordinatesAtE, Quot.size_coordinateFunctionals]
  have hv : ∀ k < 2 ^ r, (rowsTableOf part z).getD k 0 = (part.copies.map fun cp ↦ cp.1 *
      (ofK (z.getD ((k <<< qflockRowBits) ||| cp.2.2.1) 0) + ofK (K.ofLane cp.2.2.2))).sum :=
    fun k hk ↦ rowsTableOf_getD part z (by rw [hpr]; exact hk)
  have hpt : ∀ l < r, (Yl r l).eval t = (coordinatesAtE t (coordinateFunctionals r)).getD l 0 :=
    fun l hl ↦ (coordinatesAtE_getD t hl).symm
  rw [mleE_congr hv hpt, mleE_combination]
  refine congrArg List.sum (List.map_congr_left fun cp _ ↦ ?_)
  rw [slotAt_eq s z cp.2.2.1 _ hq hz hylen, offsetE_eq]

/-- **`SHA3`'s read is its part's numerator at `t`** (`sha3Num`): the counters as for any table, the lanes' copies
`Σ_j g_j (lane_j(t) + q_j(y(t)) + offset_j)` as `Σ_j g_j lane_j(t) + V(y(t))`, when the sent counters, the inverse,
the lanes read are the columns' polynomials at `t` and `q_flock`'s words are `z`. -/
theorem tableNum_eq_sha3Num (st : Stacks) (shape : Shape) (gamma t : E) (w : List E) (table : KeccakVm.Table)
    (vpart : TablePart E) (p : E) (cols : Array (Array K)) (inverse z : Array K)
    (htab : KeccakVm.tables.getD table.opcode default = table) (hs : table.opcode = opSha3)
    (hsent : ∀ c ∈ table.countColumns, (vpart.sent.getD c none).getD default =
      (colP (shape.heights.getD table.opcode 0) cols c).eval t)
    (hinv : columnAt (st .c1) (.inverse table.opcode) (w.take (shape.heights.getD table.opcode 0)) =
      (memPoly (shape.heights.getD table.opcode 0) inverse).eval t)
    (hlanes : ∀ cp ∈ (partOf shape gamma table p).copies,
      columnAt (st .c1) (.table table.opcode cp.2.1) (w.take (shape.heights.getD table.opcode 0)) =
        (colP (shape.heights.getD table.opcode 0) cols cp.2.1).eval t)
    (hq : stackK (st .c1).1 (st .c1).2 .qflock = z)
    (hz : z.size = 2 ^ (shape.heights.getD table.opcode 0 + qflockRowBits)) :
    tableNum st shape gamma t w (table, vpart) p = (sha3Num (partOf shape gamma table p) cols inverse z).eval t := by
  have hsj : opSha3 ≠ opJump := by decide
  set r := shape.heights.getD table.opcode 0 with hr
  set y := coordinatesAtE t (coordinateFunctionals r) with hy
  have hylen : y.length = r := by rw [hy, length_coordinatesAtE, Quot.size_coordinateFunctionals]
  have hpt : (partOf shape gamma table p).t = table.opcode := partOf_t shape gamma table p
  have hpr : (partOf shape gamma table p).r = r := partOf_r shape gamma table p
  have hpj : (partOf shape gamma table p).jump = none := by unfold partOf; simp [hs, hsj]
  have hpg : (partOf shape gamma table p).gCounter = p := by unfold partOf; simp [hs, hsj]
  have hpc : (partOf shape gamma table p).copies = copiesFrom gamma table.columns.zipIdx (p * gamma) := by
    unfold partOf; simp [hs, hsj]
  -- The verifier's read.
  have hread : tableNum st shape gamma t w (table, vpart) p =
      p * (table.countColumns.foldl (fun acc c ↦ acc * (vpart.sent.getD c none).getD default) 1 *
        columnAt (st .c1) (.inverse table.opcode) (w.take r) + 1) +
      incs (slotNum st table r w y) (slotNext gamma) table.columns.zipIdx (p * gamma) := by
    have hnj : ¬ table.opcode = opJump := by rw [hs]; exact hsj
    unfold tableNum
    simp only [eq_true hs, eq_false hnj, ↓reduceIte, zero_add]
    rfl
  rw [hread, incs_slotNum, ← hpc, foldl_mul_congr _ _ table.countColumns 1 hsent, hinv]
  -- The prover's numerator.
  unfold sha3Num partNum jumpNum counterNum copiesNum
  rw [hpj, hpg, hpt, htab, hpr]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one, zero_add,
    foldl_mulPoly_eval, foldl_copies_poly, Polynomial.eval_zero, cubePoly_evalE]
  -- `V(y(t))` as the copies' slot reads.
  have hcube := cube_eq_slots (st .c1) (partOf shape gamma table p) z t hpr hq hz
  rw [hcube, ← List.sum_map_add]
  have hl : ∀ cp ∈ (partOf shape gamma table p).copies, cp.1 * (columnAt (st .c1) (.table table.opcode cp.2.1)
      (w.take r) + slotAt (st .c1) cp.2.2.1 y + offsetE cp.2.2.2) =
        cp.1 * (colP r cols cp.2.1).eval t + cp.1 * (slotAt (st .c1) cp.2.2.1 y + offsetE cp.2.2.2) := by
    intro cp hcp
    rw [hlanes cp hcp]
    ring
  rw [List.map_congr_left hl]
  ring

/-! ## The honest constraint relation from the reads -/

/-- **A part's numerator** (`Rel.Quot`'s): `sha3Num` for `SHA3`'s part, `partNum` for the others, on table `t`'s
columns' and counters' inverse's novel coefficients and `q_flock`'s words. -/
noncomputable def numPart (colsOf : ℕ → Array (Array K)) (invOf : ℕ → Array K) (z : Array K) (part : ConstraintPart) :
    E[X] :=
  if part.t = opSha3 then sha3Num part (colsOf part.t) (invOf part.t) z else partNum part (colsOf part.t) (invOf part.t)

/-- **The honest constraint relation holds** from the columns' reads at `t` (the sent values, `JUMP`'s `w`, the
counters' inverses, `SHA3`'s lanes, the memory are the columns' polynomials at `t`, `q_flock`'s words are `z`), each
part's numerator exact at every power (`numPart`), the public part's numerator exact, and the constraint quotient's
value read `Q_W(t)`. -/
theorem constraint_holds_reads (st : Stacks) (trace : Trace) (program : Spec.KeccakVm.Program) (c2 : C2Data)
    (alphas : List E) (beta gamma t : E) (N : ℕ) (hv : trace.shape.validate = true)
    (colsOf : ℕ → Array (Array K)) (invOf : ℕ → Array K) (z : Array K)
    (hsent : ∀ table vpart, (table, vpart) ∈ tables.zip (honestMain trace program c2 alphas beta gamma t).parts →
      ∀ c ∈ readCols table, (vpart.sent.getD c none).getD default =
        (colP (trace.shape.heights.getD table.opcode 0) (colsOf table.opcode) c).eval t)
    (hcol : ∀ table ∈ tables, ∀ c, columnAt (st .c1) (.table table.opcode c)
      ((digitsAt trace.shape t).take (trace.shape.heights.getD table.opcode 0)) =
        (colP (trace.shape.heights.getD table.opcode 0) (colsOf table.opcode) c).eval t)
    (hinv : ∀ table ∈ tables, columnAt (st .c1) (.inverse table.opcode)
      ((digitsAt trace.shape t).take (trace.shape.heights.getD table.opcode 0)) =
        (memPoly (trace.shape.heights.getD table.opcode 0) (invOf table.opcode)).eval t)
    (hq : stackK (st .c1).1 (st .c1).2 .qflock = z)
    (hz : z.size = 2 ^ (trace.shape.heights.getD opSha3 0 + qflockRowBits))
    (quoOf : ConstraintPart → ℕ → E)
    (hexact : ∀ table ∈ tables, ∀ p, numPart colsOf invOf z (partOf trace.shape gamma table p) =
      Membership.Completeness.Novel.nov 0 N (quoOf (partOf trace.shape gamma table p)) *
        digitPoly (trace.shape.heights.getD table.opcode 0))
    (pub : E[X]) (qp : ℕ → E)
    (hpublic : incs (lineNum st trace.shape.logMemory (digitsAt trace.shape t) t) (lineNext gamma)
      (publicLines (publicWords trace.publicInput)) ((constraintParts trace.shape gamma).2.headD 0) = pub.eval t)
    (hpub : pub = Membership.Completeness.Novel.nov 0 N qp * digitPoly 1)
    (hvalue : (honestMain trace program c2 alphas beta gamma t).constraintValue =
      (Membership.Completeness.Novel.nov 0 N fun a ↦
        ((constraintParts trace.shape gamma).1.map fun part ↦ quoOf part a).sum + qp a).eval t) :
    RelationHolds st (honestConstraint trace program c2 alphas beta gamma t) := by
  refine constraint_holds st trace program c2 alphas beta gamma t N hv (numPart colsOf invOf z) quoOf
    (fun table vpart p hx ↦ ?_) hexact pub qp hpublic hpub hvalue
  have htable : table ∈ tables := (List.of_mem_zip hx).1
  have htab : KeccakVm.tables.getD table.opcode default = table := by
    simp only [tables, List.mem_cons, List.mem_nil_iff, or_false] at htable
    rcases htable with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  unfold numPart
  by_cases hs : table.opcode = opSha3
  · simp only [partOf_t]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
    refine tableNum_eq_sha3Num st trace.shape gamma t _ table vpart p _ _ z htab hs
      (fun c hc ↦ hsent table vpart hx c (by simp [readCols, hs, hc, show opSha3 ≠ opJump by decide]))
      (hinv table htable) (fun cp _ ↦ hcol table htable cp.2.1) hq (by rw [hs]; exact hz)
  · simp only [partOf_t]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
    exact tableNum_eq_partNum st trace.shape gamma t _ table vpart p _ _ htab hs (hsent table vpart hx)
      (fun _ ↦ hcol table htable _) (hinv table htable)

end Pi1.Complete.Core.AtT

end

/-- info: 'Pi1.Complete.Core.AtT.tableNum_eq_sha3Num' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.AtT.tableNum_eq_sha3Num

/-- info: 'Pi1.Complete.Core.AtT.constraint_holds_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.AtT.constraint_holds_reads
