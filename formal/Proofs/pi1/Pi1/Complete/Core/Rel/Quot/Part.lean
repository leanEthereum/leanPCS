-- New here: `Q_W`'s parts of the tables without lane copies are exact (π1's quotients, completeness).
module

public import Pi1.Complete.Core.Rel.Quot.Public

/-!
# `Q_W`'s part of a table without lane copies

`constraintPartQuotient part columns inverse z` divides `N = g_1 (b + v_cond w) + g_2 v_cond (b + 1) + g (z Π c + 1)`
by `w_r` (`JUMP`'s two constraints when the part has them, the counters' product times its inverse column).
**`constraintPart_exact`**: when `JUMP`'s constraints hold on every row and the inverse column is the counters'
product's inverse, nonzero on every row, `N` vanishes on `V_r` and the quotient is exact and fits its count. The
`SHA3` part's lane copies are `Quot.PartSha3`'s.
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

/-- Column `c`'s polynomial over `E` (`0` past the columns). -/
noncomputable def colP (r : ℕ) (columns : Array (Array K)) (c : ℕ) : E[X] := memPoly r (columns.getD c #[])

/-- **`JUMP`'s numerator part**, if the part has it. -/
noncomputable def jumpNum (part : ConstraintPart) (columns : Array (Array K)) : E[X] :=
  let index := Spec.KeccakVm.colIndex (Spec.KeccakVm.tables.getD part.t default).columns
  match part.jump with
  | some (g1, g2) =>
    C g1 * (colP part.r columns (index "b") + colP part.r columns (index "v_cond") * colP part.r columns (index "w")) +
      C g2 * (colP part.r columns (index "v_cond") * (colP part.r columns (index "b") + 1))
  | none => 0

/-- **The counters' numerator part**: `g (z Π c + 1)`. -/
noncomputable def counterNum (part : ConstraintPart) (columns : Array (Array K)) (inverse : Array K) : E[X] :=
  C part.gCounter * ((Spec.KeccakVm.tables.getD part.t default).countColumns.foldl
    (fun acc c ↦ acc * colP part.r columns c) (memPoly part.r inverse) + 1)

/-- **The numerator of a part without lane copies.** -/
noncomputable def partNum (part : ConstraintPart) (columns : Array (Array K)) (inverse : Array K) : E[X] :=
  jumpNum part columns + counterNum part columns inverse

theorem foldl_mul_eval (r : ℕ) (columns : Array (Array K)) (x : K) (vals : ℕ → K) :
    ∀ (l : List ℕ), (∀ c ∈ l, (colP r columns c).eval (ofK x) = ofK (vals c)) → ∀ (acc : E[X]),
      (l.foldl (fun acc c ↦ acc * colP r columns c) acc).eval (ofK x) =
        l.foldl (fun acc c ↦ acc * ofK (vals c)) (acc.eval (ofK x))
  | [], _, acc => rfl
  | c :: l, hv, acc => by
    rw [List.foldl_cons, List.foldl_cons, foldl_mul_eval r columns x vals l (fun c' h' ↦ hv c' (by simp [h'])),
      eval_mul, hv c (by simp)]

theorem foldl_mul_natDegree (r : ℕ) (columns : Array (Array K)) :
    ∀ (l : List ℕ) (acc : E[X]) (d : ℕ), acc.natDegree ≤ d →
      (l.foldl (fun acc c ↦ acc * colP r columns c) acc).natDegree ≤ d + l.length * (2 ^ r - 1)
  | [], acc, d, h => by simpa using h
  | c :: l, acc, d, h => by
    rw [List.foldl_cons]
    have hc : (colP r columns c).natDegree ≤ 2 ^ r - 1 := by
      have := natDegree_nov_lt r (fun j ↦ ofK ((columns.getD c #[]).getD j 0)); unfold colP memPoly; omega
    have := foldl_mul_natDegree r columns l (acc * colP r columns c) (d + (2 ^ r - 1))
      (natDegree_mul_le.trans (by omega))
    rw [List.length_cons]
    calc _ ≤ d + (2 ^ r - 1) + l.length * (2 ^ r - 1) := this
      _ = d + (l.length + 1) * (2 ^ r - 1) := by ring

/-- `constraintPartQuotient`'s piece (its code). -/
def partPiece (part : ConstraintPart) (columns : Array (Array K)) (inverse : Array K) (z : Array K)
    (first p : ℕ) : Array E :=
  let table := Spec.KeccakVm.tables.getD part.t default
  let r := part.r
  let index := Spec.KeccakVm.colIndex table.columns
  let rowsTable : Array E := Array.ofFn (n := 2 ^ r) fun i ↦
    part.copies.foldl (fun acc (g, _, slot, offset) ↦
      acc + g * ofK (z.getD ((i.val <<< Spec.Pi1.qflockRowBits) ||| slot) 0 + K.ofLane offset)) 0
  let functionals := Spec.Pi1.coordinateFunctionals r
  let col := fun c ↦ valuesOnK r (columns.getD c #[]) first p
  let inv := valuesOnK r inverse first p
  let counters := table.countColumns.map col
  let jumpCols := if part.jump.isSome then [index "v_cond", index "w", index "b"].map col else []
  let lanes := part.copies.map fun (_, c, _, _) ↦ col c
  let cube := if part.copies.isEmpty then #[] else shiftedCube rowsTable (coordinatesK (pointK first) functionals) p
  Array.ofFn (n := 2 ^ p) fun i ↦
    let at_ := fun (v : Array K) ↦ ofK (v.getD i.val 0)
    let jumpTerm := match part.jump with
      | some (g1, g2) =>
        let (cond, w, b) := (at_ (jumpCols.getD 0 #[]), at_ (jumpCols.getD 1 #[]), at_ (jumpCols.getD 2 #[]))
        g1 * (b + cond * w) + g2 * (cond * (b + 1))
      | none => 0
    let counter := part.gCounter * (counters.foldl (fun acc v ↦ acc * at_ v) (at_ inv) + 1)
    let copies := (part.copies.zip lanes).foldl (fun acc ((g, _), v) ↦ acc + g * at_ v) 0
    let copies := if part.copies.isEmpty then copies else copies + cube.getD i.val 0
    (jumpTerm + counter + copies) * wInv r (first + i.val)

theorem constraintPartQuotient_eq (part : ConstraintPart) (columns : Array (Array K)) (inverse z : Array K) :
    constraintPartQuotient part columns inverse z =
      prefixQuotient part.r part.count (partPiece part columns inverse z) := rfl

/-- The columns a part without lane copies reads: its counters, and `JUMP`'s three. -/
def usedCols (part : ConstraintPart) : List ℕ :=
  let table := Spec.KeccakVm.tables.getD part.t default
  let index := Spec.KeccakVm.colIndex table.columns
  table.countColumns ++ [index "v_cond", index "w", index "b"]

/-- **The pieces of a part without lane copies** are its numerator's values over `w_r`. -/
theorem partPiece_spec {part : ConstraintPart} {columns : Array (Array K)} {inverse z : Array K}
    (hcopies : part.copies = []) (hr : part.r ≤ 32)
    (hsz : ∀ c ∈ usedCols part, (columns.getD c #[]).size = 2 ^ part.r) (hinv : inverse.size = 2 ^ part.r)
    {first p : ℕ} (hdiv : 2 ^ p ∣ first) (hlt : first + 2 ^ p ≤ 2 ^ basisSize) :
    (partPiece part columns inverse z first p).size = 2 ^ p ∧ ∀ i < 2 ^ p,
      (partPiece part columns inverse z first p).getD i 0 =
        (partNum part columns inverse).eval (ofK (point (first + i))) * wInv part.r (first + i) := by
  refine ⟨Array.size_ofFn, fun i hi ↦ ?_⟩
  have hr36 : part.r ≤ basisSize := by unfold basisSize; omega
  have hv : ∀ c ∈ usedCols part, ofK ((valuesOnK part.r (columns.getD c #[]) first p).getD i 0) =
      (colP part.r columns c).eval (ofK (point (first + i))) := by
    intro c hc
    rw [valuesOnK_getD hr36 _ (hsz c hc) hdiv hlt hi]
    unfold colP
    rw [memPoly_eval]
  have hiv : ofK ((valuesOnK part.r inverse first p).getD i 0) =
      (memPoly part.r inverse).eval (ofK (point (first + i))) := by
    rw [valuesOnK_getD hr36 _ hinv hdiv hlt hi, memPoly_eval]
  unfold partPiece
  simp only [hcopies, List.map_nil, List.zip_nil_right, List.foldl_nil, List.isEmpty_nil, ↓reduceIte, add_zero]
  rw [getD_ofFn _ hi]
  simp only
  congr 1
  unfold partNum counterNum
  rw [eval_add, eval_mul, eval_C, eval_add, eval_one, List.foldl_map,
    foldl_mul_eval part.r columns (point (first + i))
      (fun c ↦ (valuesOnK part.r (columns.getD c #[]) first p).getD i 0) _
      (fun c hc ↦ (hv c (List.mem_append_left _ hc)).symm), ← hiv]
  congr 1
  unfold jumpNum
  rcases hj : part.jump with _ | ⟨g1, g2⟩
  · simp
  · simp only [Option.isSome_some, ↓reduceIte, List.map_cons, List.map_nil, List.getD_cons_zero,
      List.getD_cons_succ]
    have hb := hv (Spec.KeccakVm.colIndex (Spec.KeccakVm.tables.getD part.t default).columns "b")
      (by simp [usedCols])
    have hc := hv (Spec.KeccakVm.colIndex (Spec.KeccakVm.tables.getD part.t default).columns "v_cond")
      (by simp [usedCols])
    have hw := hv (Spec.KeccakVm.colIndex (Spec.KeccakVm.tables.getD part.t default).columns "w")
      (by simp [usedCols])
    rw [eval_add, eval_mul, eval_C, eval_add, eval_mul, eval_mul, eval_C, eval_mul, eval_add, eval_one, ← hb, ← hc,
      ← hw]

end Pi1.Complete.Core.Quot

end
