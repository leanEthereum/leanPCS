-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. The normal form of polynomials and its readings of Clean's
-- expressions and interactions are `b928045d:formal/legacy/UniStatement/UniStatement/FormPoly.lean` and
-- `b928045d:formal/legacy/UniSound/UniSound/Ids/LvRealize.lean`'s, read here against `Spec.KeccakVm`'s forms.
module

public import KeccakVmProofs.KeccakVm.Instance
public import Spec.KeccakVm.Tables
import CompPoly.Multivariate.Eval

/-!
# The Spec's tables are the instance's

`Spec.KeccakVm.tables` (`crates/leanvm/statement/src/layout.rs`, `tables()`) gives each of the six instruction tables
its columns, its bus flushes as forms (`Form`: monomials with coefficients in `E`, evaluated by `Form.evaluate`) and its
constraints. The relation the proofs state (`KeccakVm.keccakIsaInstance`) builds the same tables from Clean's components
(`Lv42.Protocol.LeanIsa.baseTable`, the five tables leanVM `42422001` has) and from the `SHA3` table's expressions
(`KeccakVm.Sha3Table`). On every row of `K` values, for every table, in order:

* `flushes_eq`: the forms of each side are the instance's flushes of that side;
* `constraints_eq`: the constraints are the instance's (`JUMP`'s two, none elsewhere);
* `countColumns_eq`, `width_eq`: the count columns and the widths are the instance's.

The proof reads both sides as polynomials in a normal form (`SP`, `spNorm`: monomials sorted and merged, zero
coefficients dropped), which keeps the value (`spEval_spNorm`); the two lists of normal forms are equal by
`decide +kernel` (`sides_eq_push`, `sides_eq_pull`). A form's coefficients are in `K` (`coeffs_inK`), so on a row of
`K` it takes the value of its `K` polynomial (`evaluate_eq`).
-/

@[expose] public section

namespace KeccakVmProofs.Tables

open LeanVM.Parameters hiding Opcode minLogMem maxLogMem maxLogBytecode
open LeanVM.Protocol Lv42.Protocol Lv42.Protocol.LeanIsa CPoly

/-! ## Polynomials in a normal form -/

/-- A polynomial in the row's variables: monomials (lists of variables) with `K` coefficients. -/
abbrev SP := List (List ℕ × K)

/-- A monomial's value at a row. -/
def monoVal (r : ℕ → K) (m : List ℕ) : K := (m.map r).prod

/-- A polynomial's value at a row. -/
def spEval (r : ℕ → K) (p : SP) : K := (p.map fun mc ↦ mc.2 * monoVal r mc.1).sum

@[simp] theorem spEval_nil (r : ℕ → K) : spEval r [] = 0 := rfl

@[simp] theorem spEval_cons (r : ℕ → K) (a : List ℕ × K) (p : SP) :
    spEval r (a :: p) = a.2 * monoVal r a.1 + spEval r p := by
  simp [spEval]

theorem spEval_append (r : ℕ → K) (p q : SP) : spEval r (p ++ q) = spEval r p + spEval r q := by
  simp [spEval]

theorem monoVal_append (r : ℕ → K) (a b : List ℕ) : monoVal r (a ++ b) = monoVal r a * monoVal r b := by
  simp [monoVal]

/-- Insert a variable into a sorted monomial. -/
def insertVar (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b :: m => if a ≤ b then a :: b :: m else b :: insertVar a m

/-- A monomial's variables, sorted (an insertion sort of this module's, which the kernel reduces). -/
def sortMono : List ℕ → List ℕ
  | [] => []
  | a :: m => insertVar a (sortMono m)

theorem monoVal_insertVar (r : ℕ → K) (a : ℕ) : ∀ m, monoVal r (insertVar a m) = r a * monoVal r m
  | [] => by simp [insertVar, monoVal]
  | b :: m => by
    unfold insertVar
    split_ifs
    · rfl
    · simp only [monoVal, List.map_cons, List.prod_cons] at *
      rw [show (List.map r (insertVar a m)).prod = monoVal r (insertVar a m) from rfl, monoVal_insertVar r a m,
        monoVal]
      ring

theorem monoVal_sortMono (r : ℕ → K) : ∀ m, monoVal r (sortMono m) = monoVal r m
  | [] => rfl
  | a :: m => by
    rw [sortMono, monoVal_insertVar, monoVal_sortMono r m]
    simp [monoVal]

/-- Add `c · m` to a polynomial sorted by `monomialLt`, merging a monomial it has. -/
def spIns (m : List ℕ) (c : K) : SP → SP
  | [] => [(m, c)]
  | (k, v) :: rest =>
    if k = m then (k, v + c) :: rest
    else if Spec.KeccakVm.monomialLt m k then (m, c) :: (k, v) :: rest
    else (k, v) :: spIns m c rest

theorem spEval_spIns (r : ℕ → K) (m : List ℕ) (c : K) (p : SP) :
    spEval r (spIns m c p) = c * monoVal r m + spEval r p := by
  induction p with
  | nil => simp [spIns]
  | cons a p ih =>
    obtain ⟨k, v⟩ := a
    simp only [spIns]
    split_ifs with h1 h2
    · subst h1
      simp only [spEval_cons]
      ring
    · simp only [spEval_cons]
    · simp only [spEval_cons, ih]
      ring

/-- **The normal form**: monomials sorted and merged, zero coefficients dropped. -/
def spNorm (p : SP) : SP :=
  (p.foldr (fun mc acc ↦ spIns (sortMono mc.1) mc.2 acc) []).filter fun mc ↦ decide (mc.2 ≠ 0)

theorem spEval_foldr (r : ℕ → K) (p : SP) :
    spEval r (p.foldr (fun mc acc ↦ spIns (sortMono mc.1) mc.2 acc) []) = spEval r p := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [List.foldr_cons, spEval_spIns, ih, monoVal_sortMono, spEval_cons]

theorem spEval_filter (r : ℕ → K) (p : SP) :
    spEval r (p.filter fun mc ↦ decide (mc.2 ≠ 0)) = spEval r p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    by_cases h : a.2 = 0
    · rw [List.filter_cons_of_neg (by simp [h]), ih, spEval_cons, h, zero_mul, zero_add]
    · rw [List.filter_cons_of_pos (by simp [h]), spEval_cons, spEval_cons, ih]

/-- **The normal form keeps the value.** -/
theorem spEval_spNorm (r : ℕ → K) (p : SP) : spEval r (spNorm p) = spEval r p := by
  rw [spNorm, spEval_filter, spEval_foldr]

/-- The product of two polynomials. -/
def spMul (p q : SP) : SP := p.flatMap fun a ↦ q.map fun b ↦ (a.1 ++ b.1, a.2 * b.2)

theorem spEval_map_mul (r : ℕ → K) (a : List ℕ × K) (q : SP) :
    spEval r (q.map fun b ↦ (a.1 ++ b.1, a.2 * b.2)) = a.2 * monoVal r a.1 * spEval r q := by
  induction q with
  | nil => simp
  | cons b q ih =>
    rw [List.map_cons, spEval_cons, spEval_cons, ih, monoVal_append]
    ring

theorem spEval_spMul (r : ℕ → K) (p q : SP) : spEval r (spMul p q) = spEval r p * spEval r q := by
  induction p with
  | nil => simp [spMul]
  | cons a p ih =>
    rw [spMul, List.flatMap_cons, spEval_append, spEval_map_mul, ← spMul, ih, spEval_cons]
    ring

/-- Sixteen polynomials' values at a row. -/
def tupleOfSP (R : ℕ → K) (l : List SP) : Vector K 16 := Vector.ofFn fun s ↦ spEval R (l.getD s.val [])

theorem getD_map_range (g : ℕ → SP) (s : ℕ) (hs : s < 16) :
    (((List.range 16).map g).map spNorm).getD s [] = spNorm (g s) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hs]), Option.getD_some]
  simp

/-! ## Clean's expressions and interactions -/

/-- A Clean expression on a row of `n` cells as a polynomial (a variable past the row is `0`, as Clean reads a missing
cell). -/
def exprSP (n : ℕ) : Expression K → SP
  | .var v => if v.index < n then [([v.index], 1)] else []
  | .const c => [([], c)]
  | .add x y => exprSP n x ++ exprSP n y
  | .mul x y => spMul (exprSP n x) (exprSP n y)

/-- **An expression's value on a row is its polynomial's.** -/
theorem eval_exprSP (n : ℕ) (R : ℕ → K) (data : ProverData K) (e : Expression K) :
    e.eval (Environment.fromArray (Array.ofFn fun i : Fin n ↦ R i.val) data) = spEval R (exprSP n e) := by
  induction e with
  | var v =>
    simp only [Expression.eval, exprSP]
    split_ifs with h
    · simp [h, monoVal]
    · simp [h]
  | const c => simp [Expression.eval, exprSP, monoVal]
  | add x y hx hy => simp only [Expression.eval, exprSP, spEval_append, hx, hy]
  | mul x y hx hy => simp only [Expression.eval, exprSP, spEval_spMul, hx, hy]

/-- No prover data (a flush's polynomials read none). -/
def noData : ProverData K := fun _ _ ↦ #[]

/-- An expression's polynomial on a row of `n` cells is its normal form's value. -/
theorem toCMvPolynomial_eval (n : ℕ) (R : ℕ → K) (e : Expression K) :
    (e.toCMvPolynomial n).eval (fun i : Fin n ↦ R i.val) = spEval R (spNorm (exprSP n e)) := by
  rw [Expression.eval_toCMvPolynomial _ noData, eval_exprSP, spEval_spNorm]

/-- An interaction of a Clean component as sixteen polynomials: its separator, its message, zeros. -/
def aiSP (n : ℕ) (ai : AbstractInteraction K) : List SP :=
  (List.range 16).map fun k ↦
    if k = 0 then [([], Lv42.Arithmetization.channelSep ai.channel)]
    else match ai.msg.toArray[k - 1]? with
      | some e => exprSP n e
      | none => []

/-- **A flush's polynomials evaluate to its normal forms' values.** -/
theorem flushPolys_eval_eq (n : ℕ) (ai : AbstractInteraction K) (R : ℕ → K) :
    (flushPolys Lv42.Arithmetization.channelSep n ai).map (·.eval fun i : Fin n ↦ R i.val) =
      tupleOfSP R ((aiSP n ai).map spNorm) := by
  apply Vector.ext
  intro k hk
  simp only [flushPolys, Vector.getElem_map, Vector.getElem_ofFn, tupleOfSP, aiSP]
  rw [getD_map_range _ k hk, spEval_spNorm]
  split_ifs with h0
  · simp [CMvPolynomial.eval_C, monoVal]
  · cases hm : ai.msg.toArray[k - 1]? with
    | none => simp [CMvPolynomial.eval_zero]
    | some e =>
      simp only [Option.map_some, Option.getD_some]
      rw [Expression.eval_toCMvPolynomial _ noData, eval_exprSP]

/-- A list of the `SHA3` table's expressions as sixteen polynomials, zeros past its end. -/
def exprTupSP (l : List (Expression K)) : List SP :=
  (List.range 16).map fun j ↦ exprSP KeccakVm.Sha3Table.width (l.getD j (KeccakVm.Sha3Table.k 0))

/-- A `SHA3` flush's tuple at a row is its normal forms' values. -/
theorem sha3Tuple_eval_eq (l : List (Expression K)) (R : ℕ → K) :
    (KeccakVm.Sha3Table.tuple l).map (·.eval fun i : Fin KeccakVm.Sha3Table.width ↦ R i.val) =
      tupleOfSP R ((exprTupSP l).map spNorm) := by
  apply Vector.ext
  intro j hj
  simp only [KeccakVm.Sha3Table.tuple, Vector.getElem_map, Vector.getElem_ofFn, tupleOfSP, exprTupSP]
  rw [getD_map_range _ j hj, spEval_spNorm, Expression.eval_toCMvPolynomial _ noData, eval_exprSP]

/-! ## The Spec's forms -/

/-- A form on a row of `n` cells as a polynomial: its coefficients' `K` limb; a monomial reading a cell past the row
is `0`, as `Form.evaluate` reads it. -/
def formSP (n : ℕ) (f : Spec.KeccakVm.Form) : SP :=
  f.terms.map fun mc ↦ (mc.1, if mc.1.all (· < n) then mc.2.c0 else 0)

/-- A row of `n` cells of `K`, as `Form.evaluate` reads a row. -/
def rowE (n : ℕ) (R : ℕ → K) : List E := (List.range n).map fun i ↦ ofK (R i)

/-- Every coefficient of a form is in `K`. -/
def CoeffsInK (f : Spec.KeccakVm.Form) : Prop := ∀ mc ∈ f.terms, mc.2.c1 = 0 ∧ mc.2.c2 = 0

instance (f : Spec.KeccakVm.Form) : Decidable (CoeffsInK f) := by unfold CoeffsInK; infer_instance

theorem getD_rowE (n : ℕ) (R : ℕ → K) (i : ℕ) : (rowE n R).getD i 0 = if i < n then ofK (R i) else 0 := by
  unfold rowE
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]

theorem getElem?_rowE (n : ℕ) (R : ℕ → K) (i : ℕ) :
    (rowE n R)[i]? = if i < n then some (ofK (R i)) else none := by
  unfold rowE
  split_ifs with h
  · simp [h]
  · simp [h]

theorem foldl_mul_eq (r : ℕ → E) : ∀ (m : List ℕ) (c : E), m.foldl (fun x i ↦ x * r i) c = c * (m.map r).prod
  | [], c => by simp
  | i :: m, c => by rw [List.foldl_cons, foldl_mul_eq r m, List.map_cons, List.prod_cons, mul_assoc]

theorem prod_ofK (R : ℕ → K) : ∀ m : List ℕ, (m.map fun i ↦ ofK (R i)).prod = ofK (monoVal R m)
  | [] => by simp [monoVal]
  | i :: m => by rw [List.map_cons, List.prod_cons, prod_ofK R m, ← ofK_mul]; simp [monoVal]

theorem eq_ofK {c : E} (h1 : c.c1 = 0) (h2 : c.c2 = 0) : c = ofK c.c0 := by
  obtain ⟨c0, c1, c2⟩ := c
  simp only at h1 h2
  subst h1 h2
  rfl

/-- One term of a form on a row of `K`. -/
theorem term_eq (n : ℕ) (R : ℕ → K) (m : List ℕ) {c : E} (h1 : c.c1 = 0) (h2 : c.c2 = 0) :
    m.foldl (fun x i ↦ x * (rowE n R).getD i 0) c =
      ofK ((if m.all (· < n) then c.c0 else 0) * monoVal R m) := by
  rw [foldl_mul_eq]
  split_ifs with h
  · have hm : (m.map fun i ↦ (rowE n R).getD i 0) = m.map fun i ↦ ofK (R i) := by
      refine List.map_congr_left fun i hi ↦ ?_
      have : i < n := by simpa using List.all_eq_true.mp h i hi
      simp only [getD_rowE, this, ↓reduceIte]
    rw [hm, prod_ofK, ofK_mul, ← eq_ofK h1 h2]
  · obtain ⟨i, hi, hn⟩ : ∃ i ∈ m, ¬i < n := by simpa using h
    have : (m.map fun i ↦ (rowE n R).getD i 0).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨i, hi, by simp only [getD_rowE, hn, ↓reduceIte]⟩)
    rw [this, mul_zero, zero_mul, ofK_zero]

theorem foldl_terms_eq (n : ℕ) (R : ℕ → K) :
    ∀ (ts : List (List ℕ × E)) (a : E), (∀ mc ∈ ts, mc.2.c1 = 0 ∧ mc.2.c2 = 0) →
      ts.foldl (fun acc (mc : List ℕ × E) ↦ acc + mc.1.foldl (fun x i ↦ x * (rowE n R).getD i 0) mc.2) a =
        a + ofK (spEval R (ts.map fun mc ↦ (mc.1, if mc.1.all (· < n) then mc.2.c0 else 0)))
  | [], a, _ => by simp
  | ⟨m, c⟩ :: ts, a, h => by
    have hc := h ⟨m, c⟩ List.mem_cons_self
    rw [List.foldl_cons, foldl_terms_eq n R ts _ fun mc hmc ↦ h mc (List.mem_cons_of_mem _ hmc),
      term_eq n R m hc.1 hc.2, List.map_cons, spEval_cons, ofK_add, add_assoc]

/-- **A form on a row of `K` is its polynomial's value**, when its coefficients are in `K`. -/
theorem evaluate_eq (n : ℕ) (R : ℕ → K) (f : Spec.KeccakVm.Form) (h : CoeffsInK f) :
    f.evaluate (rowE n R) = ofK (spEval R (formSP n f)) := by
  rw [Spec.KeccakVm.Form.evaluate, formSP]
  have := foldl_terms_eq n R f.terms 0 h
  rw [zero_add] at this
  rw [← this]

/-- A tuple of forms as sixteen polynomials, the missing ones zero. -/
def tupSP (n : ℕ) (tup : List Spec.KeccakVm.Form) : List SP :=
  (List.range 16).map fun s ↦ formSP n (tup.getD s default)

/-- **A tuple of forms on a row of `K`** is its normal forms' values. -/
theorem tuple_evaluate (n : ℕ) (R : ℕ → K) (tup : List Spec.KeccakVm.Form) (h : ∀ f ∈ tup, CoeffsInK f) :
    (Vector.ofFn fun s : Fin 16 ↦ (tup.getD s default).evaluate (rowE n R)) =
      (tupleOfSP R ((tupSP n tup).map spNorm)).map ofK := by
  apply Vector.ext
  intro s hs
  simp only [Vector.getElem_ofFn, Vector.getElem_map, tupleOfSP, tupSP]
  rw [getD_map_range _ s hs, spEval_spNorm, evaluate_eq]
  rw [List.getD_eq_getElem?_getD]
  cases ht : tup[s]? with
  | none => intro mc hmc; cases hmc
  | some f => exact h f (List.mem_of_getElem? ht)

/-! ## The six tables -/

/-- Table `j` of the Spec (`XOR`, `MUL`, `SET`, `DEREF`, `JUMP`, `SHA3`). -/
def specTable (j : ℕ) : Spec.KeccakVm.Table := Spec.KeccakVm.tables.getD j default

/-- The forms of one side of table `j`. -/
def sideForms (j : ℕ) (side : Side) : List (List Spec.KeccakVm.Form) :=
  if side = .push then (specTable j).flushes.push else (specTable j).flushes.pull

/-- The Spec's forms of one side of table `j`, as normal forms. -/
def specSide (j : ℕ) (side : Side) : List (List SP) :=
  ((sideForms j side).map (tupSP (specTable j).width)).map (·.map spNorm)

/-- Shared opcode table `j`'s interactions of one side. -/
def baseInteractions (j : Fin 5) (side : Side) : List (AbstractInteraction K) :=
  (baseComponent j).rowOperations.interactions.filter fun ai ↦
    decide (Lv42.Arithmetization.channelDir ai.channel =
      if side = .push then Lv42.Arithmetization.Direction.push else .pull)

/-- The instance's flushes of one side of table `j`, as normal forms. -/
def instSide (j : Fin 6) (side : Side) : List (List SP) :=
  if h : j.val < 5 then
    ((baseInteractions ⟨j, h⟩ side).map (aiSP (baseComponent ⟨j, h⟩).width)).map (·.map spNorm)
  else ((KeccakVm.Sha3Table.flushExprs.filter fun f ↦ decide (f.1 = side)).map fun f ↦ exprTupSP f.2).map
    (·.map spNorm)

/-! ### The `SHA3` table's column names

`SHA3_COLUMNS` and the names the `SHA3` flushes look up are built with `toString` of numbers, which the kernel does not
evaluate; their characters it does (`Nat.toDigits`). `colIndex_eq_toList` looks names up by their characters. -/

theorem toString_string (s : String) : toString s = s := rfl

theorem toString_nat (n : ℕ) : toString n = n.repr := rfl

/-- Looking a name up is looking its characters up. -/
theorem colIndex_eq_toList (cols : List String) (s : String) :
    Spec.KeccakVm.colIndex cols s = (cols.map String.toList).idxOf s.toList := by
  unfold Spec.KeccakVm.colIndex
  induction cols with
  | nil => simp
  | cons c cols ih => simp [List.idxOf_cons, ih, String.toList_inj]

theorem colIndex_eq_fun (cols : List String) :
    Spec.KeccakVm.colIndex cols = fun s ↦ (cols.map String.toList).idxOf s.toList :=
  funext (colIndex_eq_toList cols)

/-- A decimal digit's character, `'0' + n`. -/
def digit (n : ℕ) : Char := Char.ofNat (48 + n)

theorem digitChar_eq {n : ℕ} (h : n < 10) : n.digitChar = digit n := by
  rw [← Char.ofNat_toNat n.digitChar, Nat.toNat_digitChar_of_lt_ten h]
  rfl

/-- The decimal digits of `n`, most significant first, with `fuel` steps. -/
def digitsFuel : ℕ → ℕ → List Char
  | 0, n => [digit n]
  | f + 1, n => if n < 10 then [digit n] else digitsFuel f (n / 10) ++ [digit (n % 10)]

theorem toDigits_eq_digitsFuel : ∀ f n, n < f → Nat.toDigits 10 n = digitsFuel f n
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | f + 1, n, h => by
    rw [Nat.toDigits_eq_ite (by norm_num), digitsFuel]
    split_ifs with hn
    · rw [digitChar_eq hn]
    · rw [toDigits_eq_digitsFuel f (n / 10) (by omega), digitChar_eq (Nat.mod_lt _ (by norm_num))]

/-- `Nat.toDigits 10`, by a recursion the kernel evaluates. -/
def digits10 (n : ℕ) : List Char := digitsFuel (n + 1) n

theorem toDigits_ten (n : ℕ) : Nat.toDigits 10 n = digits10 n :=
  toDigits_eq_digitsFuel _ n (Nat.lt_succ_self n)

/-- The characters of `SHA3_COLUMNS`' names. -/
def sha3Chars : List (List Char) :=
  ["pc", "fp", "o_m0", "o_m1", "o_m2", "o_m3", "o_tail", "o_cap", "o_out"].map String.toList ++
    (List.range 25).map (fun i ↦ "in_".toList ++ digits10 i) ++
    (List.range 25).map (fun i ↦ "out_".toList ++ digits10 i) ++
    (List.range 26).map (fun i ↦ "cnt_".toList ++ digits10 i) ++ ["cnt_bc".toList]

theorem sha3Columns_toList : Spec.KeccakVm.sha3Columns.map String.toList = sha3Chars := by
  simp [Spec.KeccakVm.sha3Columns, sha3Chars, Spec.KeccakVm.sha3StateCells, String.toList_append, toString_string,
    Function.comp_def, toDigits_ten]

theorem specTable_five : specTable 5 = ⟨Spec.KeccakVm.opSha3, Spec.KeccakVm.sha3Columns, Spec.KeccakVm.flushesSha3⟩ :=
  rfl

set_option maxRecDepth 100000 in
/-- The `SHA3` table's normal forms are equal, its names looked up by their characters. -/
theorem sides_eq_sha3 (side : Side) : specSide 5 side = instSide 5 side := by
  simp only [specSide, sideForms, specTable_five, Spec.KeccakVm.flushesSha3, colIndex_eq_fun, sha3Columns_toList,
    String.toList_append, toString_string, toString_nat, Nat.toList_repr, toDigits_ten]
  cases side <;> decide +kernel

set_option maxRecDepth 100000 in
/-- **The normal forms are equal**, table by table, side by side, in order (one kernel evaluation a table and side). -/
theorem sides_eq : ∀ (j : Fin 6) (side : Side), specSide j side = instSide j side
  | ⟨0, _⟩, .push => (by decide +kernel : specSide 0 .push = instSide 0 .push)
  | ⟨0, _⟩, .pull => (by decide +kernel : specSide 0 .pull = instSide 0 .pull)
  | ⟨1, _⟩, .push => (by decide +kernel : specSide 1 .push = instSide 1 .push)
  | ⟨1, _⟩, .pull => (by decide +kernel : specSide 1 .pull = instSide 1 .pull)
  | ⟨2, _⟩, .push => (by decide +kernel : specSide 2 .push = instSide 2 .push)
  | ⟨2, _⟩, .pull => (by decide +kernel : specSide 2 .pull = instSide 2 .pull)
  | ⟨3, _⟩, .push => (by decide +kernel : specSide 3 .push = instSide 3 .push)
  | ⟨3, _⟩, .pull => (by decide +kernel : specSide 3 .pull = instSide 3 .pull)
  | ⟨4, _⟩, .push => (by decide +kernel : specSide 4 .push = instSide 4 .push)
  | ⟨4, _⟩, .pull => (by decide +kernel : specSide 4 .pull = instSide 4 .pull)
  | ⟨5, _⟩, side => sides_eq_sha3 side
  | ⟨_ + 6, h⟩, _ => absurd h (by omega)

set_option maxRecDepth 100000 in
/-- Every coefficient of every form of the six tables is in `K`. -/
theorem coeffs_inK : ∀ j : Fin 6, ∀ tup ∈ (specTable j).flushes.push ++ (specTable j).flushes.pull,
    ∀ f ∈ tup, CoeffsInK f := by
  decide +kernel

theorem decide_sideOf (d : Lv42.Arithmetization.Direction) (side : Side) :
    decide (sideOf d = side) =
      decide (d = if side = .push then Lv42.Arithmetization.Direction.push else .pull) := by
  cases d <;> cases side <;> rfl

theorem map_filter_map {α β γ : Type*} (l : List α) (f : α → β) (p : β → Bool) (g : β → γ)
    (q : α → Bool) (h : ∀ a, p (f a) = q a) (g' : α → γ) (hg : ∀ a, g (f a) = g' a) :
    ((l.map f).filter p).map g = (l.filter q).map g' := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.filter_cons, List.filter_cons, h a]
    split_ifs
    · rw [List.map_cons, List.map_cons, hg a, ih]
    · exact ih

/-- A shared table's flushes of a side, on a row, are its normal forms' values. -/
theorem base_flushes_eq (j : Fin 5) (side : Side) (R : ℕ → K) :
    ((((baseTable j).flushes.map fun f ↦ (sideOf f.1, f.2)).filter fun f ↦ decide (f.1 = side)).map
        fun f ↦ f.2.map fun p ↦ ofK (p.eval fun i ↦ R i.val)) =
      (instSide j.castSucc side).map fun l ↦ (tupleOfSP R l).map ofK := by
  have hj : (j.castSucc : Fin 6).val < 5 := j.isLt
  rw [instSide]
  simp only [hj, ↓reduceDIte, List.map_map]
  change ((((baseComponent j).rowOperations.interactions.map (fun i ↦
      (Lv42.Arithmetization.channelDir i.channel,
        flushPolys Lv42.Arithmetization.channelSep (baseComponent j).width i))).map
      fun f ↦ (sideOf f.1, f.2)).filter fun f ↦ decide (f.1 = side)).map _ = _
  rw [List.map_map]
  refine map_filter_map _ _ _ _
    (fun ai : AbstractInteraction K ↦ decide (Lv42.Arithmetization.channelDir ai.channel =
      if side = .push then Lv42.Arithmetization.Direction.push else .pull))
    (fun ai ↦ decide_sideOf _ side) _ fun ai ↦ ?_
  simp only [Function.comp_apply]
  rw [← flushPolys_eval_eq, Vector.map_map]
  rfl

/-- The `SHA3` table's flushes of a side, on a row, are its normal forms' values. -/
theorem sha3_flushes_eq (side : Side) (R : ℕ → K) :
    ((KeccakVm.Sha3Table.flushes.filter fun f ↦ decide (f.1 = side)).map
        fun f ↦ f.2.map fun p ↦ ofK (p.eval fun i ↦ R i.val)) =
      (instSide 5 side).map fun l ↦ (tupleOfSP R l).map ofK := by
  rw [instSide]
  simp only [show ¬(5 : Fin 6).val < 5 by decide, ↓reduceDIte, List.map_map, KeccakVm.Sha3Table.flushes]
  refine map_filter_map _ _ _ _ _ (fun _ ↦ rfl) _ fun f ↦ ?_
  simp only [Function.comp_apply]
  rw [← sha3Tuple_eval_eq, Vector.map_map]
  rfl

/-- The Spec's forms of a side, on a row of `K`, are its normal forms' values. -/
theorem spec_flushes_eq (j : Fin 6) (side : Side) (R : ℕ → K) :
    (sideForms j side).map (fun tup ↦ Vector.ofFn fun s : Fin 16 ↦
        (tup.getD s default).evaluate (rowE (specTable j).width R)) =
      (specSide j side).map fun l ↦ (tupleOfSP R l).map ofK := by
  rw [specSide, List.map_map, List.map_map]
  refine List.map_congr_left fun tup ht ↦ ?_
  simp only [Function.comp_apply]
  refine tuple_evaluate _ _ _ fun f hf ↦ coeffs_inK j tup ?_ f hf
  unfold sideForms at ht
  split_ifs at ht
  · exact List.mem_append_left _ ht
  · exact List.mem_append_right _ ht

/-- **The Spec's flushes are the instance's**: on every row `R` of `K`, for every table `j`, the forms of each side,
evaluated by `Form.evaluate` at the row's first `width` cells, are, in order, the instance's flushes of that side
(`KeccakVm.KeccakIsa.flushes (opIdx j)`) evaluated at the row. -/
theorem flushes_eq (j : Fin 6) (side : Side) (R : ℕ → K) :
    (sideForms j side).map (fun tup ↦ Vector.ofFn fun s : Fin 16 ↦
        (tup.getD s default).evaluate (rowE (specTable j).width R)) =
      ((KeccakVm.KeccakIsa.flushes (opIdx j)).filter fun f ↦ decide (f.1 = side)).map
        fun f ↦ f.2.map fun p ↦ ofK (p.eval fun i ↦ R i.val) := by
  rw [spec_flushes_eq, sides_eq]
  fin_cases j
  · exact (base_flushes_eq 0 side R).symm
  · exact (base_flushes_eq 1 side R).symm
  · exact (base_flushes_eq 2 side R).symm
  · exact (base_flushes_eq 3 side R).symm
  · exact (base_flushes_eq 4 side R).symm
  · exact (sha3_flushes_eq side R).symm

/-! ## Constraints, count columns, widths -/

set_option maxRecDepth 100000 in
/-- The widths are the instance's. -/
theorem width_eq : ∀ j : Fin 6, (specTable j).width = KeccakVm.KeccakIsa.width (opIdx j) := by
  decide +kernel

/-- The count columns of the six tables: the columns named `cnt…`. -/
def counts : Fin 6 → List ℕ
  | 0 => [11, 12, 13, 14]
  | 1 => [11, 12, 13, 14]
  | 2 => [6, 7]
  | 3 => [11, 12, 13, 14]
  | 4 => [8, 9, 10, 11]
  | 5 => List.range' 59 27

set_option maxRecDepth 100000 in
theorem inst_counts : ∀ j : Fin 6, (KeccakVm.KeccakIsa.counts (opIdx j)).map Fin.val = counts j := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **The count columns are the instance's**, in order. -/
theorem countColumns_eq (j : Fin 6) :
    (specTable j).countColumns = (KeccakVm.KeccakIsa.counts (opIdx j)).map Fin.val := by
  rw [inst_counts]
  fin_cases j <;>
    simp [specTable, counts, Spec.KeccakVm.Table.countColumns, Spec.KeccakVm.tables, Spec.KeccakVm.Table.width,
      Spec.KeccakVm.arithColumns, Spec.KeccakVm.setColumns, Spec.KeccakVm.derefColumns, Spec.KeccakVm.jumpColumns,
      Spec.KeccakVm.sha3Columns, Spec.KeccakVm.sha3StateCells, List.range_succ, List.range'_succ,
      String.startsWith_string_iff, String.toList_append, toString_string]

/-- `JUMP`'s two constraints as polynomials in its columns (`v_cond` 5, `w` 12, `b` 13). -/
def jumpSP : List SP := [[([13], 1), ([5, 12], 1)], [([5, 13], 1), ([5], 1)]]

set_option maxRecDepth 100000 in
/-- `JUMP`'s constraints are the instance's, as normal forms. -/
theorem jump_constraints_sp :
    (baseComponent 4).rowOperations.constraints.map (fun e ↦ spNorm (exprSP (baseComponent 4).width e)) =
      jumpSP.map spNorm := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem jump_columns : Spec.KeccakVm.colIndex Spec.KeccakVm.jumpColumns "b" = 13 ∧
    Spec.KeccakVm.colIndex Spec.KeccakVm.jumpColumns "v_cond" = 5 ∧
    Spec.KeccakVm.colIndex Spec.KeccakVm.jumpColumns "w" = 12 ∧ (specTable 4).width = 14 ∧
    (specTable 4).opcode = Spec.KeccakVm.opJump := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem not_jump : ∀ j : Fin 6, j ≠ 4 → (specTable j).opcode ≠ Spec.KeccakVm.opJump := by
  decide +kernel

/-- **The constraints are the instance's**: on every row of `K`, table `j`'s constraints (`JUMP`'s two, none
elsewhere) are, in order, the instance's constraint polynomials evaluated at the row. -/
theorem constraints_eq (j : Fin 6) (R : ℕ → K) :
    (specTable j).constraints (rowE (specTable j).width R) =
      (KeccakVm.KeccakIsa.constraints (opIdx j)).map fun p ↦ ofK (p.eval fun i ↦ R i.val) := by
  by_cases hj : j = 4
  · subst hj
    obtain ⟨hb, hv, hw, hwidth, hop⟩ := jump_columns
    have hinst : (KeccakVm.KeccakIsa.constraints (opIdx 4)).map (fun p ↦ ofK (p.eval fun i ↦ R i.val)) =
        (jumpSP.map spNorm).map fun p ↦ ofK (spEval R p) := by
      rw [← jump_constraints_sp, List.map_map]
      change ((baseComponent 4).rowOperations.constraints.map (·.toCMvPolynomial _)).map _ = _
      rw [List.map_map]
      refine List.map_congr_left fun e _ ↦ ?_
      simp only [Function.comp_apply]
      rw [toCMvPolynomial_eval]
      rfl
    rw [hinst]
    simp [Spec.KeccakVm.Table.constraints, hop, Spec.KeccakVm.jumpConstraints, hb, hv, hw, hwidth,
      jumpSP, spEval_spNorm, monoVal, ofK_add, ofK_mul, mul_add, getElem?_rowE]
  · have h1 : (specTable j).constraints (rowE (specTable j).width R) = [] := by
      simp [Spec.KeccakVm.Table.constraints, not_jump j hj]
    rw [h1]
    fin_cases j
    · exact (List.map_eq_nil_iff.mpr (List.eq_nil_of_length_eq_zero
        (baseTable_constraints_nil 0 (by decide)))).symm
    · exact (List.map_eq_nil_iff.mpr (List.eq_nil_of_length_eq_zero
        (baseTable_constraints_nil 1 (by decide)))).symm
    · exact (List.map_eq_nil_iff.mpr (List.eq_nil_of_length_eq_zero
        (baseTable_constraints_nil 2 (by decide)))).symm
    · exact (List.map_eq_nil_iff.mpr (List.eq_nil_of_length_eq_zero
        (baseTable_constraints_nil 3 (by decide)))).symm
    · exact absurd rfl hj
    · rfl

end KeccakVmProofs.Tables

end

/-- info: 'KeccakVmProofs.Tables.flushes_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KeccakVmProofs.Tables.flushes_eq

/-- info: 'KeccakVmProofs.Tables.constraints_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KeccakVmProofs.Tables.constraints_eq

/-- info: 'KeccakVmProofs.Tables.countColumns_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KeccakVmProofs.Tables.countColumns_eq

/-- info: 'KeccakVmProofs.Tables.width_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms KeccakVmProofs.Tables.width_eq
