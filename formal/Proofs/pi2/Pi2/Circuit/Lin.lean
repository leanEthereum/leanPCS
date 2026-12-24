module

public import Pi2.Circuit.Rows
public import Pi2.Circuit.Bits
public import Pi2.Circuit.Poly
public import Mathlib.Algebra.BigOperators.Ring.List
public import Base.Facts

/-!
# π2's compiled circuit: values as linear forms of other values

Most of the compiler's units are linear: copies, XORs, packings (Horner by windows), the `e-add` units, the
constants (`crates/leanvm/rec/src/circuit/{units,keccak}.rs`). `Flow.linOf` reads a value's word as a linear form
over other values, through the producers' formulas, as far as they are linear (a quadratic formula, a free value or a
value of `stop` is a leaf, an *atom*); on any satisfying witness the form evaluates to the value's word
(`linOf_eval`). Two forms are compared after sorting their terms (`linEq`, sound by `linEq_eval`). A free bit is
recognized by its `c²` slot reading itself (`isBit`, `isBit_sq`). Every check of the higher layers is phrased with
these.
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM.Parameters Spec.Pi2 Spec.Pi2.Compile Lay

/-! ## Linear forms -/

/-- **A linear form over values**: a constant plus `Σ coefficient · word(value)`. -/
structure LinForm where
  const : K
  terms : List (Nat × K)
  deriving Inhabited, DecidableEq

namespace LinForm

/-- Its value, the values' words given. -/
def eval (v : Nat → K) (L : LinForm) : K := L.const + (L.terms.map fun t ↦ t.2 * v t.1).sum

/-- One value. -/
def atom (u : Nat) : LinForm := ⟨0, [(u, 1)]⟩

/-- A constant. -/
def ofConst (k : K) : LinForm := ⟨k, []⟩

def add (A B : LinForm) : LinForm := ⟨A.const + B.const, A.terms ++ B.terms⟩

def scale (k : K) (A : LinForm) : LinForm := ⟨k * A.const, A.terms.map fun t ↦ (t.1, k * t.2)⟩

/-- A sum of forms. -/
def sum (l : List LinForm) : LinForm := l.foldl add (ofConst 0)

/-- The atom of `u` evaluates to `v u`. -/
@[simp] theorem eval_atom (v : Nat → K) (u : Nat) : (atom u).eval v = v u := by simp [eval, atom]

/-- A constant linear form evaluates to its constant. -/
@[simp] theorem eval_ofConst (v : Nat → K) (k : K) : (ofConst k).eval v = k := by simp [eval, ofConst]

/-- The value of a sum of two linear forms is the sum of their values. -/
@[simp] theorem eval_add (v : Nat → K) (A B : LinForm) : (A.add B).eval v = A.eval v + B.eval v := by
  simp only [eval, add, List.map_append, List.sum_append]
  ring

/-- Scaling a linear form by `k` scales its value by `k`. -/
@[simp] theorem eval_scale (v : Nat → K) (k : K) (A : LinForm) : (A.scale k).eval v = k * A.eval v := by
  simp only [eval, scale, List.map_map, Function.comp_def, mul_add, ← List.sum_map_mul_left, mul_assoc]

theorem eval_foldl_add (v : Nat → K) (l : List LinForm) (init : LinForm) :
    (l.foldl add init).eval v = init.eval v + (l.map (eval v)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x rest ih => rw [List.foldl_cons, ih, eval_add, List.map_cons, List.sum_cons, add_assoc]

/-- The value of a list of linear forms' sum is the sum of their values. -/
@[simp] theorem eval_sum (v : Nat → K) (l : List LinForm) : (sum l).eval v = (l.map (eval v)).sum := by
  rw [sum, eval_foldl_add, eval_ofConst, zero_add]

/-! ### Sorting the terms -/

/-- Add `k · u` to sorted terms, merging an equal value's coefficient. -/
def insert (t : Nat × K) : List (Nat × K) → List (Nat × K)
  | [] => [t]
  | s :: rest =>
    if s.1 = t.1 then (s.1, s.2 + t.2) :: rest
    else if t.1 < s.1 then t :: s :: rest
    else s :: insert t rest

/-- The terms sorted by value, equal values merged, zero coefficients dropped. -/
def normTerms (l : List (Nat × K)) : List (Nat × K) :=
  (l.foldl (fun acc t ↦ insert t acc) []).filter fun t ↦ t.2 != 0

/-- The form with its terms sorted. -/
def norm (A : LinForm) : LinForm := ⟨A.const, normTerms A.terms⟩

theorem sum_insert (v : Nat → K) (t : Nat × K) (l : List (Nat × K)) :
    ((insert t l).map fun s ↦ s.2 * v s.1).sum = t.2 * v t.1 + (l.map fun s ↦ s.2 * v s.1).sum := by
  induction l with
  | nil => simp [insert]
  | cons s rest ih =>
    unfold insert
    split
    · rename_i h
      simp only [List.map_cons, List.sum_cons, h, add_mul]
      ring
    · split
      · simp
      · simp only [List.map_cons, List.sum_cons, ih]
        ring

theorem sum_normTerms (v : Nat → K) (l : List (Nat × K)) :
    ((normTerms l).map fun s ↦ s.2 * v s.1).sum = (l.map fun s ↦ s.2 * v s.1).sum := by
  unfold normTerms
  have hf : ∀ m : List (Nat × K), ((m.filter fun t ↦ t.2 != 0).map fun s ↦ s.2 * v s.1).sum =
      (m.map fun s ↦ s.2 * v s.1).sum := by
    intro m
    induction m with
    | nil => rfl
    | cons s rest ih =>
      by_cases h : s.2 = 0 <;> simp_all
  rw [hf]
  have hg : ∀ (m acc : List (Nat × K)), ((m.foldl (fun acc t ↦ insert t acc) acc).map fun s ↦ s.2 * v s.1).sum =
      (acc.map fun s ↦ s.2 * v s.1).sum + (m.map fun s ↦ s.2 * v s.1).sum := by
    intro m
    induction m with
    | nil => simp
    | cons t rest ih =>
      intro acc
      rw [List.foldl_cons, ih, sum_insert, List.map_cons, List.sum_cons]
      ring
  rw [hg]
  simp

/-- Normalising a linear form keeps its value. -/
@[simp] theorem eval_norm (v : Nat → K) (A : LinForm) : A.norm.eval v = A.eval v := by
  simp only [eval, norm, sum_normTerms]

end LinForm

/-- **Two forms are equal after sorting.** -/
def linEq (A B : LinForm) : Bool := A.norm == B.norm

/-- Linear forms equal by `linEq` have the same value. -/
theorem linEq_eval {A B : LinForm} (h : linEq A B = true) (v : Nat → K) : A.eval v = B.eval v := by
  unfold linEq at h
  rw [← LinForm.eval_norm v A, ← LinForm.eval_norm v B, eq_of_beq h]

/-! ## A value as a linear form -/

namespace Flow

variable (c : Layout.Circuit) (F : Flow)

/-- **The linear step** of value `u`: its producer's formula, if linear, as a constant and `(coefficient, cell
value)` terms of its row, every cell it reads placed. -/
def linStep (u : Nat) : Option (K × List (K × Nat)) :=
  let p := F.producerOf u
  if p = noneV then none else
  match formulaAt c p with
  | .expr P =>
    let base := p / width c * width c
    if P.quadratic.isEmpty && decide (p < size c) &&
        P.linear.all (fun t ↦ decide (base + t.1 < size c) && F.cellAt (base + t.1) != noneV) then
      some (P.constant + kappaAt c p, P.linear.map fun t ↦ (t.2, F.cellAt (base + t.1)))
    else none
  | _ => none

/-- **Value `u` as a linear form**: its linear step, each cell's value read on (`fuel` steps deep), a value of
`stop` or with no linear step being an atom. -/
def linOf (stop : Nat → Bool) : Nat → Nat → LinForm
  | 0, u => .atom u
  | fuel + 1, u =>
    match linStep c F u with
    | none => .atom u
    | some (k0, terms) =>
      (terms.map fun t ↦ (if stop t.2 then LinForm.atom t.2 else linOf stop fuel t.2).scale t.1).foldl
        LinForm.add (.ofConst k0)

variable {c F} {w : Nat → K}

theorem poly_eval_linear (P : Layout.Poly) (hq : P.quadratic = []) (f : Nat → K) :
    P.eval f = P.constant + (P.linear.map fun t ↦ t.2 * f t.1).sum := by
  unfold Layout.Poly.eval
  rw [hq, List.foldl_nil, Base.foldl_add_eq (fun (x : Nat × K) ↦ x.2 * f x.1)]

/-- **A linear step holds**: the value's word is the step's constant plus its terms on the cells' values. -/
theorem linStep_eval (hok : F.ok c = true) (hw : Satisfied c w) {u : Nat} {k0 : K} {terms : List (K × Nat)}
    (h : linStep c F u = some (k0, terms)) :
    F.val c w u = k0 + (terms.map fun t ↦ t.1 * F.val c w t.2).sum := by
  unfold linStep at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hp
    split at h
    · rename_i P hP
      split at h
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq, List.all_eq_true, bne_iff_ne,
          ne_eq] at hc
        obtain ⟨⟨hq, hps⟩, hreads⟩ := hc
        have hv := F.val_produced c hok hw hp hP (fun r hr ↦ by
          unfold Layout.Poly.reads at hr
          rw [hq] at hr
          simp only [List.flatMap_nil, List.append_nil, List.mem_map] at hr
          obtain ⟨t, ht, rfl⟩ := hr
          exact hreads t ht)
        rw [hv, poly_eval_linear P hq, List.map_map]
        simp only [Function.comp_def]
        ring
      · cases h
    · cases h

/-- **A value's linear form evaluates to its word** on a satisfying witness. -/
theorem linOf_eval (hok : F.ok c = true) (hw : Satisfied c w) (stop : Nat → Bool) :
    ∀ fuel u, (linOf c F stop fuel u).eval (F.val c w) = F.val c w u := by
  intro fuel
  induction fuel with
  | zero => intro u; simp [linOf]
  | succ n ih =>
    intro u
    unfold linOf
    split
    · simp
    · rename_i k0 terms h
      rw [LinForm.eval_foldl_add, LinForm.eval_ofConst, linStep_eval hok hw h, List.map_map]
      congr 1
      apply congrArg
      apply List.map_congr_left
      intro t _
      simp only [Function.comp_apply, LinForm.eval_scale]
      split
      · simp
      · rw [ih]

/-! ## Free bits and `E` products -/

/-- The polynomial of a free bit's slot reading cell `r` (`c²`, `Bools`). -/
def sqPoly (r : Nat) : Layout.Poly := ((PolyBuilder.mk []).quadratic r r 1).build

variable (c F) in
/-- **Value `u` is a free bit**: its producer's formula is `c_r²`, `κ` zero, and cell `r` of its row holds `u`. -/
def isBit (u : Nat) : Bool :=
  let p := F.producerOf u
  let base := p / width c * width c
  u != noneV && p != noneV && decide (p < size c) && kappaAt c p == 0 &&
    (match formulaAt c p with
     | .expr P => P == sqPoly (p % width c) && decide (base + p % width c < size c) &&
        F.cellAt (base + p % width c) == u
     | _ => false)

/-- `sqPoly r` evaluates to the square of cell `r`. -/
theorem sqPoly_eval (r : Nat) (hr : r < 255) (f : Nat → K) : (sqPoly r).eval f = f r * f r := by
  unfold sqPoly
  rw [build_eval, sem_quadratic _ _ _ _ _ (by unfold linearKey; omega), sem_empty, ofLane_one]
  ring

/-- **A free bit's word is a bit.** -/
theorem isBit_sq (hok : F.ok c = true) (hw : Satisfied c w) {u : Nat} (h : isBit c F u = true)
    (hW : width c ≤ 255) : F.val c w u * F.val c w u = F.val c w u := by
  unfold isBit at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hu, hp⟩, hps⟩, hk⟩, hf⟩ := h
  split at hf
  · rename_i P hP
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
    obtain ⟨⟨rfl, hr⟩, hcell⟩ := hf
    have hmod : F.producerOf u % width c < 255 := lt_of_lt_of_le (Nat.mod_lt _ (width_pos c)) hW
    have hv := F.val_produced c hok hw hp hP (fun r hr' ↦ by
      have hr0 : r = F.producerOf u % width c := by
        unfold sqPoly PolyBuilder.build PolyBuilder.quadratic Layout.Poly.reads at hr'
        simp [PolyBuilder.insertTerm, linearKey] at hr'
        omega
      subst hr0
      exact ⟨hr, by rw [hcell]; exact hu⟩)
    rw [hk, add_zero, sqPoly_eval _ hmod] at hv
    simp only [hcell] at hv
    exact hv.symm
  · cases hf

end Flow

end Pi2.Circuit

end

/-- info: 'Pi2.Circuit.Flow.linOf_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Circuit.Flow.linOf_eval

/-- info: 'Pi2.Circuit.Flow.isBit_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Circuit.Flow.isBit_sq

/-- info: 'Pi2.Circuit.linEq_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Circuit.linEq_eval
