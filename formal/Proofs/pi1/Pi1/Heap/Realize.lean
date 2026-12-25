-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Heap.Balanced

@[expose] public section

/-!
# The tuples of an instance

The tuples of the leaves `docs/pi1.md` §5 assigns, read off an `M3Instance` and a stack `q`:

* a table row's flushes of a side (`flushTuple`, `rowTuples`), and a table's (`tableTuples`): `flushTuples` is the
  tables' parts (`flushTuples_eq`), each a permutation of its rows' tuples (`rows_perm_tableTuples`): flush by flush
  there, row by row here (`perm_flatMap_map_comm`);
* a boundary block's rows (`boundaryRow`, `boundaryRows`), the instance's boundary tuples (`boundaryTuples_eq`).

These are generic in the instance; `Pi1.Ids.RealizeC` assembles the Keccak VM's heap from them (`hdOf_realizes`).
-/

namespace Heap

open LeanVM.Parameters Lv42.Protocol

/-- **Transposition**: a list of lists indexed by `(a, b)`, read `a`-major or `b`-major, is one
multiset. -/
theorem perm_flatMap_map_comm {α β γ : Type*} (as : List α) (bs : List β) (g : α → β → γ) :
    (as.flatMap fun a ↦ bs.map (g a)).Perm (bs.flatMap fun b ↦ as.map fun a ↦ g a b) := by
  rw [← Multiset.coe_eq_coe, ← Multiset.coe_bind, ← Multiset.coe_bind]
  simp only [← Multiset.map_coe, ← Multiset.bind_singleton]
  exact Multiset.bind_bind _ _

variable (I : M3Instance) (q : LeanVM.Protocol.Column I.μ)

/-- The tuple a flush sends from row `x` of table `j`. -/
def flushTuple (j : Fin I.ntab) (f : Side × Vector (CPoly.CMvPolynomial (I.width j) K) 16)
    (x : Fin (2 ^ I.τ j)) : Vector K 16 :=
  f.2.map fun P ↦ P.eval (I.row q j x)

/-- The tuples row `x` of table `j` flushes on side `s`, one per flush of that side, in flush
order; none past the table. -/
def rowTuples (j : Fin I.ntab) (s : Side) (x : ℕ) : List (Vector K 16) :=
  if h : x < 2 ^ I.τ j then
    ((I.flushes j).filter fun f ↦ decide (f.1 = s)).map fun f ↦ flushTuple I q j f ⟨x, h⟩
  else []

/-- Table `j`'s part of `flushTuples` on side `s`. -/
def tableTuples (j : Fin I.ntab) (s : Side) : List (Vector K 16) :=
  ((I.flushes j).filter fun f ↦ decide (f.1 = s)).flatMap fun f ↦
    (I.executed j).map fun x ↦ f.2.map fun P ↦ P.eval (I.row q j x)

/-- The flush tuples are the tables' tuples, table after table. -/
theorem flushTuples_eq (s : Side) :
    I.flushTuples q s = (List.finRange I.ntab).flatMap fun j ↦ tableTuples I q j s := rfl

/-- The executed rows' tuples of side `s`, row by row, are table `j`'s part of `flushTuples`. -/
theorem rows_perm_tableTuples (j : Fin I.ntab) (s : Side) :
    ((List.range (I.rows j)).flatMap (rowTuples I q j s)).Perm (tableTuples I q j s) := by
  have hr := I.rows_le j
  have hrange : List.range (I.rows j) = (List.finRange (I.rows j)).map Fin.val := by
    rw [List.map_coe_finRange_eq_range]
  rw [hrange, List.flatMap_map, tableTuples, M3Instance.executed_eq]
  have hrow : ∀ y : Fin (I.rows j), rowTuples I q j s y.val =
      ((I.flushes j).filter fun f ↦ decide (f.1 = s)).map fun f ↦
        flushTuple I q j f (Fin.castLE hr y) := by
    intro y
    rw [rowTuples, dite_eq_left_of_eq_true (eq_true (lt_of_lt_of_le y.isLt hr))]
    rfl
  rw [List.flatMap_congr fun y _ ↦ hrow y]
  refine (perm_flatMap_map_comm _ _ (fun y f ↦ flushTuple I q j f (Fin.castLE hr y))).trans ?_
  refine List.Perm.of_eq (List.flatMap_congr fun f _ ↦ ?_)
  rw [List.map_map]
  rfl

/-! ## Boundary blocks -/

/-- Row `x` of a boundary block: its tuple; the zero tuple past the block. -/
def boundaryRow (b : BoundaryBlock I.toShape) (x : ℕ) : Vector K 16 :=
  if h : x < 2 ^ b.κ then b.coords.map fun co ↦ I.coordCell q co ⟨x, h⟩ else Vector.replicate 16 0

/-- A boundary block's tuples, as `boundaryTuples` lists them. -/
def boundaryRows (b : BoundaryBlock I.toShape) : List (Vector K 16) :=
  (List.finRange (2 ^ b.κ)).map fun x ↦ b.coords.map fun co ↦ I.coordCell q co x

/-- `boundaryRow` over a boundary block's rows gives its `boundaryRows`. -/
theorem map_boundaryRow (b : BoundaryBlock I.toShape) :
    (List.range (2 ^ b.κ)).map (boundaryRow I q b) = boundaryRows I q b := by
  rw [← List.map_coe_finRange_eq_range, List.map_map, boundaryRows]
  refine List.map_congr_left fun x _ ↦ ?_
  simp only [Function.comp_apply, boundaryRow, dite_eq_left_of_eq_true (eq_true x.isLt)]

/-- The boundary tuples are the rows of the boundary blocks on side `s`. -/
theorem boundaryTuples_eq (s : Side) :
    I.boundaryTuples q s =
      (I.boundary.filter fun b ↦ decide (b.side = s)).flatMap (boundaryRows I q) := rfl

end Heap

end

/-- info: 'Heap.boundaryTuples_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Heap.boundaryTuples_eq
