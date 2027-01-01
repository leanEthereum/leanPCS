-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Base.Heap.Leaf
public import Base.Heap.Fingerprint

open LeanPCS

@[expose] public section

/-!
# The bus fingerprint, and the heap at the challenges

`docs/pi1.md` §5: a bus tuple `τ` (sixteen coordinates of `K`) has the fingerprint
`β + Σ_s eq(α, s)·τ_s`, `α ∈ E⁴`, `β ∈ E` (`fp`). It is `LeanPcs.Protocol.Eq4.fingerprint` (`Fingerprint.lean`)
shifted by `β`, and in characteristic two `β + π_α(τ) = β − π_α(τ)` (`fp_eq_sub`), so a product of fingerprints is
`sideProduct` (`fpProd_fp_eq_sideProduct`).

`HeapData` is a heap's layout (`WellFormed`, its tuples `pushes` and `pulls`), `HeapData.Sat` that some heap values
meet its tree, leaf and root identities at `(α, β)`; where it holds, the push and pull products are equal
(`fpProd_eq_of_sat`, from `heap_prod_eq`). The challenges at which it can hold for lists that are not permutations of
each other are counted in `Pi1.Rounds.BusSq`. Zero fingerprints need no exclusion: the heap multiplies only.
-/

namespace Pi1.Heap

open Spec.Field LeanPcs.Protocol.Eq4 Finset OracleComp
open scoped ENNReal

/-- **The bus fingerprint** (`docs/pi1.md` §5): `β + Σ_s eq(α, s)·τ_s`. -/
def fp (α : Fin 4 → E) (β : E) (t : Vector K 16) : E := β + fingerprint α t

/-- In characteristic two the fingerprint is leanerVM's factor `β − π_α(τ)`. -/
theorem fp_eq_sub (α : Fin 4 → E) (β : E) (t : Vector K 16) : fp α β t = β - fingerprint α t :=
  (CharTwo.sub_eq_add β _).symm

/-- A product of fingerprints is leanerVM's `sideProduct` of the multiset of the tuples. -/
theorem fpProd_fp_eq_sideProduct (α : Fin 4 → E) (β : E) (l : List (Vector K 16)) :
    fpProd (fp α β) l = sideProduct α β (l : Multiset (Vector K 16)) := by
  rw [sideProduct, Multiset.map_coe, Multiset.prod_coe, fpProd]
  exact congrArg List.prod (List.map_congr_left fun t _ ↦ fp_eq_sub α β t)

/-! ## The heap at the challenges -/

/-- **A heap layout**: its depth `n` (`2^n` positions, `2^(n-1)` leaves), its blocks of leaves
laid end to end from the first leaf, and the state boundary's push `init` and pull `fin`. -/
structure HeapData where
  /-- The depth: `2^n` positions, the leaves at `[2^(n-1), 2^n)`. -/
  n : ℕ
  /-- The blocks of leaves, in heap order. -/
  blocks : List (LeafBlock (Vector K 16))
  /-- The state boundary's push, at the root. -/
  init : Vector K 16
  /-- The state boundary's pull, at the root. -/
  fin : Vector K 16

namespace HeapData

variable (D : HeapData)

/-- The layout is a heap: at least one level, and the blocks fill the leaves exactly. -/
structure WellFormed : Prop where
  depth : 1 ≤ D.n
  fills : total D.blocks = 2 ^ (D.n - 1)

/-- The heap's push tuples: the blocks', then `init`. -/
abbrev pushes : List (Vector K 16) := heapPush D.blocks D.init

/-- The heap's pull tuples: the blocks', then `fin`. -/
abbrev pulls : List (Vector K 16) := heapPull D.blocks D.fin

/-- **The heap holds at `(α, β)`**: some heap values `T` meet the tree identity, every block's
leaf identity and the root identity, with the fingerprints at `(α, β)`. The verifier's identities
at the committed heap, read on the domain points (`Heap.Cantor`), give it. -/
def Sat (α : Fin 4 → E) (β : E) : Prop :=
  ∃ T : ℕ → E, HeapHolds D.n D.blocks D.init D.fin (fp α β) T

/-- **Where the heap holds, the products are equal.** -/
theorem fpProd_eq_of_sat (hD : D.WellFormed) {α : Fin 4 → E} {β : E} (h : D.Sat α β) :
    fpProd (fp α β) D.pushes = fpProd (fp α β) D.pulls := by
  obtain ⟨T, hT⟩ := h
  exact heap_prod_eq hD.depth hD.fills hT

end HeapData

end Pi1.Heap

end
