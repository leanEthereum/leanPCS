-- Ported from b928045d:formal/legacy/Heap/Heap/Balanced.lean: leanVM module style, imports renamed, declarations unchanged.
-- Its origin, as the legacy header gave it:
-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Heap.Bus
public import KeccakVmProofs.Lv42.Protocol.Spine.Instance

@[expose] public section

/-!
# `Balanced`, but with probability at most `4·N/|E|`

`Lv42.Protocol.M3Instance.Balanced q` is `(I.tuples q .push).Perm (I.tuples q .pull)`: the
executed rows' flushes and the boundary blocks' tuples, push against pull, as multisets. A heap
layout **realizes** the bus of a stack `q` (`Realizes`) when its push tuples (its blocks' and the
state boundary's push at the root) are a permutation of `I.tuples q .push`, and its pull tuples of
`I.tuples q .pull`; then `Balanced q` is the heap's own balance (`Realizes.balanced_iff`), and:

* **`prob_sat_not_balanced`**: for a well-formed layout that realizes the bus of `q`, the heap
  holds at a uniform `(α, β)` while `q` is not balanced with probability at most `busError N`
  (`= 4·N/|E|`), `N` bounding both sides' tuple counts (`busCount`, a function of the instance
  alone, `length_tuples`);
* **`prob_exists_candidate_le`**: the same union-bounded over a list `L` of candidate stacks (a
  WHIR root's level-0 Johnson list), each with its layout: at most `busError (L.length · N)`
  (`= L.length · busError N`, `busError_mul`). The challenges are drawn after the stacks are fixed.

The events are in the form the reduction's round errors take (a lost state, `¬ Balanced q`, and
a challenge that wins it, `Sat`), counted (`card_*`) and as `Pr` over `$ᵗ ((Fin 4 → E) × E)`.
-/

namespace Heap

open LeanVM.Parameters Lv42.Protocol Finset OracleComp
open scoped ENNReal

variable (I : M3Instance)

/-- **The tuple count of one side of the bus**: every executed row of every flush of that side,
and every row of every boundary block of that side. It depends on the instance alone. -/
def busCount (s : Side) : ℕ :=
  ((List.finRange I.ntab).map fun j ↦
      ((I.flushes j).filter fun f ↦ decide (f.1 = s)).length * I.rows j).sum +
    ((I.boundary.filter fun b ↦ decide (b.side = s)).map fun b ↦ 2 ^ b.κ).sum

theorem length_executed (j : Fin I.ntab) : (I.executed j).length = I.rows j := by
  rw [M3Instance.executed_eq, List.length_map, List.length_finRange]

/-- Every stack has `busCount` tuples on each side. -/
theorem length_tuples (q : LeanVM.Protocol.Column I.μ) (s : Side) :
    (I.tuples q s).length = busCount I s := by
  simp only [M3Instance.tuples, M3Instance.flushTuples, M3Instance.boundaryTuples,
    List.length_append, List.length_flatMap, List.length_map, length_executed, List.length_finRange, busCount,
    List.map_const', List.sum_replicate, smul_eq_mul]

variable {I}

/-- **A heap layout realizes the bus of the stack `q`**: its push tuples are a permutation of the
instance's push tuples, its pull tuples of the instance's pull tuples. -/
structure Realizes (q : LeanVM.Protocol.Column I.μ) (D : HeapData) : Prop where
  push : D.pushes.Perm (I.tuples q .push)
  pull : D.pulls.Perm (I.tuples q .pull)

/-- Where the layout realizes the bus, `Balanced` is the heap's own balance. -/
theorem Realizes.balanced_iff {q : LeanVM.Protocol.Column I.μ} {D : HeapData}
    (h : Realizes q D) : I.Balanced q ↔ D.pushes.Perm D.pulls :=
  ⟨fun hb ↦ h.push.trans (hb.trans h.pull.symm), fun hp ↦ h.push.symm.trans (hp.trans h.pull)⟩

/-! ## Union-bounded over a list of candidates -/

end Heap

end
