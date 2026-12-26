-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Heap.Realize
public import KeccakVmProofs.Lv42.Protocol.LeanIsaBase

@[expose] public section

/-!
# Two list facts of leanISA's heap

The list lemmas the assembly of a leanISA heap uses (`Pi1.Ids.Bus.RealizeTables`, `Pi1.Ids.Bus.Realize` for the
Keccak VM): a `flatMap` over a filtered list, and the opcode tables as tables `3 … 8`.
-/

namespace Pi1.Heap.LeanIsa

open Lv42.Protocol.LeanIsa

/-- Filtering out elements that `g` maps to `[]` does not change the `flatMap`. -/
theorem flatMap_filter_of_nil {α β : Type*} (p : α → Bool) (g : α → List β) :
    ∀ l : List α, (∀ a ∈ l, p a = false → g a = []) → (l.filter p).flatMap g = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    have ih := flatMap_filter_of_nil p g l fun b hb ↦ h b (List.mem_cons_of_mem _ hb)
    by_cases hp : p a = true
    · rw [List.filter_cons_of_pos hp, List.flatMap_cons, List.flatMap_cons, ih]
    · rw [List.filter_cons_of_neg hp, List.flatMap_cons, h a (List.mem_cons_self ..)
        (by simpa using hp), List.nil_append, ih]

/-- The opcode tables are tables `3 … 8`. -/
theorem finRange_filter : (List.finRange 9).filter (fun j ↦ decide (3 ≤ j.val)) =
    (List.finRange 6).map opIdx := by decide

end Pi1.Heap.LeanIsa

end
