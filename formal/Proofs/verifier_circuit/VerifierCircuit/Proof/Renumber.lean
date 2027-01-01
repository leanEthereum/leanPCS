module

public import LeanPCS.Spec.VerifierCircuit.Finish

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit

@[simp] theorem readExt_map (f : Word → Word) (w : Word → UInt64) (x : Ext) :
    readExt w (x.map f) = readExt (w ∘ f) x := by simp [readExt]

/-- Gates, permutations and shuffles see the same assigned values through a cell map,
including when several original wires become a single copy class. -/
def Constraints (c : Circuit) (w : Word → UInt64) : Prop :=
  (∀ g ∈ c.gates, g.Holds w) ∧ (∀ p ∈ c.permutations, p.Holds w) ∧ (∀ s ∈ c.shuffles, s.Holds w)

private theorem prod_map_eq {α β γ δ : Type} (f : α → β) (g : γ → δ) :
    Prod.map f g = fun p => (f p.1, g p.2) := by funext ⟨a,b⟩; rfl

theorem renumber_iff (c : Circuit) (f : Word → Word) (w : Word → UInt64) :
    Constraints (renumber c f) w ↔ Constraints c (w ∘ f) := by
  simp [Constraints, renumber, Gate.Holds, Permutation.Holds, Shuffle.Holds, List.map_map,
    Vector.map_map, Function.comp_def, prod_map_eq]

theorem renumber_ports (c : Circuit) (f : Word → Word) (w : Word → UInt64) :
    (renumber c f).ports.map w = c.ports.map (w ∘ f) := by simp [renumber, Array.map_map]

end VerifierCircuit.Proof
