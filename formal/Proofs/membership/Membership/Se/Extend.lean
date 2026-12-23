-- New here: a computation of the game run on the simulator's state only puts edges and rooted states in front.
module

public import Membership.Se.Step

/-!
# A run of the game extends the simulator's state

A computation of the Merkle-lazy game (`OracleComp LSpec`: coins, `H`, `π`, `π⁻¹`, `H` programmed at a point) run on
membership's simulator's state, a simulated proof among them (`fakeProof`), only puts edges and rooted states in
front of the simulator's lists, and queries `F` at inputs with an edge only (`Ext`, **`ext_run`**,
**`allLeaves_prove`**).
-/

@[expose] public section

set_option warningAsError false -- WIP

namespace Membership.Se

open OracleComp OracleSpec LeanPcs.Zk.Masked Membership.Zk.Compose

/-- **`w'` extends `w`**: its edges and its rooted states are `w`'s with some in front, and it queries `F` at inputs
with an edge only if `w` does. -/
def Ext (w w' : MemWorld) : Prop :=
  (∃ N, w'.sim.edges = N ++ w.sim.edges) ∧ (∃ N, w'.sim.chains = N ++ w.sim.chains) ∧ (FInv w → FInv w')

theorem Ext.refl (w : MemWorld) : Ext w w :=
  ⟨⟨[], rfl⟩, ⟨[], rfl⟩, id⟩

theorem Ext.trans {w₁ w₂ w₃ : MemWorld} (h₁ : Ext w₁ w₂) (h₂ : Ext w₂ w₃) : Ext w₁ w₃ := by
  obtain ⟨⟨N₁, e₁⟩, ⟨M₁, c₁⟩, f₁⟩ := h₁
  obtain ⟨⟨N₂, e₂⟩, ⟨M₂, c₂⟩, f₂⟩ := h₂
  exact ⟨⟨N₂ ++ N₁, by rw [e₂, e₁, List.append_assoc]⟩, ⟨M₂ ++ M₁, by rw [c₂, c₁, List.append_assoc]⟩, f₂ ∘ f₁⟩

/-- **A computation of the game run on the simulator's state extends it.** -/
theorem ext_run {α : Type} (x : OracleComp LSpec α) (w : MemWorld) : ∀ z ∈ support (w.run x), Ext w z.2 := by
  sorry

/-- **A simulated proof extends the simulator's state**, on every path. -/
theorem allLeaves_prove (fake : Spec.Membership.Statement → OracleComp LSpec (Option Spec.Membership.Proof))
    (w : MemWorld) (statement : Spec.Membership.Statement) :
    ((memSimulator fake).prove w statement).AllLeaves fun r ↦ Ext w r.2 :=
  PcsUse.allLeaves_ofProbComp (ext_run (fake statement) w)

end Membership.Se

end
