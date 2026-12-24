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

/-- A step of the simulator extends its state. -/
theorem ext_stepW (w : MemWorld) (q : Common.PermutationQuery Common.KState320) (a : Common.KState320) :
    Ext w (stepW w q a) := by
  refine ⟨?_, ?_, fun h ↦ fInv_stepW h q a⟩
  · rcases q with x | y
    · simp only [stepW, Common.replayStep]
      split
      · exact ⟨[], rfl⟩
      · split
        · exact ⟨[_], rfl⟩
        · exact ⟨[_], rfl⟩
    · simp only [stepW, Common.replayStep]
      split
      · exact ⟨[], rfl⟩
      · exact ⟨[_], rfl⟩
  · rcases q with x | y
    · simp only [stepW, Common.replayStep]
      split
      · exact ⟨[], rfl⟩
      · split
        · exact ⟨[_], rfl⟩
        · exact ⟨[], rfl⟩
    · simp only [stepW, Common.replayStep]
      split
      · exact ⟨[], rfl⟩
      · exact ⟨[], rfl⟩

/-- A state whose cache changed at messages of `H` only extends the state. -/
theorem ext_of_cache (w : MemWorld) (c : RomCache) (hc : ∀ x, c (.inr x) = w.cache (.inr x)) :
    Ext w ⟨w.sim, c⟩ :=
  ⟨⟨[], rfl⟩, ⟨[], rfl⟩, fun h x hx ↦ h x (by rwa [← hc x])⟩

/-- **One query of the game run on the simulator's state extends it.** -/
theorem ext_query (t : LSpec.Domain) (w : MemWorld) :
    ∀ z ∈ support (w.run (liftM (LSpec.query t) : OracleComp LSpec (LSpec.Range t))), Ext w z.2 := by
  intro z hz
  rcases t with (n | data | q) | ⟨data, digest⟩ | leaves
  · have e : (liftM (LSpec.query (.inl (.inl n))) : OracleComp LSpec (LSpec.Range (.inl (.inl n)))) =
        askL (.coin n) := rfl
    rw [e, MemWorld.run, LeanPcs.Zk.Masked.simulateQ_coin_run] at hz
    simp only [Functor.map_map, support_map, Set.mem_image] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact Ext.refl w
  · have e : w.run (liftM (LSpec.query (.inl (.inr (.inl data)))) :
        OracleComp LSpec (LSpec.Range (.inl (.inr (.inl data))))) =
        (fun r ↦ (LeanPcs.digest320Equiv.symm r.1, (⟨w.sim, r.2⟩ : MemWorld))) <$>
          Common.roStep (hs := HFS) (.inl (hKey data)) w.cache := by
      rw [← Common.romImpl_inr_run]
      simp [MemWorld.run, lazyImpl, plainBase, toRSpec, Common.advImpl2, Functor.map_map]
    rw [e, support_map] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    obtain ⟨-, -, hother⟩ := Common.roStep_support _ _ hr
    exact ext_of_cache w _ fun x ↦ hother (.inr x) (by simp)
  · rcases q with x | y
    · have e : (liftM (LSpec.query (.inl (.inr (.inr (.forward x))))) :
          OracleComp LSpec (LSpec.Range (.inl (.inr (.inr (.forward x)))))) =
          askL (.permutation (.forward x)) := rfl
      rw [e, run_askL_perm, support_map] at hz
      obtain ⟨a, -, rfl⟩ := hz
      exact ext_stepW w _ a
    · have e : (liftM (LSpec.query (.inl (.inr (.inr (.inverse y))))) :
          OracleComp LSpec (LSpec.Range (.inl (.inr (.inr (.inverse y)))))) =
          askL (.permutation (.inverse y)) := rfl
      rw [e, run_askL_perm, support_map] at hz
      obtain ⟨a, -, rfl⟩ := hz
      exact ext_stepW w _ a
  · have e : w.run (liftM (LSpec.query (.inr (.inl (data, digest)))) :
        OracleComp LSpec (LSpec.Range (.inr (.inl (data, digest))))) =
        pure ((), (⟨w.sim, w.cache.cacheQuery (.inl (hKey data)) (LeanPcs.digest320Equiv digest)⟩ : MemWorld)) := by
      simp [MemWorld.run, lazyImpl, plainBase]
    rw [e, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ext_of_cache w _ fun x ↦ QueryCache.cacheQuery_of_ne _ _ (by simp)
  · have e : w.run (liftM (LSpec.query (.inr (.inr leaves))) :
        OracleComp LSpec (LSpec.Range (.inr (.inr leaves)))) = pure ((), w) := by
      simp [MemWorld.run, lazyImpl, plainBase]
    rw [e, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Ext.refl w

/-- **A computation of the game run on the simulator's state extends it.** -/
theorem ext_run {α : Type} (x : OracleComp LSpec α) (w : MemWorld) : ∀ z ∈ support (w.run x), Ext w z.2 := by
  induction x using OracleComp.inductionOn generalizing w with
  | pure a =>
    intro z hz
    rw [MemWorld.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Ext.refl w
  | query_bind t k ih =>
    intro z hz
    rw [MemWorld.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    exact (ext_query t w y hy).trans (ih y.1 y.2 z hz)

/-- **A simulated proof extends the simulator's state**, on every path. -/
theorem allLeaves_prove (fake : Spec.Membership.Statement → OracleComp LSpec (Option Spec.Membership.Proof))
    (w : MemWorld) (statement : Spec.Membership.Statement) :
    ((memSimulator fake).prove w statement).AllLeaves fun r ↦ Ext w r.2 :=
  PcsUse.allLeaves_ofProbComp (ext_run (fake statement) w)

end Membership.Se

/-- info: 'Membership.Se.ext_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Se.ext_run

end
