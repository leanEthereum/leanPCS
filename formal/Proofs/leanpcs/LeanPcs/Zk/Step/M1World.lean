module

public import LeanPcs.Zk.Step.M1Quiet

/-!
# The bad event `M1` in the run of the strategy

`prEvent_m1_le_quiet`: `M1` in the logged Merkle-lazy world on the honest table has at most the
probability of `M1On` in `leafWorld`: the distinguisher's choice, then on an admitted layout the
masks, the game's strategy in the environment over `quietBase` and the end, with the leaves of
all the masks (`leafTail`). There the masks are a secret the environment never reads.

* `leafGame`: the Merkle-lazy game that also returns the leaves of all the masks. It plants only
  such leaves (`plants_leafGame`), and its run on `quietBase` is `leafWorld`
  (`inRom_leafGame`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

/-- The state of the logged random oracles: the cache and the log. -/
abbrev QState : Type := RomCache × List LazyEvent

/-- A mapped computation plants what the computation plants. -/
theorem M2.Plants.map {α β : Type} {x : OracleComp LSpec α} {R : α → List Bytes → Prop}
    (hx : M2.Plants x R) (f : α → β) : M2.Plants (f <$> x) fun b w ↦ ∃ a, f a = b ∧ R a w := by
  intro σ s z hz
  rw [map_eq_bind_pure_comp, M2.run_bind, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  rw [Function.comp_apply, M2.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  obtain ⟨w, hw, hR⟩ := hx σ s y hy
  exact ⟨w, hw, y.1.1, rfl, hR⟩

/-! ## The run on `quietBase` -/

/-- The first state of the run: the simulator's, no answer and no event. -/
noncomputable def quietStart : RomSim × QState :=
  (Common.SimState.init Common.KState320.zero, (∅, []))

end LeanPcs.Zk

end
