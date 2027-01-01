module

public import VerifierCircuit.Proof.SizesUStackingRuns
public import VerifierCircuit.Proof.SizesUAnnounced
public import VerifierCircuit.Proof.FinishUTopologyWalk
import Batteries.Control.Lemmas

/-! # The stack and the bus depth of each class that the universal circuit reads

Each run of `Stacking.new` has a stack one-hot and a depth one-hot whose largest values are at most the stack log of
the layout, when the stack of the least one-hots fits it (`stacking_highs_le`). The one-hots that `readAnnounced` makes
hold the least and the largest values of the range, so for the range of a capacity each run of `readAnnounced` has a
stack and a bus depth of fewer than 64 coordinates (`stackFits_of_capacity`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout buildLayout tables)

/-- The stack one-hot and the depth one-hot of each run of `Stacking.new` are at most the stack log of the layout. -/
theorem stacking_highs_le {s t : Builder} {memory : OneHot} {heights : List OneHot} {l : Layout}
    (window : LeanVM.Parameters.Whir.minLogStack ≤ l.stackLog)
    (push : l.push.length = (tables.map (·.flushes.push.length)).sum)
    (lowFits : stackTotal l.logBytecode memory.low (heights.map (·.low)) ≤ 2 ^ l.stackLog)
    {st : Stacking} (run : (Stacking.new memory heights l).run s = some (st, t)) :
    st.stack.high ≤ l.stackLog ∧ st.depth.high ≤ l.stackLog := by
  obtain ⟨stackHigh, pushHigh, stack, depth⟩ := stacking_highs push run
  have capped (high : Nat) : log2Ceil (min high (2 ^ l.stackLog)) ≤ l.stackLog :=
    (log2Ceil_le _ _).mpr (Nat.min_le_right _ _)
  have stackLow : log2Ceil (stackTotal l.logBytecode memory.low (heights.map (·.low))) ≤ l.stackLog :=
    (log2Ceil_le _ _).mpr lowFits
  have pushLow : log2Ceil (pushTotal l.logBytecode memory.low (heights.map (·.low))) ≤ l.stackLog :=
    (log2Ceil_le _ _).mpr (Nat.le_trans (Nat.le_of_lt (pushTotal_lt _ _ _)) lowFits)
  rw [stack, depth]
  exact ⟨Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨window, stackLow⟩, Nat.max_le.mpr ⟨window, capped stackHigh⟩⟩,
    Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.zero_le _, pushLow⟩, Nat.max_le.mpr ⟨Nat.zero_le _, capped pushHigh⟩⟩⟩

/-- A one-hot that `announcedSize` makes holds `low` and `high`. -/
private theorem announcedSize_bounds {low high value : Nat} {announced : Val} {s t : Builder} {o : OneHot}
    (run : (announcedSize low high value announced).run s = some (o, t)) : o.low = low ∧ o.high = high := by
  unfold announcedSize at run
  obtain ⟨o', u, made, run⟩ := run_bind run
  obtain ⟨_, _, -, run⟩ := run_bind run
  obtain ⟨_, _, -, run⟩ := run_bind run
  cases run
  obtain ⟨_, _, rfl, -, length⟩ := OneHot.new_bounds made
  exact ⟨rfl, by simp only [OneHot.high]; omega⟩

/-- Each run of `readAnnounced` at the range of a capacity has a stack and a bus depth of fewer than 64 coordinates. -/
theorem stackFits_of_capacity {code : List K} {capacity : Nat} {r : Range} {l : Layout}
    (hc : Range.ofCapacity code capacity = some r) (hr : r.layout code = some l) : StackFits l r := by
  obtain ⟨window, push, lowFits, -⟩ := capacity_stacking_inputs hc hr
  obtain ⟨lowLength, -⟩ := range_window hr
  refine ⟨?_⟩
  rw [readAnnouncedU_form]
  refine WalkReturns.skip _ fun announced => WalkReturns.skip _ fun c => ⟨fun {s b t u a} run => ?_⟩
  rw [show (liftM (sizesOf l r announced c) : Walk _).run t = (do let a ← sizesOf l r announced c; pure (a, t))
    from rfl] at run
  obtain ⟨a', _, run, e⟩ := run_bind run
  cases e
  unfold sizesOf at run
  obtain ⟨memory, _, hMemory, run⟩ := run_bind run
  obtain ⟨_, _, -, run⟩ := run_bind run
  obtain ⟨heights, _, hHeights, run⟩ := run_bind run
  obtain ⟨_, _, -, run⟩ := run_bind run
  obtain ⟨counts, _, hCounts, run⟩ := run_bind run
  cases run
  unfold Counts.new at hCounts
  obtain ⟨stacking, _, hStacking, run⟩ := run_bind hCounts
  obtain ⟨_, _, -, run⟩ := run_bind run
  obtain ⟨_, _, -, run⟩ := run_bind run
  cases run
  have each := mapM_run_forall₂ (P := fun i o => o.low = r.low.tableLogHeights[i]!) (fun i s t o run =>
    (OneHot.new_bounds run).2.2.1) _ hHeights
  have lows : heights.map (·.low) = r.low.tableLogHeights := by
    have length : heights.length = tables.length := by simpa using each.length_eq.symm
    apply List.ext_getElem (by simp [length, lowLength])
    intro i h₁ h₂
    have := each.get (by simpa [length] using h₁) (by simpa using h₁)
    simp only [List.get_eq_getElem, List.getElem_range] at this
    rw [List.getElem_map, this, getElem!_pos _ i h₂]
  rw [← (announcedSize_bounds hMemory).1, ← lows] at lowFits
  have small := stacking_highs_le window.1 push lowFits hStacking
  have top : LeanVM.Parameters.Whir.maxLogStack = 30 := rfl
  dsimp only
  exact ⟨by omega, by omega⟩

/-- The inputs of `stacking_highs_le` hold together at the capacity 27, with the witness of
`stacking_facts_guard`. The range that `Range.ofCapacity` gives at 27 does not reduce in the kernel, so the guard holds
these inputs and not the range. -/
theorem stacking_highs_guard : ∃ (code : List K) (lc l : Layout) (memory : OneHot) (heights : List OneHot),
    buildLayout code 16 (List.replicate 6 (2 ^ 10)) = some lc ∧ l.stackLog = 27 ∧
    LeanVM.Parameters.Whir.minLogStack ≤ l.stackLog ∧ l.push.length = (tables.map (·.flushes.push.length)).sum ∧
    stackTotal l.logBytecode memory.low (heights.map (·.low)) ≤ 2 ^ l.stackLog := by
  obtain ⟨code, lc, l, memory, heights, built, top, window, push, fits, -⟩ := stacking_facts_guard
  exact ⟨code, lc, l, memory, heights, built, top, window.1, push, fits⟩

end VerifierCircuit.Proof
