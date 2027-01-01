module

public import VerifierCircuit.Proof.AsmUWalkChecked
public import VerifierCircuit.Proof.AsmUClaimPoints
import VerifierCircuit.Proof.AsmUCheckedTail
import Mathlib.Data.List.ReduceOption

/-! # The basis of the walk of a range

The walk facts of the stacked basis that the honest and the records directions of the basis take (`count`, `kept`,
`short`, `zLength` of `stackBasis_replay`). The points of the claims of the bus, the tables and the public memory fit
the top of the stack one-hot of each run of the size gadget at the range of a capacity (`readAnnouncedU_claimSizes`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Compile
open Spec.VerifierCircuit.Universal
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout tables opKeccak buildLayout memory0 columnKappas)

attribute [local instance] lexOrd

/-- The memory columns and the bytecode count column are stacked, with the memory log and the bytecode log. -/
private theorem framework_sources (lb : Nat) :
    (1, 0) ∈ (columnKappaSources lb).reduceOption ∧ (0, lb) ∈ (columnKappaSources lb).reduceOption := by
  have front : (columnKappaSources lb).take 5 = [some (1, 0), some (1, 0), some (1, 0), some (1, 0), some (0, lb)] := by
    simp [columnKappaSources]
    decide
  constructor <;> refine List.reduceOption_mem_iff.mpr (List.mem_of_mem_take (i := 5) ?_) <;> rw [front] <;> simp

/-- The memory placement of a built layout has the memory log as its size. -/
private theorem memory_variables {code : List K} {m : Nat} {rows : List Nat} {L : Layout}
    (built : buildLayout code m rows = some L) : (L.placement memory0).variableCount = m := by
  unfold buildLayout at built
  split at built <;> try contradiction
  split at built <;> try contradiction
  cases built
  have slot : LeanVM.Protocol.Verifier.keccakSlot 0 = none := by decide
  have virtual : 0 ∉ LeanVM.Protocol.Verifier.keccakVirtualColumns := by decide
  simp [Layout.placement, columnKappas, List.getD_eq_getElem?_getD, memory0, slot, virtual]

/-- The top of the stack one-hot of a run of the stacking is at least `minLogStack`, and each stacked column whose
kappa fits the stack log lies below it. -/
private theorem stacking_stacked {s t : Builder} {memory : OneHot} {heights : List OneHot} {l : Layout}
    {st : Stacking} (run : (Stacking.new memory heights l).run s = some (st, t)) :
    LeanVM.Parameters.Whir.minLogStack ≤ st.stack.high ∧ ∀ source ∈ (columnKappaSources l.logBytecode).reduceOption,
      ∃ o, KappaShape memory heights source o ∧ (o.high ≤ l.stackLog → o.high ≤ st.stack.high) := by
  unfold Stacking.new at run
  dsimp only at run
  simp only [guard] at run
  split at run
  swap
  · simp [StateT.run_failure] at run
  simp only [StateT.run_bind, StateT.run_pure] at run
  obtain ⟨_, e, run⟩ := Option.bind_eq_some_iff.mp run
  cases e
  obtain ⟨⟨order, t1⟩, hOrder, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨⟨⟨stackedBlocks, stackTotal', pushBlocks, busTotal, countBlocks⟩, order'⟩, t2⟩, hLay, run⟩ :=
    Option.bind_eq_some_iff.mp run
  obtain ⟨⟨⟨r1, o1⟩, u1⟩, h1, hLay⟩ := Option.bind_eq_some_iff.mp hLay
  obtain ⟨⟨⟨r2, o2⟩, u2⟩, -, hLay⟩ := Option.bind_eq_some_iff.mp hLay
  obtain ⟨⟨⟨r3, o3⟩, u3⟩, -, hLay⟩ := Option.bind_eq_some_iff.mp hLay
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hLay
  obtain ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, rfl⟩ := hLay
  obtain ⟨⟨⟨stack, bits⟩, t3⟩, hStack, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, -, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, -, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, -, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, -, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, -, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, -, run⟩ := Option.bind_eq_some_iff.mp run
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at run
  obtain ⟨rfl, rfl⟩ := run
  dsimp only at hOrder h1 hStack ⊢
  have high := logSize_high hStack
  obtain ⟨sizes, found, -, total⟩ := layOut_totals _ h1
  dsimp only at high total
  refine ⟨by omega, fun source mem => ?_⟩
  obtain ⟨o, mem', ho⟩ := forall₂_mem found.flip mem
  obtain ⟨kappa, hk, rfl⟩ := Option.map_eq_some_iff.mp ho
  refine ⟨kappa.oneHot, order_new_shape hOrder _ kappa hk, fun fits => ?_⟩
  have := le_log2Ceil (le_min (List.le_sum_of_mem (List.mem_map_of_mem (f := fun o : OneHot => 2 ^ o.high) mem'))
    (Nat.pow_le_pow_right (by decide) fits))
  rw [high, total]
  omega

/-- The points of the claims of the bus, the tables and the public memory fit the top of the stack one-hot of each
run of the size gadget at the range of a capacity. -/
theorem readAnnouncedU_claimSizes {code : List K} {cap : Nat} {r : Range} {l : Layout}
    (hc : Range.ofCapacity code cap = some r) (hr : r.layout code = some l) :
    WalkReturns (Universal.readAnnounced l r) (fun x => 0 < x.1.memory.entries.length ∧
      x.1.memory.high ≤ x.1.stacking.stack.high ∧
      l.logBytecode ≤ x.1.stacking.stack.high ∧ (∀ o ∈ x.1.heights, o.high ≤ x.1.stacking.stack.high) ∧
      1 ≤ x.1.stacking.stack.high ∧
      (l.placement LeanVM.Protocol.Verifier.memory0).variableCount ≤ x.1.stacking.stack.high) := by
  obtain ⟨-, -, -, highWithin⟩ := capacity_stacking_inputs hc hr
  obtain ⟨-, highLength, -⟩ := range_window hr
  obtain ⟨-, -, -, -, high, built, layout⟩ := range_layout_facts hr
  have memoryPlace : (l.placement memory0).variableCount = r.high.logMemory := by
    have size := memory_variables built
    rw [layout]
    exact size
  refine ⟨fun {s b t u x} whole => ?_⟩
  have tops : TopsOf r x.1.heights := (readAnnouncedU_tops l r).run whole
  have run := whole
  rw [readAnnouncedU_form, StateT.run_bind] at run
  obtain ⟨⟨⟨announced, t₁⟩, s₁⟩, -, run⟩ := Option.bind_eq_some_iff.mp run
  dsimp only at run
  rw [StateT.run_bind] at run
  obtain ⟨⟨⟨c, t₂⟩, s₂⟩, -, run⟩ := Option.bind_eq_some_iff.mp run
  dsimp only at run
  rw [show (liftM (sizesOf l r announced c) : Walk _).run t₂ = (do let a ← sizesOf l r announced c; pure (a, t₂))
    from rfl] at run
  obtain ⟨a', _, run, e⟩ := run_bind run
  cases e
  unfold sizesOf at run
  obtain ⟨memory, _, hMemory, run⟩ := run_bind run
  obtain ⟨_, _, -, run⟩ := run_bind run
  obtain ⟨heights, _, -, run⟩ := run_bind run
  obtain ⟨rows, _, -, run⟩ := run_bind run
  obtain ⟨counts, _, hCounts, run⟩ := run_bind run
  cases run
  rw [counts_form] at hCounts
  obtain ⟨stacking, _, hStacking, run⟩ := run_bind hCounts
  obtain ⟨ladder, _, -, run⟩ := run_bind run
  cases run
  dsimp only at tops ⊢
  obtain ⟨floor, sources⟩ := stacking_stacked hStacking
  obtain ⟨memoryHigh, memoryEntries⟩ : memory.high = r.high.logMemory ∧ 0 < memory.entries.length := by
    unfold announcedSize at hMemory
    obtain ⟨o, _, made, run⟩ := run_bind hMemory
    obtain ⟨_, _, -, run⟩ := run_bind run
    obtain ⟨_, _, -, run⟩ := run_bind run
    cases run
    obtain ⟨lowValue, valueHigh, low, -, length⟩ := OneHot.new_bounds made
    exact ⟨by simp only [OneHot.high]; omega, by omega⟩
  obtain ⟨memorySource, bytecodeSource⟩ := framework_sources l.logBytecode
  have memoryFits : memory.high ≤ stacking.stack.high := by
    obtain ⟨o, shape, le⟩ := sources _ memorySource
    have fit := highWithin _ memorySource
    simp only [kappaValue, one_ne_zero, ↓reduceIte, Nat.add_zero] at fit
    simp only [KappaShape, one_ne_zero, ↓reduceIte, Option.some.injEq, exists_eq_left', Nat.add_zero] at shape
    subst shape
    exact le (memoryHigh ▸ fit)
  have bytecodeFits : l.logBytecode ≤ stacking.stack.high := by
    obtain ⟨o, shape, le⟩ := sources _ bytecodeSource
    have fit := highWithin _ bytecodeSource
    simp only [kappaValue, ↓reduceIte, Nat.zero_add] at fit
    simp only [KappaShape, ↓reduceIte] at shape
    have top : o.high = l.logBytecode := by
      simp only [OneHot.high]
      omega
    exact top ▸ le (top ▸ fit)
  have heightsFit : ∀ o ∈ heights, o.high ≤ stacking.stack.high := by
    intro o mem
    obtain ⟨-, -, stackFits, -⟩ := stacking_new_runs hStacking
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
    have it : i < tables.length := by simpa using tops.length_eq ▸ hi
    have top := tops.get (by simpa using it) hi
    simp only [List.get_eq_getElem, List.getElem_range] at top
    obtain ⟨k, column⟩ := table_column_source l.logBytecode it
    have fit := highWithin _ column
    simp only [kappaValue, show 2 + i ≠ 0 by omega, show 2 + i ≠ 1 by omega, ↓reduceIte,
      show 2 + i - 2 = i by omega, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (highLength ▸ it),
      Option.getD_some] at fit
    rw [← getElem!_pos _ _ (highLength ▸ it), ← top.2] at fit
    exact (Nat.le_add_right _ k).trans (stackFits i k column _ (List.getElem?_eq_getElem hi)
      (List.length_pos_iff.mp top.1) fit)
  refine ⟨memoryEntries, memoryFits, bytecodeFits, heightsFit, ?_, ?_⟩
  · exact Nat.le_trans (by decide) floor
  · rw [memoryPlace, ← memoryHigh]
    exact memoryFits

end VerifierCircuit.Proof
