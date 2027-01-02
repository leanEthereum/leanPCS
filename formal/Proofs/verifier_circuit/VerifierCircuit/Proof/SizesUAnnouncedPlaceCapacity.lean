module

public import VerifierCircuit.Proof.SizesUAnnouncedPlaceFits
public import VerifierCircuit.Proof.SizesUAnnouncedPlaceColumns
import VerifierCircuit.Proof.SizesUStacking

/-! # The inputs of the fits of the placements at the range of a capacity

The layout of the range of a capacity has the push, pull and count blocks of the tables, and each source of the stack
and of the push side at its count and its value in the largest class fits the stack log (`capacity_place_inputs`).
So a stacking with its parts at the largest one-hots of the range has the data that `Placements.new` needs
(`newFits_of_capacity`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout buildLayout gpow tables tableLogFloors)

attribute [local instance] lexOrd

/-- The layout of an admitted range has the pull and the count blocks of the tables. -/
private theorem range_layout_sides {r : Range} {code : List K} {l : Layout} (hr : r.layout code = some l) :
    l.pull.length = (tables.map (·.flushes.pull.length)).sum ∧
      l.count.length = (tables.map (·.countColumns.length)).sum := by
  obtain ⟨_, -, -, -, highLayout, highBuilt, rfl⟩ := range_layout_facts hr
  obtain ⟨_, _, -, -, -, -, -, rowsLength, heights, -, -, -, blocks⟩ := buildLayout_parts highBuilt
  have lengths : highLayout.tableLogHeights.length ≤ (r.high.tableLogHeights.map (2 ^ ·)).length := by
    rw [heights]; simp
  obtain ⟨-, pullGroups, countGroups⟩ := busBlocks_groups _ _ lengths
  have pulls := congrArg (·.2.1) blocks
  have counts := congrArg (·.2.2) blocks
  have pullLength := congrArg List.length pullGroups
  have countLength := congrArg List.length countGroups
  simp only [List.length_map] at pulls counts pullLength countLength
  have heightsLength : highLayout.tableLogHeights.length = tables.length := by
    rw [heights]; simp only [List.length_zipWith, List.length_map] at rowsLength ⊢
    rw [rowsLength]; decide
  have pullFirst : ((fun a => a.1) ∘ fun x : LeanVM.Protocol.Verifier.Table × Nat => (x.1.flushes.pull.length, x.2)) =
      (·.flushes.pull.length) ∘ Prod.fst := rfl
  have countFirst : ((fun a => a.1) ∘ fun x : LeanVM.Protocol.Verifier.Table × Nat => (x.1.countColumns.length, x.2)) =
      (·.countColumns.length) ∘ Prod.fst := rfl
  constructor
  · simp only [pulls, pullLength, groupSizes, List.length_flatMap, List.length_replicate, List.map_map]
    rw [pullFirst, ← List.map_map, List.map_fst_zip (by omega)]
  · simp only [counts, countLength, groupSizes, List.length_flatMap, List.length_replicate, List.map_map]
    rw [countFirst, ← List.map_map, List.map_fst_zip (by omega)]

/-- In the range of a capacity, the value of each source in the largest class is its value in a class that fits the
capacity. That class is the class at the floors for a constant source, and the class at the floors elsewhere for the
memory and for each table. -/
private theorem capacity_class {code : List K} {capacity : Nat} {r : Range} {l : Layout}
    (hc : Range.ofCapacity code capacity = some r) (hr : r.layout code = some l) (source : Source) :
    ∃ c : Shape, ((c.layout code).any fun x => decide (x.stackLog ≤ r.capacity)) = true ∧
      kappaValue r.high.logMemory r.high.tableLogHeights source = kappaValue c.logMemory c.tableLogHeights source := by
  obtain ⟨_, ⟨lowLayout, lowFixed, lowCap⟩, -⟩ := range_layout_facts hr
  have lowFits : ((r.low.layout code).any fun x => decide (x.stackLog ≤ r.capacity)) = true := by
    simp [lowFixed, lowCap]
  have floors : tableLogFloors.length = tables.length := by decide
  unfold Range.ofCapacity at hc
  simp only [guard, bind] at hc
  obtain ⟨_, h₁, hc⟩ := Option.bind_eq_some_iff.mp hc
  split_ifs at h₁ with window
  obtain ⟨M, hM, hc⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨HS, hHS, hc⟩ := Option.bind_eq_some_iff.mp hc
  cases hc
  by_cases zero : source.1 = 0
  · exact ⟨_, lowFits, by simp [kappaValue, zero]⟩
  by_cases one : source.1 = 1
  · exact ⟨_, last_passes hM, by simp [kappaValue, one]⟩
  have each := mapM_forall₂ hHS
  have hsLength : HS.length = tables.length := by simpa using each.length_eq.symm
  by_cases inside : source.1 - 2 < tables.length
  · have at_ := (List.forall₂_iff_get.mp each).2 (source.1 - 2) (by simpa using inside) (by omega)
    simp only [List.get_eq_getElem, List.getElem_range] at at_
    refine ⟨_, last_passes at_, ?_⟩
    simp only [kappaValue, zero, one, ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_set_self (by omega : source.1 - 2 < tableLogFloors.length), Option.getD_some,
      List.getElem?_eq_getElem (by omega : source.1 - 2 < HS.length)]
  · refine ⟨_, lowFits, ?_⟩
    simp only [kappaValue, zero, one, ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega : tableLogFloors.length ≤ source.1 - 2),
      List.getElem?_eq_none (by omega : HS.length ≤ source.1 - 2)]

/-- The layout of the range of a capacity has the push, pull and count blocks of the tables. Each source of the stack
and of the push side at its count and its value in the largest class fits the stack log, because a class that fits
the capacity has that value and the largest class fits its own stack log. -/
theorem capacity_place_inputs {code : List K} {capacity : Nat} {r : Range} {l : Layout}
    (hc : Range.ofCapacity code capacity = some r) (hr : r.layout code = some l) :
    l.push.length = (tables.map (·.flushes.push.length)).sum ∧
      l.pull.length = (tables.map (·.flushes.pull.length)).sum ∧
      l.count.length = (tables.map (·.countColumns.length)).sum ∧
      (∀ source, (columnKappaSources l.logBytecode).reduceOption.count source *
        2 ^ kappaValue r.high.logMemory r.high.tableLogHeights source ≤ 2 ^ l.stackLog) ∧
      ∀ source, ((blockKappaSources l.logBytecode).take (4 + l.push.length)).count source *
        2 ^ kappaValue r.high.logMemory r.high.tableLogHeights source ≤ 2 ^ l.stackLog := by
  obtain ⟨-, push, -⟩ := range_layout_window hr
  obtain ⟨pull, count⟩ := range_layout_sides hr
  have highLength := (range_window hr).2.1
  obtain ⟨_, -, -, -, highLayout, highBuilt, rfl⟩ := range_layout_facts hr
  obtain ⟨_, -, -, -, -, -, -, -, highHeights, -⟩ := buildLayout_parts highBuilt
  have floors : tableLogFloors.length = tables.length := by decide
  have highBelow : ∀ i, r.high.tableLogHeights.getD i 0 ≤ highLayout.tableLogHeights.getD i 0 :=
    getD_le highLength (by rw [highHeights]; simp [highLength, floors]) fun i hi => by
      rw [getElem!_pos _ i (by omega), getElem!_pos _ i (by rw [highHeights]; simp [highLength, floors]; omega)]
      simp only [highHeights, List.getElem_zipWith, List.getElem_map]
      exact le_max_of_le_left (le_log2Ceil (Nat.le_refl _))
  -- A list of sources whose total is at most the stack of each class fits the stack log at each count.
  have runs : ∀ sources : List Source, (∀ m hs, (sources.map fun s => 2 ^ kappaValue m hs s).sum ≤
      stackTotal highLayout.logBytecode m hs) → ∀ source, sources.count source *
        2 ^ kappaValue r.high.logMemory r.high.tableLogHeights source ≤ 2 ^ min highLayout.stackLog r.capacity := by
    intro sources below source
    have fitsAt : ∀ m hs k, stackTotal highLayout.logBytecode m hs ≤ 2 ^ k →
        sources.count source * 2 ^ kappaValue m hs source ≤ 2 ^ k := fun m hs k fits =>
      (count_mul_le_sum _ source sources).trans ((below m hs).trans fits)
    have highFits := fitsAt _ _ _ (built_fits highBuilt)
    have highMono := Nat.mul_le_mul_left (sources.count source)
      (Nat.pow_le_pow_right Nat.two_pos (kappaValue_mono (Nat.le_refl r.high.logMemory) highBelow source))
    obtain ⟨c, cFits, same⟩ := capacity_class hc hr source
    obtain ⟨lc, hlc, small⟩ : ∃ lc, c.layout code = some lc ∧ lc.stackLog ≤ r.capacity := by
      cases h : c.layout code with
      | none => simp [h] at cFits
      | some lc => exact ⟨lc, rfl, by simpa [h] using cFits⟩
    obtain ⟨built, heights, -⟩ := fixed_facts hlc
    have classFits := built_fits built
    rw [built_bytecode built highBuilt, heights] at classFits
    have capFits := (fitsAt _ _ _ classFits).trans (Nat.pow_le_pow_right (by decide) small)
    rw [← same] at capFits
    rcases Nat.le_total highLayout.stackLog r.capacity with h | h
    · rw [Nat.min_eq_left h]
      exact highMono.trans highFits
    · rw [Nat.min_eq_right h]
      exact capFits
  refine ⟨push, pull, count, runs _ fun _ _ => Nat.le_refl _, ?_⟩
  rw [push]
  exact runs _ fun m hs => (pushTotal_lt highLayout.logBytecode m hs).le

/-- A stacking with its parts at the largest one-hots of the range of a capacity has the data that `Placements.new`
needs, where its one-hots have entries and hold their values in their ranges, its class fits the stack log, and its
powers read their honest values. -/
theorem newFits_of_capacity {code : List K} {capacity : Nat} {r : Range} {l : Layout}
    (hc : Range.ofCapacity code capacity = some r) (hr : r.layout code = some l) {memory : OneHot}
    {heights : List OneHot} {st : Stacking} (parts : StackingParts memory heights l st)
    (memoryHigh : memory.high = r.high.logMemory) (heightsHigh : heights.map (·.high) = r.high.tableLogHeights)
    (memoryEntries : memory.entries ≠ []) (heightsEntries : ∀ o ∈ heights, o.entries ≠ [])
    (memoryBetween : memory.low ≤ memory.value ∧ memory.value ≤ memory.high)
    (heightsBetween : ∀ o ∈ heights, o.low ≤ o.value ∧ o.value ≤ o.high)
    (classFits : stackTotal l.logBytecode memory.value (heights.map (·.value)) ≤ 2 ^ l.stackLog)
    (values : ∃ w, StackingHonest w st ∧
      ∀ (c : Nat) (b : Block), st.columns[c]? = some (some b) → eval w b.power = gpow b.index) :
    NewFits st l := by
  obtain ⟨push, pull, count, stackRuns, pushRuns⟩ := capacity_place_inputs hc hr
  rw [← memoryHigh, ← heightsHigh] at stackRuns pushRuns
  exact newFits_of_parts parts memoryEntries heightsEntries memoryBetween heightsBetween push pull count classFits
    stackRuns pushRuns values

end VerifierCircuit.Proof
