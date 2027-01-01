module

public import VerifierCircuit.Proof.SizesUAnnouncedPlaceHonest
public import VerifierCircuit.Proof.SizesUAnnouncedPlaceCapacity
public import VerifierCircuit.Proof.StackUPlaceRecords
public import VerifierCircuit.Proof.StackUPlaceFits
public import VerifierCircuit.Proof.SizesUAnnouncedRecords
import VerifierCircuit.Proof.SizesUBlocksBus

/-! # The placements after the size gadget

Each run of `Universal.readAnnounced` at the range of a capacity from an allocated builder gives a stacking whose data
fits `Placements.new` (`NewFits`), whose one-hots have entries, whose push side has four framework blocks before its
tables and whose count side has none (`readAnnouncedU_placeFacts`). So `Placements.new` records after it for any hints,
and its placements fit the bus selectors and the stack basis (`readAnnouncedU_placementsRecords`). From an honest end
builder it leaves an honest builder (`readAnnouncedU_placementsReplay`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout buildLayout tables)

/-- The facts of the stacking of a run of the size gadget that `placements_records`, `placements_replay` and
`placements_fit` take. -/
structure PlaceFacts (l : Layout) (st : Stacking) : Prop where
  fits : NewFits st l
  entries : ∀ (source : Source) (kappa : Kappa), st.kappas[source]? = some kappa → kappa.oneHot.entries ≠ []
  pushFramework : st.sides[0].length - l.push.length = 4
  countFramework : st.sides[1].length ≤ l.count.length

/-- Each run of the size gadget at the range of a capacity from an allocated builder has the facts of `PlaceFacts`,
whatever the hints. -/
theorem readAnnouncedU_placeFacts {code : List K} {cap : Nat} {r : Range} {l : Layout}
    (hc : Range.ofCapacity code cap = some r) (hr : r.layout code = some l) {s b : Builder} {t u : Transcript}
    {counts : Counts} {rows : List (List Val)} (hs : Allocated s) (ht : Ready t s)
    (run : ((Universal.readAnnounced l r).run t).run s = some (((counts, rows), u), b)) :
    PlaceFacts l counts.stacking := by
  have announced := readAnnouncedU_stacking hr hs ht run
  obtain ⟨memory, heights, c, parts, memoryLow, memoryHigh, memoryValue, memoryEntries, lows, highs, values,
    heightsEntries, has, lc, fixed, fitsCap⟩ := announced.parts
  have cLength : c.tableLogHeights.length = tables.length := (fixed_rows_valid fixed).2.1
  obtain ⟨lowLength, highLength, -, memoryAbove, memoryBelow, -, -, -, -, -, window⟩ := class_window hr has cLength
  obtain ⟨push, pull, count, -⟩ := capacity_place_inputs hc hr
  have length : heights.length = tables.length := by
    rw [← cLength, ← values, List.length_map]
  have heightsBetween : ∀ o ∈ heights, o.low ≤ o.value ∧ o.value ≤ o.high := by
    intro o mem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
    have low := List.getElem_of_eq lows (by simpa using hi)
    have value := List.getElem_of_eq values (by simpa using hi)
    have high := List.getElem_of_eq highs (by simpa using hi)
    simp only [List.getElem_map] at low value high
    obtain ⟨-, lowC, highC, -⟩ := window i (length ▸ hi)
    rw [getElem!_pos _ i (by omega)] at lowC highC
    rw [getElem!_pos _ i (by omega)] at lowC highC
    rw [low, value, high]
    exact ⟨lowC, highC⟩
  have classFits : stackTotal l.logBytecode memory.value (heights.map (·.value)) ≤ 2 ^ l.stackLog := by
    rw [memoryValue, values]
    exact (class_stack hr has fixed fitsCap).2
  exact ⟨newFits_of_capacity hc hr parts memoryHigh highs memoryEntries heightsEntries
      ⟨by omega, by omega⟩ heightsBetween classFits ⟨hints b, announced.values (hints b) fun _ _ => rfl⟩,
    kappas_entries parts memoryEntries heightsEntries, pushFramework parts push,
    countFramework parts push pull count⟩

/-- The hypotheses of `newFits_of_parts` on the one-hots and the layout hold together at the capacity 27: a
bytecode of one tuple, one-hots of the single values 16 for the memory and 10 for each table, and the layout of stack
log 27 with the blocks of the stock layout of that class. -/
theorem placeInputs_guard : ∃ (code : List K) (lc l : Layout) (memory : OneHot) (heights : List OneHot),
    buildLayout code 16 (List.replicate 6 (2 ^ 10)) = some lc ∧ l.stackLog = 27 ∧
    memory.entries ≠ [] ∧ (∀ o ∈ heights, o.entries ≠ []) ∧
    (memory.low ≤ memory.value ∧ memory.value ≤ memory.high) ∧
    (∀ o ∈ heights, o.low ≤ o.value ∧ o.value ≤ o.high) ∧
    l.push.length = (tables.map (·.flushes.push.length)).sum ∧
    l.pull.length = (tables.map (·.flushes.pull.length)).sum ∧
    l.count.length = (tables.map (·.countColumns.length)).sum ∧
    stackTotal l.logBytecode memory.value (heights.map (·.value)) ≤ 2 ^ l.stackLog ∧
    (∀ source, (columnKappaSources l.logBytecode).reduceOption.count source *
      2 ^ kappaValue memory.high (heights.map (·.high)) source ≤ 2 ^ l.stackLog) ∧
    ∀ source, ((blockKappaSources l.logBytecode).take (4 + l.push.length)).count source *
      2 ^ kappaValue memory.high (heights.map (·.high)) source ≤ 2 ^ l.stackLog := by
  have built : (buildLayout (List.replicate 16 (0 : K)) 16 (List.replicate 6 (2 ^ 10))).isSome := by decide +kernel
  obtain ⟨lc, hlc⟩ := Option.isSome_iff_exists.mp built
  obtain ⟨logLength, hlog, -, -, -, -, -, -, heights, -, -, bytecode, buses⟩ := buildLayout_parts hlc
  have four : LeanVM.Protocol.Verifier.log2Strict (List.replicate 16 (0 : K)).length = some 4 := by decide +kernel
  rw [four, Option.some_inj] at hlog
  subst hlog
  have ten : lc.tableLogHeights = List.replicate 6 10 := by rw [heights]; decide +kernel
  rw [ten] at buses
  have pushLength : lc.push.length = (tables.map (·.flushes.push.length)).sum := by
    rw [congrArg (·.1.length) buses]
    decide +kernel
  have pullLength : lc.pull.length = (tables.map (·.flushes.pull.length)).sum := by
    rw [congrArg (·.2.1.length) buses]
    decide +kernel
  have countLength : lc.count.length = (tables.map (·.countColumns.length)).sum := by
    obtain ⟨heightsLength, -, -, counts⟩ := stock_heights hlc
    have countFirst : ((fun a => a.1) ∘ fun x : LeanVM.Protocol.Verifier.Table × Nat => (x.1.countColumns.length, x.2))
                                                                                         =
        (·.countColumns.length) ∘ Prod.fst := rfl
    have := congrArg List.length counts
    simp only [List.length_map, groupSizes, List.length_flatMap, List.length_replicate, List.map_map] at this
    rw [this, countFirst, ← List.map_map, List.map_fst_zip (by omega)]
  let single := fun (v : Nat) => (⟨v, v, [Val.constant 0]⟩ : OneHot)
  have values : (List.replicate 6 (single 10)).map (·.value) = List.replicate 6 10 := rfl
  have highs : (List.replicate 6 (single 10)).map (·.high) = List.replicate 6 10 := rfl
  have fits : stackTotal lc.logBytecode 16 (List.replicate 6 10) ≤ 2 ^ 27 := by
    simp only [bytecode, stackTotal_groups, stackGroups]
    decide
  refine ⟨_, lc, { lc with stackLog := 27 }, single 16, List.replicate 6 (single 10), hlc, rfl,
    List.cons_ne_nil _ _, fun o mem => by rw [List.eq_of_mem_replicate mem]; exact List.cons_ne_nil _ _,
    ⟨le_rfl, le_rfl⟩, fun o mem => by rw [List.eq_of_mem_replicate mem]; exact ⟨le_rfl, le_rfl⟩,
    pushLength, pullLength, countLength, by rw [values]; exact fits, fun source => ?_, fun source => ?_⟩
  · rw [highs]
    exact (count_mul_le_sum (fun k => 2 ^ kappaValue 16 (List.replicate 6 10) k) source _).trans fits
  · rw [highs]
    refine (count_mul_le_sum (fun k => 2 ^ kappaValue 16 (List.replicate 6 10) k) source _).trans
      (le_of_lt ((?_ : _ = pushTotal lc.logBytecode 16 (List.replicate 6 10)).trans_lt
        (pushTotal_lt _ _ _)) |>.trans fits)
    simp only [pushTotal, pushLength]

end VerifierCircuit.Proof
