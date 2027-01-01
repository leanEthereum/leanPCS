module

public import VerifierCircuit.Proof.SizesUAnnouncedFactsRuns
public import VerifierCircuit.Proof.SizesUAnnouncedFactsK
public import VerifierCircuit.Proof.FinishUAddressesStack
import Batteries.Control.Lemmas

/-! # The structural facts of each run of the size gadget

Each run of `Universal.readAnnounced` at the range of a capacity has the facts of `AnnouncedRunFacts`
(`readAnnouncedU_runFacts`). The stack and the depth one-hots have an entry. Each table one-hot has an entry and lies
below the depth one-hot. The row bits of a table one-hot are one more than its largest value. The Keccak one-hot and
its `q_keccak` column fit the stack one-hot. The ladder holds the stack, rate and lanes one-hots, and the lanes one-hot
lies between one and `2^initialFold`. From a builder whose cell zero is the constant zero, a run also keeps it and has
its ladder in `K` (`readAnnouncedU_facts`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout tables tableLogFloors opKeccak qkeccakSlotBits)
open LeanVM.Parameters.Whir (initialFold)

/-- The facts of the result of a run of `readAnnounced` that the steps after it take. -/
structure AnnouncedRunFacts (l : Layout) (x : Counts × List (List Val)) : Prop where
  stackLow : 1 ≤ x.1.stacking.stack.low
  stackEntries : x.1.stacking.stack.entries ≠ []
  depthEntries : x.1.stacking.depth.entries ≠ []
  heights : ∀ o ∈ x.1.heights, o.entries ≠ [] ∧ o.high ≤ x.1.stacking.depth.high
  rowLengths : ∀ p ∈ x.2.zip x.1.heights, p.1.length = p.2.high + 1
  count : x.1.heights.length = tables.length
  keccak : ∃ o, x.1.heights[opKeccak]? = some o ∧ o.high = l.tableLogHeights[opKeccak]! ∧ 0 < o.entries.length
  keccakFits : ∀ o ∈ x.1.heights[opKeccak]?, o.high + qkeccakSlotBits ≤ x.1.stacking.stack.high
  ladder : x.1.ladder.stack = x.1.stacking.stack ∧ x.1.ladder.rate = x.1.rate ∧ x.1.ladder.lanes = x.1.stacking.lanes
  lanes : 0 < x.1.ladder.lanes.high ∧ x.1.ladder.lanes.high ≤ 2 ^ initialFold ∧
    x.1.ladder.lanes.value ≤ 2 ^ initialFold

/-- Each run of `rowCount` returns one bit more than the largest value of the height one-hot. -/
theorem rowCount_length (count : Val) (height : OneHot) (floor : Nat) :
    BuildReturns (Universal.rowCount count height floor) (fun bits => bits.length = height.high + 1) := by
  unfold Universal.rowCount
  dsimp only
  refine BuildReturns.skip _ fun _ => (booleansLength _).bind fun bits len => ?_
  simp only [List.length_map, List.length_range] at len
  repeat (first | exact BuildReturns.pure len | refine BuildReturns.skip _ fun _ => ?_ | split)

/-- `ladderOf` returns a ladder of its stack, rate and lanes one-hots. -/
theorem ladderOf_fields (stack rate lanes : OneHot) :
    BuildReturns (ladderOf stack rate lanes)
      (fun ladder => ladder.stack = stack ∧ ladder.rate = rate ∧ ladder.lanes = lanes) := by
  unfold ladderOf Whir.Ladder.new
  refine BuildReturns.skip _ fun _ => ?_
  repeat (first | exact BuildReturns.pure ⟨rfl, rfl, rfl⟩ | refine BuildReturns.skip _ fun _ => ?_)

private theorem rows_zip : ∀ {counts : List Val} {heights : List OneHot} {floors : List Nat} {rows : List (List Val)},
    List.Forall₂ (fun (q : Val × OneHot × Nat) (row : List Val) => row.length = q.2.1.high + 1)
      (counts.zip (heights.zip floors)) rows →
    ∀ p ∈ rows.zip heights, p.1.length = p.2.high + 1
  | [], _, _, _, .nil, _, h => by simp at h
  | _ :: _, [], _, _, .nil, _, h => by simp at h
  | _ :: _, _ :: _, [], _, .nil, _, h => by simp at h
  | _ :: _, _ :: _, _ :: _, _ :: _, .cons first rest, p, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact first
    · exact rows_zip rest p h

/-- The facts of `TopsOf` at one table. -/
private theorem tops_at {r : Range} {heights : List OneHot} (h : TopsOf r heights) {i : Nat} {o : OneHot}
    (ho : heights[i]? = some o) :
    i < tables.length ∧ 0 < o.entries.length ∧ o.high = r.high.tableLogHeights[i]! := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ho
  have e := h.get (h.length_eq ▸ hi) hi
  simp only [List.get_eq_getElem, List.getElem_range] at e
  exact ⟨by simpa using h.length_eq ▸ hi, e⟩

/-- Each run of the size gadget at the range of a capacity has the facts of `AnnouncedRunFacts`. -/
theorem readAnnouncedU_runFacts {code : List K} {cap : Nat} {r : Range} {l : Layout}
    (hc : Range.ofCapacity code cap = some r) (hr : r.layout code = some l) :
    WalkReturns (Universal.readAnnounced l r) (AnnouncedRunFacts l) := by
  obtain ⟨window, push, -, highWithin⟩ := capacity_stacking_inputs hc hr
  have within (i k : Nat) (hi : i < tables.length)
      (mem : (2 + i, k) ∈ (columnKappaSources l.logBytecode).reduceOption) :
      r.high.tableLogHeights[i]! + k ≤ l.stackLog := by
    have := highWithin _ mem
    obtain ⟨-, highLength, -⟩ := range_window hr
    simp only [kappaValue, show 2 + i ≠ 0 by omega, show 2 + i ≠ 1 by omega, ↓reduceIte,
      show 2 + i - 2 = i by omega, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (highLength ▸ hi),
      Option.getD_some] at this
    rwa [getElem!_pos _ _ (highLength ▸ hi)]
  refine ⟨fun {s b t u x} whole => ?_⟩
  have stackLow := (readAnnouncedU_stackLow l r).run whole
  have tops : TopsOf r x.1.heights := (readAnnouncedU_tops l r).run whole
  have keccakTop := (keccakRunsU_of_layout hr).heights.run whole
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
  obtain ⟨rows, _, hRows, run⟩ := run_bind run
  obtain ⟨counts, _, hCounts, run⟩ := run_bind run
  cases run
  rw [counts_form] at hCounts
  obtain ⟨stacking, _, hStacking, run⟩ := run_bind hCounts
  obtain ⟨ladder, _, hLadder, run⟩ := run_bind run
  cases run
  dsimp only at stackLow tops keccakTop ⊢
  obtain ⟨stackEntries, depthEntries, stackFits, depthFits, lanesFits, lanesValue⟩ := stacking_new_runs hStacking
  obtain ⟨sameStack, sameRate, sameLanes⟩ := (ladderOf_fields _ _ _).run hLadder
  have count : heights.length = tables.length := by simpa using tops.length_eq.symm
  have entries : ∀ o ∈ heights, o.entries ≠ [] := fun o mem => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
    exact List.length_pos_iff.mp (tops_at tops (List.getElem?_eq_getElem hi)).2.1
  have lowsOf : HeightsOf r heights := (readAnnouncedU_heights l r).run whole
  obtain ⟨memoryLow, memoryEntries⟩ : memory.low = r.low.logMemory ∧ memory.entries ≠ [] := by
    unfold announcedSize at hMemory
    obtain ⟨o, _, made, run⟩ := run_bind hMemory
    obtain ⟨_, _, -, run⟩ := run_bind run
    obtain ⟨_, _, -, run⟩ := run_bind run
    cases run
    obtain ⟨-, -, low, -, length⟩ := OneHot.new_bounds made
    exact ⟨low, List.ne_nil_of_length_pos (by omega)⟩
  have lows : heights.map (·.low) = r.low.tableLogHeights := by
    obtain ⟨lowLength, -⟩ := range_window hr
    apply List.ext_getElem (by simp [count, lowLength])
    intro i h₁ h₂
    have := lowsOf.get (by simpa [count] using h₁) (by simpa using h₁)
    simp only [List.get_eq_getElem, List.getElem_range] at this
    rw [List.getElem_map, this.1, getElem!_pos _ i h₂]
  have lowFits := (capacity_stacking_inputs hc hr).2.2.1
  rw [← memoryLow, ← lows] at lowFits
  have keccakIndex : opKeccak < heights.length := by rw [count]; decide
  refine ⟨?_, stackEntries, depthEntries, fun o mem => ⟨entries o mem, ?_⟩, ?_, count, ?_, fun o ho => ?_,
    ⟨sameStack, sameRate, sameLanes⟩, ?_⟩
  · exact Nat.le_trans (by decide) stackLow
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
    have ho := List.getElem?_eq_getElem hi
    obtain ⟨it, -, high⟩ := tops_at tops ho
    obtain ⟨k, column⟩ := table_column_source l.logBytecode it
    have fits := within i k it column
    exact depthFits i (push ▸ table_push_source l.logBytecode it) _ ho (entries _ mem) (by omega)
  · exact rows_zip (mapM_run_forall₂ (P := fun (q : Val × OneHot × Nat) (row : List Val) =>
      row.length = q.2.1.high + 1) (fun ⟨c, h, f⟩ _ _ _ run => (rowCount_length c h f).run run) _ hRows)
  · obtain ⟨pos, high⟩ := keccakTop _ (List.getElem?_eq_getElem keccakIndex)
    exact ⟨_, List.getElem?_eq_getElem keccakIndex, high, pos⟩
  · obtain ⟨it, pos, high⟩ := tops_at tops ho
    have fits := within _ _ it (qkeccak_column_source l.logBytecode)
    exact stackFits _ _ (qkeccak_column_source l.logBytecode) o ho (List.length_pos_iff.mp pos) (by omega)
  · rw [sameLanes]
    exact ⟨(lanesFits memoryEntries entries lowFits window.2).1, (lanesFits memoryEntries entries lowFits window.2).2,
      lanesValue⟩

/-- The Keccak one-hot and its `q_keccak` column fit the stack one-hot of each run of the size gadget at the range of
a capacity. -/
theorem readAnnouncedU_keccakFits {code : List K} {cap : Nat} {r : Range} {l : Layout}
    (hc : Range.ofCapacity code cap = some r) (hr : r.layout code = some l) :
    WalkReturns (Universal.readAnnounced l r) fun a =>
      ∀ o ∈ a.1.heights[opKeccak]?, o.high + qkeccakSlotBits ≤ a.1.stacking.stack.high :=
  ⟨fun run => ((readAnnouncedU_runFacts hc hr).run run).keccakFits⟩

/-- The facts of the counts and the end builder of a run of `readAnnounced` that the honest steps after it take. -/
structure ReadAnnouncedFacts (l : Layout) (counts : Counts) (b : Builder) : Prop where
  zero : b.constants[(0 : UInt64)]? = some 0
  stackLow : 1 ≤ counts.stacking.stack.low
  stackEntries : counts.stacking.stack.entries ≠ []
  tops : ∀ o ∈ counts.heights, o.high ≤ counts.stacking.depth.high
  keccak : ∃ o, counts.heights[opKeccak]? = some o ∧ o.high = l.tableLogHeights[opKeccak]! ∧ 0 < o.entries.length
  ladder : counts.ladder.stack = counts.stacking.stack ∧ counts.ladder.rate = counts.rate ∧
    counts.ladder.lanes = counts.stacking.lanes
  inK : ∀ slot ∈ counts.ladder.levels, LeafClaims.InK slot.active ∧ ∀ x ∈ slot.height.entries, LeafClaims.InK x
  lanesPositive : 0 < counts.ladder.lanes.high
  lanesHigh : counts.ladder.lanes.high ≤ 2 ^ initialFold
  lanesValue : counts.ladder.lanes.value ≤ 2 ^ initialFold

/-- Each run of the size gadget at the range of a capacity from a builder whose cell zero is the constant zero has the
facts of `ReadAnnouncedFacts`. -/
theorem readAnnouncedU_facts {code : List K} {cap : Nat} {r : Range} {l : Layout}
    (hc : Range.ofCapacity code cap = some r) (hr : r.layout code = some l) {s b : Builder} {t u : Transcript}
    {counts : Counts} {rows : List (List Val)}
    (run : ((Universal.readAnnounced l r).run t).run s = some (((counts, rows), u), b))
    (zero : s.constants[(0 : UInt64)]? = some 0) : ReadAnnouncedFacts l counts b := by
  have facts := (readAnnouncedU_runFacts hc hr).run run
  obtain ⟨keptZero, inK⟩ := readAnnouncedU_inK l r zero run
  exact ⟨keptZero, facts.stackLow, facts.stackEntries, fun o mem => (facts.heights o mem).2, facts.keccak,
    facts.ladder, inK,
    facts.lanes.1, facts.lanes.2.1, facts.lanes.2.2⟩

end VerifierCircuit.Proof
