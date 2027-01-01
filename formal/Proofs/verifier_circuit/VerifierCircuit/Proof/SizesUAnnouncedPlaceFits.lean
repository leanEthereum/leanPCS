module

public import VerifierCircuit.Proof.SizesUAnnouncedPlaceRuns
public import VerifierCircuit.Proof.StackUPlaceReplay
import VerifierCircuit.Proof.SizesUAnnouncedPlaceColumns
import VerifierCircuit.Proof.SizesUBlocksBus
import VerifierCircuit.Proof.SizesUStacking
import Mathlib.Data.List.ReduceOption

/-! # The parts of a stacking fit its placements

A stacking with the parts of `StackingParts` and the honest values of its powers has the data that `Placements.new`
needs (`newFits_of_parts`). The memory and the heights hold their values in their ranges, the layout has the blocks of
the tables, the class fits the stack, and each source of the stack and of the push side at its count and its largest
size fits the stack.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout gpow keccakSlot opKeccak qkeccak qkeccakSlotBits tables)

attribute [local instance] lexOrd

/-- A stacking with its parts and the honest values of its powers has the data that `Placements.new` needs. The
memory and each height have an entry and hold their values between their least and largest values. The layout has the
push, pull and count blocks of the tables. The class fits `2^stackLog`, and so does each source of the stack and of
the push side at its count and the largest value of its kappa. -/
theorem newFits_of_parts {memory : OneHot} {heights : List OneHot} {l : Layout} {st : Stacking}
    (parts : StackingParts memory heights l st) (memoryEntries : memory.entries ≠ [])
    (heightsEntries : ∀ o ∈ heights, o.entries ≠ [])
    (memoryBetween : memory.low ≤ memory.value ∧ memory.value ≤ memory.high)
    (heightsBetween : ∀ o ∈ heights, o.low ≤ o.value ∧ o.value ≤ o.high)
    (push : l.push.length = (tables.map (·.flushes.push.length)).sum)
    (pull : l.pull.length = (tables.map (·.flushes.pull.length)).sum)
    (count : l.count.length = (tables.map (·.countColumns.length)).sum)
    (classFits : stackTotal l.logBytecode memory.value (heights.map (·.value)) ≤ 2 ^ l.stackLog)
    (stackRuns : ∀ source, (columnKappaSources l.logBytecode).reduceOption.count source *
      2 ^ kappaValue memory.high (heights.map (·.high)) source ≤ 2 ^ l.stackLog)
    (pushRuns : ∀ source, ((blockKappaSources l.logBytecode).take (4 + l.push.length)).count source *
      2 ^ kappaValue memory.high (heights.map (·.high)) source ≤ 2 ^ l.stackLog)
    (values : ∃ w, StackingHonest w st ∧
      ∀ (c : Nat) (b : Block), st.columns[c]? = some (some b) → eval w b.power = gpow b.index) :
    NewFits st l := by
  obtain ⟨w, honest, columnValues⟩ := values
  obtain ⟨blocks, total, byColumn, rest, qk, height, laid, hrun, hqk, hheight, columns, stackHigh, -⟩ :=
    parts.stacked
  obtain ⟨pushTotal', laidPush, depthHigh, -⟩ := parts.push
  obtain ⟨countTotal', laidCount⟩ := parts.count
  obtain ⟨stacked, qkColumn, qkMem, qkKappa, slots⟩ := columns_blocks laid hrun hqk columns
  have between := kappas_between parts memoryEntries heightsEntries memoryBetween heightsBetween
  have step : ∀ (source : Source) (kappa : Kappa), st.kappas[source]? = some kappa → kappa.step ≠ .constant 1 :=
    fun source kappa found e => Pins.Front.gpow_two_pow_ne_one kappa.oneHot.value
      (by rw [← honest.steps source kappa found, e, eval_constant])
  have facts := fun source kappa (found : st.kappas[source]? = some kappa) =>
    And.intro (between source kappa found).1 (And.intro (between source kappa found).2.1 (step source kappa found))
  have valueHigh := fun source kappa (found : st.kappas[source]? = some kappa) => (between source kappa found).2.1
  have highs : ∀ (source : Source) (kappa : Kappa), st.kappas[source]? = some kappa →
      2 ^ kappa.oneHot.high ≤ 2 ^ kappaValue memory.high (heights.map (·.high)) source :=
    fun source kappa found => Nat.pow_le_pow_right (by decide) (kappaShape_bounds (parts.shape source kappa found)).2
  -- The stack, where the stack one-hot covers the total and each source.
  have stackTop : log2Ceil (min total.high (2 ^ l.stackLog)) ≤ st.stack.high := by
    rw [stackHigh]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have stackBelow : total.value ≤ 2 ^ st.stack.high :=
    le_two_pow (le_min (laidOut_value_le laid valueHigh) ((laidOut_value laid _ parts.values).trans_le classFits))
      stackTop
  have stackHighs := fun source kappa (found : st.kappas[source]? = some kappa) =>
    le_two_pow (le_min (laidOut_count_le laid found)
      ((Nat.mul_le_mul_left _ (highs source kappa found)).trans (stackRuns source))) stackTop
  -- The push side, smaller than the stack, and the count side, smaller than the push side.
  have pairs : (tables.map (·.flushes.pull.length)).sum = (tables.map (·.flushes.push.length)).sum := by
    decide +kernel
  have pushSides : (blockKappaSources l.logBytecode).take (4 + l.push.length) =
      [(0, 0), (0, 1), (1, 0), (0, l.logBytecode)] ++ tableSources (·.flushes.push.length) := by
    rw [push]
    exact pushSources _
  have countSides : ((blockKappaSources l.logBytecode).drop (4 + l.push.length)).drop (4 + l.pull.length) =
      tableSources (·.countColumns.length) := by
    rw [push, pull, pairs]
    exact countSources _
  have depthTop : log2Ceil (min pushTotal'.high (2 ^ l.stackLog)) ≤ st.depth.high := by
    rw [depthHigh]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have pushValue : pushTotal'.value < 2 ^ l.stackLog := by
    have := pushTotal_lt l.logBytecode memory.value (heights.map (·.value))
    rw [pushTotal, ← push, ← laidOut_value laidPush _ parts.values] at this
    exact Nat.lt_of_lt_of_le this classFits
  have pushBelow : pushTotal'.value ≤ 2 ^ st.depth.high :=
    le_two_pow (le_min (laidOut_value_le laidPush valueHigh) pushValue.le) depthTop
  have pushHighs := fun source kappa (found : st.kappas[source]? = some kappa) =>
    le_two_pow (le_min (laidOut_count_le laidPush found)
      ((Nat.mul_le_mul_left _ (highs source kappa found)).trans (pushRuns source))) depthTop
  have countBelow : countTotal'.value ≤ 2 ^ st.depth.high := by
    refine le_trans ?_ pushBelow
    rw [(laidOut_weights laidCount).1, (laidOut_weights laidPush).1, countSides, pushSides, List.map_append,
      List.sum_append]
    exact (tableSources_le _ _ _ countColumns_le_push).trans (Nat.le_add_left _ _)
  have countHighs : ∀ (source : Source) (kappa : Kappa), st.kappas[source]? = some kappa →
      (((blockKappaSources l.logBytecode).drop (4 + l.push.length)).drop (4 + l.pull.length)).count source *
        2 ^ kappa.oneHot.high ≤ 2 ^ st.depth.high := by
    intro source kappa found
    have less := tableSources_le (fun x => if x = source then 1 else 0) _ _ countColumns_le_push
    rw [count_sum, count_sum] at less
    refine le_trans (Nat.mul_le_mul_right _ ?_) (pushHighs source kappa found)
    rw [countSides, pushSides, List.count_append]
    omega
  -- The `KECCAK` kappas of `q_keccak` and of its slots.
  obtain ⟨kq, hkq, qkAligned, qkFits⟩ := laidOut_block laid qkMem
  have kqShape := keccak_shape hheight (parts.shape _ kq (qkKappa ▸ hkq))
  obtain ⟨ks, hks⟩ := laidOut_found laidPush (by rw [push]; exact table_push_source _ (t := opKeccak) (by decide))
  have ksShape := keccak_shape hheight (parts.shape _ ks hks)
  have heightLength := List.length_pos_iff.mpr (heightsEntries height (List.mem_of_getElem? hheight))
  have kqHigh : kq.oneHot.high ≤ st.stack.high := by
    have count := List.count_pos_iff.mpr (show qk.kappa ∈ (columnKappaSources l.logBytecode).reduceOption from
      laid.1 ▸ List.mem_map_of_mem qkMem)
    exact (Nat.pow_le_pow_iff_right (by decide)).mp
      ((Nat.le_mul_of_pos_left _ count).trans (stackHighs _ kq hkq))
  refine ⟨between, ⟨qk, qkColumn⟩, ?_, fun constants x hx => ?_, fun _ => ⟨fun qk' hqk' => ?_, fun x hx => ?_⟩,
    runFits_of_laidOut laidPush facts (fun b hb cells => constant_of_eval cells (honest.sides 0 b hb)) pushBelow
      pushHighs,
    runFits_of_laidOut laidCount facts (fun b hb cells => constant_of_eval cells (honest.sides 1 b hb)) countBelow
      countHighs, ?_⟩
  · rw [stacked]
    exact runFits_of_laidOut laid facts
      (fun b hb cells => constant_of_eval cells (honest.stack b (stacked ▸ hb))) stackBelow stackHighs
  · obtain ⟨slot, hslot, hcolumn, hkappa, hindex⟩ := slots x hx
    refine ⟨constant_of_eval (constants x hx) (columnValues _ _ hcolumn), ?_, ks, hkappa ▸ hks⟩
    have kqValue : kq.oneHot.value = height.value + qkeccakSlotBits := by rw [kqShape]
    rw [kqValue, Nat.pow_add] at qkFits
    have := Nat.mul_lt_mul_of_pos_right (keccakSlot_lt hslot) (Nat.two_pow_pos height.value)
    have := Nat.mul_comm (2 ^ height.value) (2 ^ qkeccakSlotBits)
    rw [hindex]
    omega
  · obtain rfl : qk' = qk := by simpa using hqk'.symm.trans qkColumn
    refine ⟨kq, hkq, (between _ _ hkq).1, (between _ _ hkq).2.1, step _ _ hkq, ?_, ?_, qkAligned, ?_⟩
    · simpa [show log2Ceil 1 = 0 by decide] using kqHigh
    · have := Nat.two_pow_pos kq.oneHot.value
      omega
    · intro j b hb
      cases j with
      | zero =>
        cases hb
        simp
      | succ j => simp at hb
  · obtain ⟨-, -, -, hkappa, -⟩ := slots x hx
    refine ⟨ks, hkappa ▸ hks, ?_⟩
    rw [kqShape] at kqHigh
    rw [ksShape]
    simp only [OneHot.high] at kqHigh ⊢
    omega
  · have pushLength := congrArg List.length laidPush.1
    have countLength := congrArg List.length laidCount.1
    rw [List.length_map, pushSides] at pushLength
    rw [List.length_map, countSides, tableSources_length] at countLength
    simp only [List.length_append, tableSources_length, List.length_cons, List.length_nil] at pushLength
    omega

end VerifierCircuit.Proof
