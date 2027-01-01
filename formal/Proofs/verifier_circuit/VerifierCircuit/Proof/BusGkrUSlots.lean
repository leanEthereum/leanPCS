module

public import VerifierCircuit.Proof.RingSwitchUWindow
public import LeanPCS.Spec.VerifierCircuit.Universal.Bus

/-! # The layer slots of the bus GKR at a depth that is data

At the indicator of the bus depth `d` of the class, the parity selector of `GkrSlots.new` reads as the parity of `d`
and the selector of slot `i + 1` as the mask at `2 (i + 1)`, that is `[2 (i + 1) < d]` (`gkrSlots_checked`). The
recording succeeds for each one-hot with an entry (`gkrSlots_replay`).
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit
open LeanPCS.Spec.VerifierCircuit.Universal (GkrSlots)

/-- The slot selectors read as those of the bus depth `d`. The parity selector reads as the parity of `d`, and slot
`i + 1` is active when `2 (i + 1) < d`. -/
def SlotsAt (w : Word → UInt64) (slots : GkrSlots) (d : Nat) : Prop :=
  eval w slots.even = (if d % 2 = 0 then 1 else 0) ∧
    ∀ i (h : i < slots.active.length), eval w slots.active[i] = if 2 * (i + 1) < d then 1 else 0

/-- The shape of the slots and their bounds. -/
def SlotsBound (o : OneHot) (slots : GkrSlots) (b : Builder) : Prop :=
  slots.depth = o.high ∧ slots.active.length = (o.high + 1) / 2 - 1 ∧ ValBound slots.even b ∧
    ∀ x ∈ slots.active, ValBound x b

private theorem indicator_sum (n k : Nat) (hk : k < n) : (indicator n k).sum = 1 := by
  rw [indicator, List.sum_map_ite_eq, List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr hk)]
  simp

/-- At the indicator of `k`, the slots read as those of the depth `low + k`. -/
theorem gkrSlots_checked {s : Builder} (hs : Allocated s) (o : OneHot) (ho : ∀ x ∈ o.entries, ValBound x s) :
    Checked s (GkrSlots.new o) (SlotsBound o)
      (fun w slots => ∀ k ≤ o.high - o.low, o.entries.map (eval w) = indicator (o.high - o.low + 1) k →
        SlotsAt w slots (o.low + k)) := by
  unfold GkrSlots.new
  refine Checked.seq (mask_checked hs o ho) fun below t ht st hb => ?_
  refine Checked.seq (select_checked ht o _ (fun x hx => valBound_grow (ho x hx) st) fun v hv => ?_)
    fun even u hu tu he => ?_
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
    exact constant_bound _ _
  refine Checked.pure hu ⟨rfl, by simp, he, fun x hx => ?_⟩ fun w _ select mask k hk values => ?_
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    exact valBound_grow (listBound_index hb _) tu
  have count : o.entries.length = o.high - o.low + 1 := by simpa [indicator] using congrArg List.length values
  have high : o.high = o.low + o.entries.length - 1 := rfl
  have oneHot : OneHotAt w o (o.low + k) := ⟨by omega, by omega, by rw [values, count, Nat.add_sub_cancel_left]⟩
  have read (j : Nat) (hj : j < below.length) : eval w below[j] = if j < o.low + k then 1 else 0 := by
    have := List.getElem_of_eq (mask.trans oneHot.mask) (by simpa using hj)
    rw [List.getElem_map] at this
    simpa [maskValues] using this
  have size : below.length = o.high := by simpa [maskValues] using congrArg List.length (mask.trans oneHot.mask)
  have width : o.high + 1 - o.low = o.high - o.low + 1 := by omega
  refine ⟨?_, fun i hi => ?_⟩
  · rw [select (by rw [values]; exact indicator_sum _ _ (by omega)),
      weighted_indicator w _ _ k (by simpa [width] using values) (by simp; omega), List.getElem_map,
      List.getElem_range', Nat.one_mul, eval_constant]
  · simp only [List.length_map, List.length_drop, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_drop, List.getElem_range]
    rw [getElem!_pos below _ (by omega), read _ (by omega)]
    split_ifs <;> first | rfl | omega

/-- The recording of the slots succeeds for a one-hot with an entry. -/
theorem gkrSlots_replay {s : Builder} (hs : Allocated s) (o : OneHot) (ho : ∀ x ∈ o.entries, ValBound x s)
    (nonempty : o.entries ≠ []) : Replay s (GkrSlots.new o) (SlotsBound o) := by
  have count : o.high + 1 - o.low = o.entries.length := by
    have := List.length_pos_iff.mpr nonempty; unfold OneHot.high; omega
  unfold GkrSlots.new
  refine (mask_replay hs o ho).bind fun below t ht st hb => ?_
  refine (select_replay ht o _ (fun x hx => valBound_grow (ho x hx) st.size) (fun v hv => ?_) (by simp [count])
    (by simp [← List.length_pos_iff, count, List.length_pos_iff.mpr nonempty])).bind
    fun even u hu tu he => Replay.pure hu ⟨rfl, by simp, he, fun x hx => ?_⟩
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
    exact constant_bound _ _
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    exact (listBound_index hb _).lift tu

end VerifierCircuit.Proof
