module

public import VerifierCircuit.Proof.SizesUAnnouncedPlaceRuns
public import VerifierCircuit.Proof.StackUPlaceReplay
import VerifierCircuit.Proof.ComposePinsUSizesLayOutRuns
import VerifierCircuit.Proof.SizesUBlocksBus
import VerifierCircuit.Proof.SizesUStacking
import Mathlib.Data.List.ReduceOption

/-! # The one-hots, the totals and the columns of a stacking with its parts

Each one-hot of a stacking with the parts of `StackingParts` has an entry (`kappas_entries`), the push side has four
framework blocks before its tables (`pushFramework`) and the count side has none (`countFramework`). The private
lemmas give the totals of blocks laid out and the stacked and slot blocks of the columns, for `newFits_of_parts`.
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

/-- Each one-hot of a stacking with its parts has an entry where the memory and each height have one. -/
theorem kappas_entries {memory : OneHot} {heights : List OneHot} {l : Layout} {st : Stacking}
    (parts : StackingParts memory heights l st) (memoryEntries : memory.entries ≠ [])
    (heightsEntries : ∀ o ∈ heights, o.entries ≠ []) :
    ∀ (source : Source) (kappa : Kappa), st.kappas[source]? = some kappa → kappa.oneHot.entries ≠ [] := by
  intro source kappa found
  have shape := parts.shape source kappa found
  unfold KappaShape at shape
  split at shape
  · exact List.ne_nil_of_length_pos (by omega)
  · obtain ⟨size, hsize, e⟩ := shape
    rw [e]
    split at hsize
    · cases hsize
      exact memoryEntries
    · exact heightsEntries size (List.mem_of_getElem? hsize)

/-- The push side of a stacking with its parts has four framework blocks before the blocks of its tables. -/
theorem pushFramework {memory : OneHot} {heights : List OneHot} {l : Layout} {st : Stacking}
    (parts : StackingParts memory heights l st) (push : l.push.length = (tables.map (·.flushes.push.length)).sum) :
    st.sides[0].length - l.push.length = 4 := by
  obtain ⟨_, laid, -⟩ := parts.push
  have := congrArg List.length laid.1
  rw [push, pushSources, List.length_map] at this
  simp only [List.length_append, tableSources_length, List.length_cons, List.length_nil] at this
  rw [this, push]
  omega

/-- The count side of a stacking with its parts has no block before the blocks of its tables. -/
theorem countFramework {memory : OneHot} {heights : List OneHot} {l : Layout} {st : Stacking}
    (parts : StackingParts memory heights l st) (push : l.push.length = (tables.map (·.flushes.push.length)).sum)
    (pull : l.pull.length = (tables.map (·.flushes.pull.length)).sum)
    (count : l.count.length = (tables.map (·.countColumns.length)).sum) :
    st.sides[1].length ≤ l.count.length := by
  obtain ⟨_, laid⟩ := parts.count
  have pairs : (tables.map (·.flushes.pull.length)).sum = (tables.map (·.flushes.push.length)).sum := by
    decide +kernel
  have := congrArg List.length laid.1
  rw [push, pull, pairs, countSources, List.length_map, tableSources_length] at this
  omega

/-- A relation of two lists relates their entries at each index. -/
private theorem forall₂_at {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ {i : Nat} {y : β}, ys[i]? = some y →
      ∃ x, xs[i]? = some x ∧ R x y
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons r _, 0, _, h => by
    cases h
    exact ⟨_, rfl, r⟩
  | _, _, .cons _ rest, _ + 1, _, h => forall₂_at rest (by simpa using h)

/-- A value with no cells reads as its offset, so it is the constant that it reads. -/
theorem constant_of_eval {w : Word → UInt64} {v : Val} {x : E} (cells : v.cells = none) (h : eval w v = x) :
    v = .constant x := by
  obtain ⟨c, o⟩ := v
  simp only at cells
  subst cells
  simp only [eval, Option.elim_none, zero_add] at h
  subst h
  rfl

theorem le_two_pow {n m top : Nat} (h : n ≤ m) (ht : log2Ceil m ≤ top) : n ≤ 2 ^ top :=
  h.trans ((log2Ceil_le m top).mp ht)

theorem count_sum (s : Source) :
    ∀ l : List Source, (l.map fun x => if x = s then 1 else 0).sum = l.count s
  | [] => rfl
  | x :: l => by
    have := count_sum s l
    by_cases e : x = s
    · subst e; simp [this]; omega
    · simp [e, this]

/-- The total of blocks laid out at a value of each source. -/
theorem laidOut_value {kappas : Std.TreeMap Source Kappa} {sources : List Source} {blocks : List Block}
    {total : Total} (laid : LaidOut kappas sources blocks total) (f : Source → Nat)
    (hf : ∀ (source : Source) (kappa : Kappa), kappas[source]? = some kappa → kappa.oneHot.value = f source) :
    total.value = (sources.map fun source => 2 ^ f source).sum := by
  obtain ⟨-, sizes, found, -, value, -⟩ := laid
  rw [value]
  clear value
  induction found with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨kappa, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [hf _ _ hk, ih]

/-- The total of blocks laid out at the weight of the kappa of each source. -/
theorem laidOut_weights {kappas : Std.TreeMap Source Kappa} {sources : List Source} {blocks : List Block}
    {total : Total} (laid : LaidOut kappas sources blocks total) :
    total.value = (sources.map fun s => (kappas[s]?.map fun k => 2 ^ k.oneHot.value).getD 0).sum ∧
      total.high = (sources.map fun s => (kappas[s]?.map fun k => 2 ^ k.oneHot.high).getD 0).sum := by
  obtain ⟨-, sizes, found, -, value, -, high⟩ := laid
  rw [value, high]
  clear value high
  induction found with
  | nil => exact ⟨rfl, rfl⟩
  | cons h _ ih =>
    obtain ⟨kappa, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [hk, ih.1, ih.2]

/-- Blocks laid out at values at most their highs have a total at most the total of the highs. -/
theorem laidOut_value_le {kappas : Std.TreeMap Source Kappa} {sources : List Source} {blocks : List Block}
    {total : Total} (laid : LaidOut kappas sources blocks total)
    (between : ∀ (source : Source) (kappa : Kappa), kappas[source]? = some kappa →
      kappa.oneHot.value ≤ kappa.oneHot.high) :
    total.value ≤ total.high := by
  rw [(laidOut_weights laid).1, (laidOut_weights laid).2]
  refine List.sum_le_sum fun s _ => ?_
  cases h : kappas[s]? with
  | none => simp
  | some kappa => simpa using Nat.pow_le_pow_right (by decide) (between s kappa h)

/-- Each source at its count and the high of its kappa is at most the total of the highs. -/
theorem laidOut_count_le {kappas : Std.TreeMap Source Kappa} {sources : List Source} {blocks : List Block}
    {total : Total} (laid : LaidOut kappas sources blocks total) {source : Source} {kappa : Kappa}
    (found : kappas[source]? = some kappa) : sources.count source * 2 ^ kappa.oneHot.high ≤ total.high := by
  have := count_mul_le_sum (fun s => (kappas[s]?.map fun k => 2 ^ k.oneHot.high).getD 0) source sources
  simp only [found, Option.map_some, Option.getD_some] at this
  rw [(laidOut_weights laid).2]
  exact this

/-- Each source of blocks laid out has a kappa. -/
theorem laidOut_found {kappas : Std.TreeMap Source Kappa} {sources : List Source} {blocks : List Block}
    {total : Total} (laid : LaidOut kappas sources blocks total) {source : Source} (mem : source ∈ sources) :
    ∃ kappa, kappas[source]? = some kappa := by
  obtain ⟨-, sizes, found, -⟩ := laid
  obtain ⟨o, -, h⟩ := forall₂_mem found.flip mem
  obtain ⟨kappa, hk, -⟩ := Option.map_eq_some_iff.mp h
  exact ⟨kappa, hk⟩

/-- Each one-hot of a stacking with its parts holds its value in its range, and its mask covers the range. -/
theorem kappas_between {memory : OneHot} {heights : List OneHot} {l : Layout} {st : Stacking}
    (parts : StackingParts memory heights l st) (memoryEntries : memory.entries ≠ [])
    (heightsEntries : ∀ o ∈ heights, o.entries ≠ [])
    (memoryBetween : memory.low ≤ memory.value ∧ memory.value ≤ memory.high)
    (heightsBetween : ∀ o ∈ heights, o.low ≤ o.value ∧ o.value ≤ o.high) :
    ∀ (source : Source) (kappa : Kappa), st.kappas[source]? = some kappa →
      kappa.oneHot.low ≤ kappa.oneHot.value ∧ kappa.oneHot.value ≤ kappa.oneHot.high ∧
        kappa.oneHot.high ≤ kappa.mask.length := by
  intro source kappa found
  have len := List.length_pos_iff.mpr (kappas_entries parts memoryEntries heightsEntries source kappa found)
  have mask := parts.masks source kappa found
  have value := parts.values source kappa found
  have shape := parts.shape source kappa found
  unfold KappaShape at shape
  split at shape
  · rename_i zero
    simp only [kappaValue, zero, ↓reduceIte, Nat.zero_add] at value
    simp only [OneHot.high]
    omega
  · obtain ⟨size, hsize, e⟩ := shape
    have between : size.low ≤ size.value ∧ size.value ≤ size.high := by
      split at hsize
      · cases hsize
        exact memoryBetween
      · exact heightsBetween size (List.mem_of_getElem? hsize)
    rw [e] at mask len ⊢
    simp only [OneHot.high] at between mask len ⊢
    omega

/-- The slot of a column of `q_keccak` is below `2^qkeccakSlotBits`. -/
theorem keccakSlot_lt {c slot : Nat} (h : keccakSlot c = some slot) : slot < 2 ^ qkeccakSlotBits := by
  have : LeanVM.Protocol.Verifier.qkeccakSlots + LeanVM.Protocol.Verifier.qkeccakSpare = 2 ^ qkeccakSlotBits ∧
      25 ≤ 2 ^ qkeccakSlotBits := by decide
  unfold keccakSlot LeanVM.Protocol.Verifier.keccakSlotOf at h
  split_ifs at h <;> cases h <;> omega

private theorem columnSource_qkeccak (b : Nat) :
    (columnKappaSources b)[qkeccak]? = some (some (2 + opKeccak, qkeccakSlotBits)) := by
  unfold columnKappaSources
  rw [List.getElem?_map, List.getElem?_zipIdx, List.getElem?_append_left (by simp [qkeccak])]
  rfl

/-- The `KECCAK` kappa at an offset has the `KECCAK` height raised by the offset. -/
theorem keccak_shape {memory : OneHot} {heights : List OneHot} {height : OneHot}
    (hheight : heights[opKeccak]? = some height) {k : Nat} {o : OneHot}
    (shape : KappaShape memory heights (2 + opKeccak, k) o) :
    o = { height with low := height.low + k, value := height.value + k } := by
  simp only [KappaShape, show 2 + opKeccak ≠ 0 by decide, show 2 + opKeccak ≠ 1 by decide, ↓reduceIte,
    Nat.add_sub_cancel_left, hheight, Option.some.injEq, exists_eq_left'] at shape
  exact shape

/-- The column blocks of a stacking with its parts. The stacked blocks are those laid out, `q_keccak` holds a stacked
block of the `KECCAK` kappa at `qkeccakSlotBits`, and each block of a slot of `q_keccak` has the `KECCAK` kappa at its
slot past `q_keccak`. -/
theorem columns_blocks {l : Layout} {st : Stacking} {blocks : List Block} {total : Total}
    {byColumn : List (Option Block)} {rest : List Block} {qk : Block} {height : OneHot}
    (laid : LaidOut st.kappas (columnKappaSources l.logBytecode).reduceOption blocks total)
    (hrun : (nextBlocks (columnKappaSources l.logBytecode)).run blocks = some (byColumn, rest))
    (hqk : byColumn[qkeccak]?.join = some qk)
    (columns : List.Forall₂ (ColumnShape qk height) byColumn.zipIdx st.columns) :
    stackedBlocks st = blocks ∧ st.columns[qkeccak]? = some (some qk) ∧ qk ∈ blocks ∧
      qk.kappa = (2 + opKeccak, qkeccakSlotBits) ∧ ∀ x ∈ slotBlocks st, ∃ slot, keccakSlot x.1 = some slot ∧
        st.columns[x.1]? = some (some x.2) ∧ x.2.kappa = (2 + opKeccak, 0) ∧
        x.2.index = qk.index + slot * 2 ^ height.value := by
  have kappas := next_kappas _ _ _ _ hrun (by rw [laid.1, List.take_length])
  have stacked : stackedBlocks st = blocks := by
    have pops : (nextBlocks (columnKappaSources l.logBytecode)).run' blocks = some byColumn := by
      simp [StateT.run'_eq, hrun]
    have checked := Pins.Front.checkedStack_eq_stacked (fun bs => by
        cases bs
        · simp [StateT.run_bind, StateT.run_get, StateT.run_failure]
        · rfl)
      (by rw [← laid.1, List.length_map]) pops
      (columns.imp fun {x c} h => by
        obtain ⟨b, i⟩ := x
        cases b with
        | some b => exact .inl (h.1 b rfl)
        | none =>
          cases hs : keccakSlot i with
          | none => exact .inl (h.2.1 rfl hs)
          | some _ => exact .inr rfl)
    rw [← checked]
    simp [stackedBlocks, committedBlocks, Pins.Front.checkedStack, List.partition_eq_filter_filter, Function.comp_def]
  have byQk : byColumn[qkeccak]? = some (some qk) := Option.join_eq_some_iff.mp hqk
  obtain ⟨column, hcolumn, shape⟩ := forall₂_at columns.flip
    (show byColumn.zipIdx[qkeccak]? = some (some qk, qkeccak) by simp [List.getElem?_zipIdx, byQk])
  obtain rfl : column = some qk := shape.1 qk rfl
  obtain ⟨source, hsource, e⟩ := forall₂_at kappas byQk
  rw [columnSource_qkeccak, Option.some_inj] at hsource
  subst hsource
  have qkMem : qk ∈ stackedBlocks st := List.mem_map.mpr ⟨(qkeccak, qk), List.mem_filter.mpr
    ⟨List.mem_filterMap.mpr ⟨(some qk, qkeccak), List.mem_zipIdx_iff_getElem?.mpr hcolumn, rfl⟩,
      show (!(keccakSlot qkeccak).isSome) = true by decide⟩, rfl⟩
  refine ⟨stacked, hcolumn, stacked ▸ qkMem, by simpa using e, fun x mem => ?_⟩
  simp only [slotBlocks, committedBlocks, List.mem_filter, List.mem_filterMap] at mem
  obtain ⟨⟨⟨block, c⟩, hy, hx⟩, slotSome⟩ := mem
  cases block with
  | none => cases hx
  | some b =>
  cases hx
  obtain ⟨slot, hslot⟩ := Option.isSome_iff_exists.mp slotSome
  have hc : st.columns[c]? = some (some b) := List.mem_zipIdx_iff_getElem?.mp hy
  obtain ⟨⟨y, c'⟩, hyc, shape⟩ := forall₂_at columns hc
  simp only [List.getElem?_zipIdx, Nat.zero_add, Option.map_eq_some_iff, Prod.mk.injEq] at hyc
  obtain ⟨y, hy', rfl, rfl⟩ := hyc
  have none : y = none := by
    obtain ⟨src, hsrc, e⟩ := forall₂_at kappas hy'
    cases y with
    | none => rfl
    | some _ =>
      have := Pins.Front.columnKappaSources_slot l.logBytecode (src, c)
        (List.mem_zipIdx_iff_getElem?.mpr hsrc) (by rw [← e]; rfl)
      rw [this] at hslot
      cases hslot
  obtain ⟨power, e⟩ := shape.2.2 slot none hslot
  cases e
  exact ⟨slot, hslot, hc, rfl, rfl⟩

end VerifierCircuit.Proof
