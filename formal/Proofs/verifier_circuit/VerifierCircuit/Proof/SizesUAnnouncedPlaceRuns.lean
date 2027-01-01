module

public import VerifierCircuit.Proof.SizesUAnnouncedPlaceParts
public import VerifierCircuit.Proof.StackUPlaceReplayPlace
import Mathlib.Data.List.SplitBy

/-! # The runs of blocks laid out at the offsets of `stackOffsets`

Each block of blocks laid out (`LaidOut`) is aligned to its size and ends inside the total (`laidOut_block`). A run of
one kappa lies at consecutive offsets (`laidOut_run`), so it fits a cube where the total and the run at the highs fit
(`runFits_of_laidOut`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (gpow stackOffsets)

attribute [local instance] lexOrd

/-- Adding `i` to a filter adds its weight `count` times. -/
private theorem sum_filter_or (w : Nat → Nat) (p : Nat → Bool) {i : Nat} (hp : p i = false) :
    ∀ l : List Nat, ((l.filter fun j => p j || j == i).map w).sum = ((l.filter p).map w).sum + l.count i * w i
  | [] => by simp
  | x :: l => by
    have ih := sum_filter_or w p hp l
    by_cases e : x = i
    · subst e
      simp [hp, ih, Nat.succ_mul]
      omega
    · have : (x == i) = false := by simpa using e
      cases hx : p x <;> simp [hx, ih, e, Nat.add_assoc]

/-- The next block of the size of block `i` starts after block `i`. -/
private theorem offsetAt_succ (sizes : List Nat) {i : Nat} (hi : i < sizes.length) :
    offsetAt sizes (sizes.getD i 0) (i + 1) = offsetAt sizes (sizes.getD i 0) i + 2 ^ sizes.getD i 0 := by
  unfold offsetAt
  have e : (fun j => decide (sizes.getD i 0 < sizes.getD j 0) ||
      (decide (sizes.getD j 0 = sizes.getD i 0) && decide (j < i + 1))) =
      fun j => (decide (sizes.getD i 0 < sizes.getD j 0) ||
        (decide (sizes.getD j 0 = sizes.getD i 0) && decide (j < i))) || j == i := by
    funext j
    by_cases ji : j = i
    · subst ji; simp
    · by_cases lt : j < i <;> simp [ji, lt, show (j < i + 1 ↔ j < i) by omega]
  rw [e, sum_filter_or _ _ (by simp) _, List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr hi),
    Nat.one_mul]

/-- A run `n` of blocks of size `2^h` fits `2^top` with `h + log2Ceil n` coordinates. -/
theorem add_log2Ceil_le {n h top : Nat} (pos : 0 < n) (fits : n * 2 ^ h ≤ 2 ^ top) : h + log2Ceil n ≤ top := by
  have ht : h ≤ top := (Nat.pow_le_pow_iff_right (by decide)).mp
    ((Nat.le_mul_of_pos_left _ pos).trans fits)
  have : n * 2 ^ h ≤ 2 ^ (top - h) * 2 ^ h := by rw [← Nat.pow_add, Nat.sub_add_cancel ht]; exact fits
  have := (log2Ceil_le n (top - h)).mpr (Nat.le_of_mul_le_mul_right this (Nat.two_pow_pos h))
  omega

/-- A source of a list appears `count` times, so its weight times its count is at most the sum. -/
theorem count_mul_le_sum {α : Type} [BEq α] [LawfulBEq α] (f : α → Nat) (a : α) :
    ∀ l : List α, l.count a * f a ≤ (l.map f).sum
  | [] => by simp
  | x :: l => by
    have := count_mul_le_sum f a l
    by_cases e : x = a
    · subst e; simp [Nat.succ_mul]; omega
    · simp [e]; omega

/-- Block `i` of blocks laid out has a known kappa, the value of its one-hot as its size, and its offset as index. -/
private theorem laidOut_at {kappas : Std.TreeMap Source Kappa} {sources : List Source} {blocks : List Block}
    (kappaSources : blocks.map (·.kappa) = sources) {sizes : List OneHot}
    (found : List.Forall₂ (fun k o => (·.oneHot) <$> kappas[k]? = some o) sources sizes)
    (indices : blocks.map (·.index) = (stackOffsets (sizes.map (·.value))).1) {i : Nat} (hi : i < blocks.length) :
    ∃ kappa, kappas[blocks[i].kappa]? = some kappa ∧ i < (sizes.map (·.value)).length ∧
      (sizes.map (·.value)).getD i 0 = kappa.oneHot.value ∧ blocks[i].index = blockOffset (sizes.map (·.value)) i := by
  have sourcesLength : sources.length = blocks.length := by rw [← kappaSources, List.length_map]
  have hs : i < sizes.length := found.length_eq ▸ sourcesLength ▸ hi
  have source : sources[i] = blocks[i].kappa := by simp only [← kappaSources, List.getElem_map]
  have at_ := List.forall₂_iff_get.mp found |>.2 i (by omega) hs
  simp only [List.get_eq_getElem, source] at at_
  obtain ⟨kappa, hk, e⟩ := Option.map_eq_some_iff.mp at_
  have index := congrArg (·[i]?) indices
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some] at index
  rw [stackOffsets_getElem? _ _ (by simpa using hs), Option.some_inj] at index
  exact ⟨kappa, hk, by simpa using hs, by simp [List.getD_eq_getElem?_getD, hs, e], index⟩

/-- Each block laid out has a known kappa, lies at a multiple of its size, and ends inside the total. -/
theorem laidOut_block {kappas : Std.TreeMap Source Kappa} {sources : List Source} {blocks : List Block}
    {total : Total} (laid : LaidOut kappas sources blocks total) {b : Block} (mem : b ∈ blocks) :
    ∃ kappa, kappas[b.kappa]? = some kappa ∧ 2 ^ kappa.oneHot.value ∣ b.index ∧
      b.index + 2 ^ kappa.oneHot.value ≤ total.value := by
  obtain ⟨kappaSources, sizes, found, indices, value, -⟩ := laid
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
  obtain ⟨kappa, hk, hs, size, index⟩ := laidOut_at kappaSources found indices hi
  refine ⟨kappa, hk, ?_, ?_⟩
  · rw [index, ← size]; exact blockOffset_aligned _ i
  · have := blockOffset_fits _ i hs
    rw [size, List.map_map] at this
    rw [index, value]
    exact this

/-- A run of one kappa of blocks laid out lies at consecutive multiples of the size of its kappa, from a first index
that is a multiple of that size, and ends inside the total. The run has at most as many blocks as its source has. -/
theorem laidOut_run {kappas : Std.TreeMap Source Kappa} {sources : List Source} {blocks : List Block}
    {total : Total} (laid : LaidOut kappas sources blocks total) {run : List Block}
    (mem : run ∈ blocks.splitBy fun a b => a.kappa == b.kappa) :
    ∃ first rest kappa, run = first :: rest ∧ kappas[first.kappa]? = some kappa ∧
      (∀ b ∈ run, b.kappa = first.kappa) ∧ run.length ≤ sources.count first.kappa ∧
      2 ^ kappa.oneHot.value ∣ first.index ∧
      (∀ j b, run[j]? = some b → b.index = first.index + j * 2 ^ kappa.oneHot.value) ∧
      first.index + run.length * 2 ^ kappa.oneHot.value ≤ total.value := by
  obtain ⟨pre, post, split⟩ := List.append_of_mem mem
  have whole : blocks = pre.flatten ++ run ++ post.flatten := by
    rw [← List.flatten_splitBy (fun a b : Block => a.kappa == b.kappa) blocks, split]
    simp
  obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem_splitBy mem)
  have chain : ((first :: rest).map Block.kappa).IsChain (· = ·) :=
    (List.isChain_map _).mpr ((List.isChain_of_mem_splitBy mem).imp fun _ _ e => by simpa using e)
  have same : ∀ b ∈ first :: rest, b.kappa = first.kappa := by
    have := List.isChain_eq_iff_eq_replicate.mp chain first.kappa (by simp)
    intro b hb
    have : b.kappa ∈ List.replicate _ first.kappa := this ▸ List.mem_map_of_mem hb
    exact (List.mem_replicate.mp this).2
  obtain ⟨kappaSources, sizes, found, indices, value, -⟩ := laid
  let p := pre.flatten.length
  have at_ : ∀ j (hj : j < (first :: rest).length), ∃ h : p + j < blocks.length,
      blocks[p + j] = (first :: rest)[j] := fun j hj => by
    have e : blocks[p + j]? = (first :: rest)[j]? := by
      rw [whole, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left hj]
    rw [List.getElem?_eq_getElem hj] at e
    exact List.getElem?_eq_some_iff.mp e
  obtain ⟨h0, e0⟩ := at_ 0 (by simp)
  obtain ⟨kappa, hk, -, -, -⟩ := laidOut_at kappaSources found indices h0
  rw [e0, List.getElem_cons_zero] at hk
  let S := sizes.map (·.value)
  -- Each block of the run has the size and the offset of the kappa of the run.
  have each : ∀ j (hj : j < (first :: rest).length), p + j < S.length ∧ S.getD (p + j) 0 = kappa.oneHot.value ∧
      (first :: rest)[j].index = blockOffset S (p + j) := fun j hj => by
    obtain ⟨h, e⟩ := at_ j hj
    obtain ⟨kappa', hk', hs, size, index⟩ := laidOut_at kappaSources found indices h
    rw [e, same _ (List.getElem_mem hj), hk, Option.some_inj] at hk'
    subst hk'
    exact ⟨hs, size, e ▸ index⟩
  have consecutive : ∀ j (hj : j < (first :: rest).length),
      blockOffset S (p + j) = blockOffset S p + j * 2 ^ kappa.oneHot.value := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      obtain ⟨hs, size, -⟩ := each j (by omega)
      obtain ⟨-, size', -⟩ := each (j + 1) hj
      rw [← Nat.add_assoc] at size' ⊢
      have := ih (by omega)
      unfold blockOffset at this ⊢
      rw [size'] 
      rw [size] at this
      rw [← size, offsetAt_succ S hs, size, this, Nat.succ_mul]
      omega
  have firstIndex : first.index = blockOffset S p := (each 0 (by simp)).2.2
  refine ⟨first, rest, kappa, rfl, hk, same, ?_, ?_, fun j b hb => ?_, ?_⟩
  · have infix_ : List.Sublist ((first :: rest).map Block.kappa) sources := by
      rw [← kappaSources, whole]
      exact (List.infix_append _ _ _).sublist.map _
    have := infix_.count_le first.kappa
    rw [List.isChain_eq_iff_eq_replicate.mp chain first.kappa (by simp), List.count_replicate_self] at this
    simpa using this
  · rw [firstIndex, ← (each 0 (by simp)).2.1]
    exact blockOffset_aligned S p
  · obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
    rw [(each j hj).2.2, consecutive j hj, firstIndex]
  · obtain ⟨hs, size, -⟩ := each rest.length (by simp)
    have fits := blockOffset_fits S (p + rest.length) hs
    rw [size, consecutive rest.length (by simp), List.map_map] at fits
    rw [value, firstIndex, List.length_cons, Nat.succ_mul]
    simpa [S, Nat.add_assoc, Function.comp_def] using fits

/-- Each run of one kappa of blocks laid out fits `top` coordinates where each kappa holds its value in its range with
a step that is not the constant 1, each constant power is `x^index`, the total fits `2^top`, and each source at its
count and its largest size fits `2^top`. -/
theorem runFits_of_laidOut {kappas : Std.TreeMap Source Kappa} {sources : List Source} {blocks : List Block}
    {total : Total} {top : Nat} (laid : LaidOut kappas sources blocks total)
    (kappaFacts : ∀ (source : Source) (kappa : Kappa), kappas[source]? = some kappa →
      kappa.oneHot.low ≤ kappa.oneHot.value ∧ kappa.oneHot.value ≤ kappa.oneHot.high ∧ kappa.step ≠ .constant 1)
    (constants : ∀ b ∈ blocks, b.power.cells = none → b.power = .constant (gpow b.index))
    (below : total.value ≤ 2 ^ top)
    (highs : ∀ (source : Source) (kappa : Kappa), kappas[source]? = some kappa →
      sources.count source * 2 ^ kappa.oneHot.high ≤ 2 ^ top) :
    ∀ run ∈ blocks.splitBy (fun a b => a.kappa == b.kappa), RunFits kappas top run := by
  intro run mem
  have inBlocks : ∀ b ∈ run, b ∈ blocks := fun b hb => by
    rw [← List.flatten_splitBy (fun a b : Block => a.kappa == b.kappa) blocks]
    exact List.mem_flatten.mpr ⟨run, mem, hb⟩
  refine ⟨fun b hb => ?_, fun b hb => constants b (inBlocks b hb), fun _ b hb => ?_, fun _ => ?_⟩
  · obtain ⟨kappa, hk, -⟩ := laidOut_block laid (inBlocks b hb)
    exact ⟨kappa, hk⟩
  · obtain ⟨kappa, -, -, fits⟩ := laidOut_block laid (inBlocks b hb)
    have := Nat.two_pow_pos kappa.oneHot.value
    omega
  obtain ⟨first, rest, kappa, rfl, hk, -, count, aligned, indices, fits⟩ := laidOut_run laid mem
  obtain ⟨low, high, step⟩ := kappaFacts _ _ hk
  have runHigh : (rest.length + 1) * 2 ^ kappa.oneHot.high ≤ 2 ^ top :=
    (Nat.mul_le_mul_right _ (by simpa using count)).trans (highs _ _ hk)
  have := Nat.two_pow_pos kappa.oneHot.value
  refine ⟨kappa, hk, low, high, step, add_log2Ceil_le (by omega) runHigh, ?_, aligned, indices⟩
  simp only [List.length_cons, Nat.succ_mul] at fits
  omega

end VerifierCircuit.Proof
