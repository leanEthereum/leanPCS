module

public import Pi1.Proof.WitnessValues

/-!
# The columns of π1's setup

`place` aligns each column to its size and ends at or after its start (`place_aligned`, `place_start_le`). A column of
`C1`, `C2` or `F` has the size of its list (`c1_vars`, `c2_vars`) and lies below `2^v` for the variables `v` of its
stack (`inStack_place`). Each column of a copy block's value is a column of `C1` or `F` (`valuesOf_from`).
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters Spec.Pi1 Pi1.Statement
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit (Circuit)

/-! ## `place` -/

theorem placeStep_end (stack : ℕ) (sizes : Array ℕ) (state : Array Column × ℕ) (i : ℕ) :
    state.2 ≤ (placeStep stack sizes state i).2 := by
  have hround : state.2 ≤ (state.2 + 2 ^ sizes[i]! - 1) / 2 ^ sizes[i]! * 2 ^ sizes[i]! := by
    have := Nat.lt_div_mul_add (a := state.2 + 2 ^ sizes[i]! - 1) (Nat.two_pow_pos sizes[i]!)
    omega
  simp only [placeStep]
  generalize 2 ^ sizes[i]! = z at hround ⊢
  omega

theorem foldl_placeStep_end (stack : ℕ) (sizes : Array ℕ) :
    ∀ (L : List ℕ) (state : Array Column × ℕ), state.2 ≤ (L.foldl (placeStep stack sizes) state).2
  | [], _ => le_rfl
  | i :: L, state => (placeStep_end stack sizes state i).trans (foldl_placeStep_end stack sizes L _)

/-- **The placed columns end at or after their start.** -/
theorem place_start_le (stack start : ℕ) (sizes : List ℕ) : start ≤ (place stack start sizes).2 := by
  rw [place_eq]
  dsimp only
  exact foldl_placeStep_end stack sizes.toArray _ (Array.replicate sizes.length ⟨stack, 0, 0⟩, start)

theorem foldl_placeStep_aligned (stack : ℕ) (sizes : Array ℕ) :
    ∀ (L : List ℕ) (state : Array Column × ℕ), (∀ k : ℕ, 2 ^ sizes[k]! ∣ state.1[k]!.offset) →
      ∀ k : ℕ, 2 ^ sizes[k]! ∣ (L.foldl (placeStep stack sizes) state).1[k]!.offset
  | [], _, h => h
  | i :: L, state, h => foldl_placeStep_aligned stack sizes L _ fun k ↦ by
    unfold placeStep
    rw [getElem!_set!]
    split_ifs with hk
    · obtain ⟨rfl, -⟩ := hk
      exact Dvd.intro_left _ rfl
    · exact h k

/-- **Each placed column is aligned to its size.** -/
theorem place_aligned (stack start : ℕ) (sizes : List ℕ) (k : ℕ) :
    2 ^ sizes[k]! ∣ (place stack start sizes).1[k]!.offset := by
  have h0 (k : ℕ) : (Array.replicate sizes.length (⟨stack, 0, 0⟩ : Column))[k]!.offset = 0 := by
    by_cases hk : k < sizes.length
    · rw [getElem!_pos (Array.replicate sizes.length (⟨stack, 0, 0⟩ : Column)) k
        (by simpa only [Array.size_replicate] using hk), Array.getElem_replicate]
    · rw [getElem!_neg (Array.replicate sizes.length (⟨stack, 0, 0⟩ : Column)) k
        (by simpa only [Array.size_replicate] using hk)]
      rfl
  have h := foldl_placeStep_aligned stack sizes.toArray
    ((List.range sizes.length).mergeSort fun i j ↦ sizes.toArray[j]! ≤ sizes.toArray[i]!)
    (Array.replicate sizes.length ⟨stack, 0, 0⟩, start) (fun k ↦ (h0 k).symm ▸ dvd_zero _) k
  rw [place_eq]
  simpa only [List.getElem!_toArray, toList_getElem!] using h

/-- A placed column has its stack, its size and ends before the end, or it is past the list. -/
theorem place_getElem! (stack start : ℕ) (sizes : List ℕ) (k : ℕ) :
    ((place stack start sizes).1[k]!.stack = stack ∧ (place stack start sizes).1[k]!.vars = sizes[k]! ∧
      (place stack start sizes).1[k]!.offset + 2 ^ sizes[k]! ≤ (place stack start sizes).2) ∨
      (place stack start sizes).1[k]! = default := by
  obtain ⟨hlen, hk, -⟩ := place_spec stack start sizes
  by_cases h : k < sizes.length
  · exact Or.inl (hk k h)
  · exact Or.inr (getElem!_neg _ k (by omega))

theorem getElem!_le_of_forall {l : List ℕ} {B : ℕ} (h : ∀ s ∈ l, s ≤ B) (k : ℕ) : l[k]! ≤ B := by
  by_cases hk : k < l.length
  · rw [getElem!_pos l k hk]
    exact h _ (List.getElem_mem hk)
  · rw [getElem!_neg l k hk]
    exact Nat.zero_le B

/-- **A placed column has at most the variables of the largest size.** -/
theorem place_vars_le {stack start B : ℕ} {sizes : List ℕ} (h : ∀ s ∈ sizes, s ≤ B) (k : ℕ) :
    (place stack start sizes).1[k]!.vars ≤ B := by
  rcases place_getElem! stack start sizes k with ⟨-, hv, -⟩ | hd
  · rw [hv]
    exact getElem!_le_of_forall h k
  · rw [hd]
    exact Nat.zero_le B

/-- A column lies in its stack, one of the three with the variables `heights`. -/
def InStack (heights : List ℕ) (column : Column) : Prop :=
  column.stack < 3 ∧ column.offset + 2 ^ column.vars ≤ 2 ^ heights.getD column.stack 0

theorem le_two_pow_stackVars (n : ℕ) : n ≤ 2 ^ stackVars n :=
  (le_two_pow_bits n).trans (Nat.pow_le_pow_right two_pos (le_max_left _ _))

theorem inStack_default (heights : List ℕ) : InStack heights default :=
  ⟨by decide, Nat.one_le_two_pow⟩

/-- **A placed column lies in its stack.** -/
theorem inStack_place {heights : List ℕ} {stack start : ℕ} {sizes : List ℕ} (hs : stack < 3)
    (hv : heights.getD stack 0 = stackVars (place stack start sizes).2) (k : ℕ) :
    InStack heights (place stack start sizes).1[k]! := by
  rcases place_getElem! stack start sizes k with ⟨h1, h2, h3⟩ | h
  · refine ⟨by rw [h1]; exact hs, ?_⟩
    rw [h1, hv, h2]
    exact h3.trans (le_two_pow_stackVars _)
  · rw [h]
    exact inStack_default heights

theorem mem_getElem! {l : List Column} {column : Column} (h : column ∈ l) : ∃ k : ℕ, column = l[k]! := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp h
  exact ⟨k, (getElem!_pos l k hk).symm⟩

theorem mem_limbsFrom {columns : List Column} {k : ℕ} {column : Column} (h : column ∈ limbsFrom columns k) :
    ∃ j < 3, column = columns[k + j]! := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h
  simp only [limbsFrom, List.length_take, List.length_drop] at hj
  refine ⟨j, by omega, ?_⟩
  simp only [limbsFrom, List.getElem_take, List.getElem_drop]
  rw [getElem!_pos _ _ (by omega)]

/-! ## The sizes of `C1` and `C2` -/

variable (c : Circuit) (bytecode : List UInt64)

theorem c1Sizes_length : (c1Sizes c).length = 72 := by
  simp only [c1Sizes, Spec.Pi1.ports, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil]

theorem c1Sizes_getElem! {k : ℕ} (hk : k < 72) : (c1Sizes c)[k]! =
    if k < 50 then (packsOf c).log + 4 else if k < 62 then gateVarsOf c else if k < 65 then packVars c
    else if k < 71 then recordVars c + 1 else recordVars c := by
  simp only [c1Sizes, Spec.Pi1.ports, List.getElem!_eq_getElem?_getD, List.append_assoc, List.getElem?_append,
    List.length_replicate, List.getElem?_replicate]
  rcases (show k < 71 ∨ k = 71 by omega) with h | rfl
  · split_ifs <;> first | rfl | omega
  · rfl

theorem c1_vars {k : ℕ} (hk : k < 72) : (c1Placed c).1[k]!.vars = (c1Sizes c)[k]! :=
  ((place_spec Spec.Pi1.c1 _ (c1Sizes c)).2.1 k (by rwa [c1Sizes_length])).2.1

theorem flatMap_replicate_getElem? {α : Type} {n : ℕ} (hn : 0 < n) :
    ∀ (l : List α) (k : ℕ), (l.flatMap (List.replicate n))[k]? = l[k / n]?
  | [], k => by simp only [List.flatMap_nil, List.getElem?_nil]
  | a :: l, k => by
    rw [List.flatMap_cons, List.getElem?_append, List.length_replicate]
    by_cases hk : k < n
    · rw [ite_eq_left hk, List.getElem?_replicate, ite_eq_left hk, Nat.div_eq_of_lt hk]
      rfl
    · rw [ite_eq_right hk, flatMap_replicate_getElem? hn l (k - n), Nat.div_eq_sub_div (a := k) hn (by omega)]
      rfl

theorem c2Sizes_length : (c2Sizes c).length = 375 := by
  simp only [c2Sizes, List.length_append, List.length_flatMap, List.length_replicate, List.map_const',
    List.sum_replicate, blockVars_length, smul_eq_mul]

theorem c2Sizes_getElem! {k : ℕ} (hk : k < 375) : (c2Sizes c)[k]! =
    if k < 366 then varsAt c (k / 6) else if k < 372 then recordVars c else gateVarsOf c := by
  have hA : ((blockVars c).flatMap (List.replicate 6)).length = 366 := by
    simp only [List.length_flatMap, List.length_replicate, List.map_const', List.sum_replicate, blockVars_length,
      smul_eq_mul]
  rw [c2Sizes, List.getElem!_eq_getElem?_getD, List.append_assoc, List.getElem?_append, hA]
  split_ifs with h1 h2
  · rw [flatMap_replicate_getElem? (by norm_num), ← List.getElem!_eq_getElem?_getD, blockVars_getElem! c (by omega)]
  · rw [List.getElem?_append_left (by simp only [List.length_replicate]; omega), List.getElem?_replicate,
      ite_eq_left (by omega)]
    rfl
  · rw [List.getElem?_append_right (by simp only [List.length_replicate]; omega), List.getElem?_replicate,
      ite_eq_left (by simp only [List.length_replicate]; omega)]
    rfl

theorem c2_vars {k : ℕ} (hk : k < 375) : (c2Placed c).1[k]!.vars = (c2Sizes c)[k]! :=
  ((place_spec Spec.Pi1.c2 0 (c2Sizes c)).2.1 k (by rwa [c2Sizes_length])).2.1

/-! ## The values of the copy blocks -/

/-- **Each column of a block's value is a column of `C1` or of `F` other than the bytecode.** -/
theorem valuesOf_from (x : ℕ) {column : Column} (h : column ∈ (valuesOf c bytecode)[x]!) :
    (∃ k : ℕ, column = (c1Placed c).1[k]!) ∨ ∃ k : ℕ, k ≠ 69 ∧ column = (fPlaced c bytecode).1[k]! := by
  by_cases hx : x < (valuesOf c bytecode).length
  · have hmem := List.getElem_mem hx
    rw [← getElem!_pos _ x hx] at hmem
    generalize (valuesOf c bytecode)[x]! = v at h hmem
    simp only [valuesOf, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at hmem
    rcases hmem with (((⟨y, -, rfl⟩ | ⟨l, hl, rfl⟩) | ⟨l, hl, rfl⟩) | rfl | rfl | rfl | rfl)
    · obtain ⟨j, -, rfl⟩ := mem_limbsFrom h
      exact Or.inl ⟨_, rfl⟩
    · rw [List.mem_singleton.mp h]
      exact Or.inl (mem_getElem! (List.mem_of_mem_take hl))
    · obtain ⟨j, -, rfl⟩ := mem_limbsFrom (List.mem_singleton.mp h ▸ hl)
      exact Or.inl ⟨_, rfl⟩
    · obtain ⟨j, -, rfl⟩ := mem_limbsFrom h
      exact Or.inl ⟨_, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := mem_limbsFrom h
      exact Or.inr ⟨_, by rw [blockVars_length]; omega, rfl⟩
    · obtain ⟨j, -, rfl⟩ := mem_limbsFrom h
      exact Or.inl ⟨_, rfl⟩
    · obtain ⟨j, -, rfl⟩ := mem_limbsFrom h
      exact Or.inl ⟨_, rfl⟩
  · rw [getElem!_neg _ x hx] at h
    exact absurd h List.not_mem_nil

end Pi1.Proof

end
