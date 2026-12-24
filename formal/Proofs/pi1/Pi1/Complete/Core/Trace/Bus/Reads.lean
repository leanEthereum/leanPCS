-- New here: the reads of a row move the memory's counts.
module

public import Pi1.Complete.Core.Trace.Bus.Defs

/-!
# The reads of a row

A read of a word pulls its tuple with its current count `g^k` and pushes it with `g^(k+1)`, the count the boundary
then holds (`readWords_bus`: `memList reads ++ push ~ pull ++ memList reads'`). Replacing one entry of a list is a
permutation with the old and the new entry exchanged (`append_perm_set`).
-/

@[expose] public section

namespace Pi1.Complete.Core.Trace.Bus

open LeanVM.Parameters Spec.KeccakVm Spec.Pi1 Spec.Pi1.Prover Pi1.Complete.Core

/-- **Replacing entry `i`** by `a`: the list with `a` appended is the old entry followed by the replaced list. -/
theorem append_perm_set {α : Type} [DecidableEq α] (L : List α) (i : ℕ) (hi : i < L.length) (a : α) :
    (L ++ [a]).Perm (L[i] :: L.set i a) := by
  have hL : L = L.take i ++ L[i] :: L.drop (i + 1) := by
    rw [List.getElem_cons_drop]; exact (List.take_append_drop i L).symm
  have hs : L.set i a = L.take i ++ a :: L.drop (i + 1) := by
    rw [List.set_eq_take_append_cons_drop]; simp [hi]
  rw [hs]
  conv_lhs => rw [hL]
  rw [List.perm_iff_count]
  intro x
  simp only [List.count_append, List.count_cons, List.count_nil]
  omega

/-- An entry of an array after `set!`. -/
theorem getD_set! (a : Array ℕ) (i x j : ℕ) :
    (a.set! i x).getD j 0 = if i = j ∧ i < a.size then x else a.getD j 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases h1 : i = j
  · subst h1
    by_cases h2 : i < a.size
    · simp [h2]
    · simp [h2]
  · simp [h1]

/-- **The memory's tuples after a count is set**. -/
theorem memList_set (memory : Array E) (reads : Array ℕ) (i x : ℕ) :
    memList memory (reads.set! i x) = (memList memory reads).set i (mtT (g ^ i) (g ^ x) (memory.getD i 0)) := by
  apply List.ext_getElem
  · simp [memList]
  · intro j h1 h2
    simp only [memList, List.length_map, List.length_range, Array.size_set!] at h1
    simp only [memList, List.getElem_map, List.getElem_range, List.getElem_set, getD_set!]
    by_cases h : i = j
    · subst h; simp [h1]
    · simp [h]

/-- **The instructions' tuples after a count is set**. -/
theorem bcList_set (program : Program) (reads : Array ℕ) (i x : ℕ) :
    bcList program (reads.set! i x) = (bcList program reads).set i (btT program i (g ^ x)) := by
  apply List.ext_getElem
  · simp [bcList]
  · intro j h1 h2
    simp only [bcList, List.length_map, List.length_range, Array.size_set!] at h1
    simp only [bcList, List.getElem_map, List.getElem_range, List.getElem_set, getD_set!]
    by_cases h : i = j
    · subst h; simp [h1]
    · simp [h]

theorem length_memList (memory : Array E) (reads : Array ℕ) : (memList memory reads).length = reads.size := by
  simp [memList]

/-- `bcList` has one entry a read. -/
theorem length_bcList (program : Program) (reads : Array ℕ) : (bcList program reads).length = reads.size := by
  simp [bcList]

/-- **A word's reads** with the environment's index: its address `g^i`, its word, its count `g^k`. -/
theorem readWords_bus {env : TraceEnv} {κ : ℕ} (hidx : MemIndexed env κ) (hpow : ∀ k, env.pow k = g ^ k)
    (hκ : κ ≤ 32) :
    ∀ (addrs : List K) (reads : Array ℕ) (out : List (E × K)) (reads' : Array ℕ),
      readWords env addrs reads = some (out, reads') → reads.size = 2 ^ κ →
      reads'.size = reads.size ∧
        (memList env.memory reads ++ memPush addrs out).Perm (memPull addrs out ++ memList env.memory reads')
  | [], reads, out, reads', h, _ => by
    simp only [readWords, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [memPush, memPull]
  | a :: rest, reads, out, reads', h, hs => by
    simp only [readWords, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨i, hi, v, hv, ⟨o', r'⟩, ho, he⟩ := h
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [hidx a] at hi
    have hb : 2 ^ κ < 2 ^ 64 - 1 := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hκ) (by norm_num)
    have e : gLog? κ a = findIndex a (2 ^ κ) 0 (g ^ 0) := by rw [pow_zero]; rfl
    rw [e] at hi
    obtain ⟨-, hi2, hga⟩ := KeccakVmProofs.findIndex_some _ 0 i hi
    simp only [zero_add] at hi2
    have hsz : (reads.set! i (reads.getD i 0 + 1)).size = 2 ^ κ := by simp [Array.set!_eq_setIfInBounds, hs]
    obtain ⟨h1, h2⟩ := readWords_bus hidx hpow hκ rest _ o' r' ho hsz
    refine ⟨by rw [h1, hsz, hs], ?_⟩
    have hmem : env.memory.getD i 0 = v := by simp [Array.getD_eq_getD_getElem?, hv]
    have hiL : i < (memList env.memory reads).length := by rw [length_memList, hs]; exact hi2
    have hold : (memList env.memory reads)[i] = mtT a (g ^ reads.getD i 0) v := by
      simp only [memList, List.getElem_map, List.getElem_range, hga, hmem]
    have hset := append_perm_set (memList env.memory reads) i hiL (mtT a (g ^ (reads.getD i 0 + 1)) v)
    rw [hold, ← hga, ← hmem, ← memList_set] at hset
    rw [hga, hmem] at hset
    simp only [memPush, memPull, List.zip_cons_cons, List.map_cons, hpow]
    have e2 : g * g ^ reads.getD i 0 = g ^ (reads.getD i 0 + 1) := by rw [pow_succ']
    rw [e2]
    have h2' : (memList env.memory (reads.set! i (reads.getD i 0 + 1)) ++ memPush rest o').Perm
        (memPull rest o' ++ memList env.memory r') := h2
    rw [List.perm_iff_count] at hset h2' ⊢
    intro x
    have a1 := hset x
    have a2 := h2' x
    simp only [List.count_append, List.count_cons, List.count_nil, memPush, memPull] at a1 a2 ⊢
    omega

end Pi1.Complete.Core.Trace.Bus

end

/-- info: 'Pi1.Complete.Core.Trace.Bus.readWords_bus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Trace.Bus.readWords_bus
