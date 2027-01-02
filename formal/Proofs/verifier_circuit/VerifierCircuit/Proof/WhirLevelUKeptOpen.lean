module

public import VerifierCircuit.Proof.WhirLevelUBack

/-! # The stock openings of a level and the shape of the ladder

The stock reader opens the positions of a level from the bytes that open the positions of its query slots, which
repeat the first position past the query count (`BackRunU.queryPad`). Each class has a level, positive query counts
and two variables after its folds.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Word
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder Level FoldState)

/-- The stock reader opens `xs` from the bytes that open `xs` followed by copies of a position of `xs`, and gives the
first openings. -/
theorem openWith_pad {root : Digest256} {height width : Nat} {xs : List Nat} {a : Nat} (ha : a ∈ xs) (n : Nat)
    {bytes rest : Bytes} {openings : List LeanVM.Protocol.Compile.Opening}
    (h : Id.run (openWith (m := Id) keccakF1600 root height width (xs ++ List.replicate n a) bytes) =
      some (openings, rest)) :
    Id.run (openWith (m := Id) keccakF1600 root height width xs bytes) = some (openings.take xs.length, rest) := by
  have distinct : (xs ++ List.replicate n a).eraseDups = xs.eraseDups := by
    simp [List.eraseDups_append, List.removeAll, ha]
  unfold openWith at h ⊢
  rw [distinct] at h
  dsimp +zetaHave only at h ⊢
  split at h
  · simp at h
  simp only [Id.run_bind] at h ⊢
  split at h
  · simp at h
  split at h
  · rename_i all
    simp only [Id.run_pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [all]
  · simp at h

/-- The stock reads the leaves of commitment `i` at the positions `xs` from the bytes that open the tree `tree`, whose
positions are `xs` followed by copies of the first position. -/
theorem BackRunU.queryPad {w : Word → UInt64} (v : Transcript) {roots : Roots} {i : Nat} {tree : HashPool.Tree}
    {row : Nat} {back : Bytes} {xs : List Nat} (n : Nat) (positive : 0 < xs.length)
    (positions : tree.positions = xs ++ List.replicate n xs[0]!)
    (hr : roots[i]? = some (tree.root, tree.height, row)) (opens : OpensAt tree row back) :
    BackRunU w v v roots [] back (VerifierProgram.queryOpenings i xs) (xs.map tree.leafAt) := by
  have first : xs[0]! ∈ xs := by
    cases xs with
    | nil => simp at positive
    | cons x xs => simp
  refine BackRunU.query hr (fun rest => ?_) rfl ⟨[], by simp, by simp⟩ rfl
  obtain ⟨openings, hrun, leaves⟩ := opens rest
  rw [positions] at hrun leaves
  refine ⟨openings.take xs.length, openWith_pad first n hrun, ?_⟩
  rw [List.map_take, leaves, List.map_append, List.take_left' (by simp)]

/-- Each query count of the table is positive. -/
private theorem queries_pos (i j : Nat) : ∀ q ∈ (Whir.queryTable.getD i []).getD j [], 0 < q := by
  have table : ∀ t ∈ Whir.queryTable, ∀ row ∈ t, ∀ q ∈ row, 0 < q := by decide
  intro q hq
  simp only [List.getD_eq_getElem?_getD] at hq
  cases ht : Whir.queryTable[i]? with
  | none => simp [ht] at hq
  | some t =>
    cases hrow : t[j]? with
    | none => simp [ht, hrow] at hq
    | some row =>
      simp only [ht, hrow, Option.getD_some] at hq
      exact table t (List.mem_of_getElem? ht) row (List.mem_of_getElem? hrow) q hq

/-- A stock ladder has a level, and each level has a positive query count. -/
theorem ladder_levels {n r : Nat} {levels : List LeanVM.Parameters.Whir.Level} (h : Whir.ladder n r = some levels) :
    levels ≠ [] ∧ ∀ l ∈ levels, 0 < l.queries := by
  simp only [Whir.ladder] at h
  split_ifs at h with _ lengths
  obtain rfl := Option.some.inj h
  refine ⟨fun empty => ?_, fun l hl => ?_⟩
  · rcases List.zipWith_eq_nil_iff.mp empty with h | h
    · simp [Whir.ladderShape] at h
    · rw [h] at lengths
      simp [Whir.ladderShape] at lengths
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    simp only [List.getElem_zipWith]
    exact queries_pos _ _ _ (List.getElem_mem _)

/-- Each class of the ladder has two variables after its folds. -/
theorem config_sum_le {ladder : Ladder} (shape : LadderShape ladder) {c : Config}
    (hc : c ∈ ladder.configs.flatten) : c.folds.sum + 2 ≤ c.logN := by
  obtain ⟨r, -, hr⟩ := shape.stock c hc
  have nonempty : 0 < c.folds.length := by
    simpa [Config.folds, List.length_pos_iff] using (ladder_levels hr).1
  obtain ⟨top, -, length, -, prefixes, -⟩ := shape.top
  have fits : c.folds.length - 1 < ladder.levels.length := by
    have := (prefixes c hc).1.length_le
    omega
  obtain ⟨-, -, -, -, -, -, last⟩ := shape.levels _ _ (List.getElem?_eq_getElem fits) c hc (by omega)
  have mu : classMu c (c.folds.length - 1) = c.logN - c.folds.sum := by
    rw [classMu, Nat.sub_add_cancel nonempty, List.take_length]
  have := (last (by omega)).1
  omega

end VerifierCircuit.Proof
