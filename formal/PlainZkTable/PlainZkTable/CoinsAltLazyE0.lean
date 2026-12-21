-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins: the coins from a start state `E₀`).
import PlainZkTable.CoinsAltE0d
import PlainZkTable.CoinsAltLazyStmt

/-!
# The opening's coins from a start state (`coinsLazyE₀_W`, `coinsLazyE₀_T`)

From a start state `E₀` (independent of the mask), the coins of `coinsM` are in any set `B` with at most its share
plus `δfail + top0Cost + εpost` (`prEvent_coinsM_le`); level 0's top call's cost from `E₀` is small when no leaf's
first block is an input of `E₀` (`top0Cost_le`), which fails with probability at most `2^(n−5) |E₀| 2^-1088` over
the mask (`prEvent_not_maskOK`, each first block uniform on `|K|^17` values: `sum_class_start_le` at `BlockFree`
coins). In all, at most **`εLazy Qpre = (Qpre + 2^29) 2^-180`**.
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable.CoinsAlt

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover PcsQuotient WhirView
open OracleComp OracleSpec Common MerkleHide MerkleHide.KeccakLeaf
open PcsQuotient.EndToEnd Zk5FS.OpeningAlt
open scoped ENNReal

set_option autoImplicit false

noncomputable section

/-! ## The mask -/

theorem prEvent_exists_mem_gen {γ ι : Type} (D : ProbComp γ) (P : γ → ι → Prop) (p : ℝ≥0∞)
    (hP : ∀ e, Pr{let u ← D}[P u e] ≤ p) : ∀ l : List ι, Pr{let u ← D}[∃ e ∈ l, P u e] ≤ l.length * p
  | [] => by rw [(prEvent_eq_zero_iff _ _).2 fun _ _ ⟨e, he, _⟩ ↦ List.not_mem_nil he]; exact zero_le
  | a :: l => by
    calc Pr{let u ← D}[∃ e ∈ a :: l, P u e] ≤ Pr{let u ← D}[P u a ∨ ∃ e ∈ l, P u e] :=
          prEvent_mono _ _ _ fun u ⟨e, he, h⟩ ↦ by
            rcases List.mem_cons.1 he with rfl | he
            · exact Or.inl h
            · exact Or.inr ⟨e, he, h⟩
      _ ≤ p + l.length * p := (prEvent_or_le _ _ _).trans (add_le_add (hP a) (prEvent_exists_mem_gen D P p hP l))
      _ = (a :: l).length * p := by rw [List.length_cons, Nat.cast_succ]; ring

open Classical in
theorem prEvent_eq_sum_filter {Ω : Type} [Fintype Ω] (X : ProbComp Ω) (P : Ω → Prop) :
    Pr{let w ← X}[P w] = ∑ ω with P ω, Pr{let w ← X}[w = ω] := by
  rw [prEvent_eq_tsum_ite, tsum_fintype, Finset.sum_filter]

open Classical in
/-- **A leaf's first block is a given state** with probability at most `2^-1088` over the mask. -/
theorem prEvent_start_le (L : Layout) [SampleableType (Fin L.maskDim → K)]
    (hBF : ∀ i : Fin (nLeaves L), ∃ (q : Fin L.dv → E) (m nq : ℕ) (c : OpenCoins L.n m nq), L.BlockFree c q i.val)
    (D : Fin L.dataDim → K) (i : Fin (nLeaves L)) (x : KeccakState) :
    Pr{let ω ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[keccakChain.start (rowOf L D ω i) = x] ≤ pBlock := by
  obtain ⟨q, m, nq, c, hc⟩ := hBF i
  have h := sum_class_start_le c q i hc D (V := Unit) (fun _ ↦ ()) (fun _ _ _ ↦ rfl) 0 x
  rw [prEvent_eq_sum_filter]
  refine le_trans (Finset.sum_le_sum_of_subset fun ω hω ↦ ?_) (h.trans ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact hω
  · refine mul_le_of_le_one_right' ((ENNReal.sum_le_tsum _).trans (le_of_eq ?_))
    exact tsum_prEvent_eq_one _

theorem blockIn_rows_eq_start (L : Layout) (D : Fin L.dataDim → K) (ω : Fin L.maskDim → K) (i : Fin (nLeaves L)) :
    blockIn zeroSt (((Coins.rowsOf (L.table D ω) i.val).flatMap kBytes).take rate) =
      keccakChain.start (rowOf L D ω i) := rfl

open Classical in
/-- **Some leaf's first block is an input of `B`** with probability at most `2^(n−5) |B| 2^-1088`. -/
theorem prEvent_not_maskOK (L : Layout) [SampleableType (Fin L.maskDim → K)] (hn : 6 ≤ L.n)
    (hBF : ∀ i : Fin (nLeaves L), ∃ (q : Fin L.dv → E) (m nq : ℕ) (c : OpenCoins L.n m nq), L.BlockFree c q i.val)
    (D : Fin L.dataDim → K) (B : Edges) :
    Pr{let ω ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[¬ MaskOK L.n (L.table D ω) B] ≤
      (2 ^ (L.n - 5) : ℕ) * (B.length * pBlock) := by
  have hev : ∀ ω, ¬ MaskOK L.n (L.table D ω) B → ∃ i ∈ List.range (2 ^ (L.n - 5)), ∃ o ∈ B,
      ∃ hi : i < nLeaves L, keccakChain.start (rowOf L D ω ⟨i, hi⟩) = o.1 := by
    intro ω h
    unfold MaskOK at h
    push Not at h
    obtain ⟨i, hi, o, ho, he⟩ := h
    have hi' : i < 2 ^ (L.n - 5) := by rwa [show L.n - 6 + 1 = L.n - 5 by omega] at hi
    exact ⟨i, List.mem_range.2 hi', o, ho, hi', by rw [← blockIn_rows_eq_start]; exact he.symm⟩
  refine (prEvent_mono _ _ _ hev).trans ?_
  refine (prEvent_exists_mem_gen _ _ ((B.length : ℝ≥0∞) * pBlock) (fun i ↦ ?_) _).trans (le_of_eq (by simp))
  refine prEvent_exists_mem_gen _ (fun ω (o : KeccakState × KeccakState) ↦
    ∃ hi : i < nLeaves L, keccakChain.start (rowOf L D ω ⟨i, hi⟩) = o.1) _ (fun o ↦ ?_) B
  by_cases hi : i < nLeaves L
  · refine le_trans (prEvent_mono _ _ (fun ω ↦ keccakChain.start (rowOf L D ω ⟨i, hi⟩) = o.1)
      fun ω ⟨_, h⟩ ↦ h) ?_
    exact prEvent_start_le L hBF D ⟨i, hi⟩ o.1
  · rw [(prEvent_eq_zero_iff _ _).2 fun ω _ ⟨h, _⟩ ↦ hi h]
    exact zero_le

end

end V5zCore.PlainZkTable.CoinsAlt
