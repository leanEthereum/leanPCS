-- New here: fresh edges of the lazily sampled permutation, for π1's degenerate challenges.
module

public import LeanVM.Pcs.Complete.ExpReplay
public import LeanVM.Protocol.Compile.Rom.Encoding
public import Common.Sponge
public import Common.QueryCost

/-!
# Fresh edges of the lazily sampled permutation

`BadBound` (`Pi1/Complete/Core.lean`) is stated on the final edges of the experiment run against the lazily sampled
permutation (`Common.lazyRandomPermutationOracles`, newest edge first). Each new edge `(x, y)` is drawn when it is
added: a forward call `π x` draws `y` uniformly outside the edges' range, an inverse call `π⁻¹ y` draws `x` uniformly
outside their domain. So an edge that falls in a bad set of at most `b` points, the set chosen from the older edges
and the edge's other end, is unlikely.

* **`SomeBad B E`**: some edge `(x, y)` of `E` has `B E' x y`, `E'` the edges older than it.
* **`Pr_someBad_le`**: a computation of at most `N` calls of `π`, `π⁻¹`, run from edges with no bad edge (fewer than
  `2^255` edges with its calls), ends with a bad edge with probability at most `N · b / 2^1599`, when for every older
  edges `E'` each end of an edge leaves at most `b` points of the other in `B E'`.
-/

@[expose] public section

namespace Pi1.Complete.Bad

open OracleComp OracleSpec Common LeanVM.Semantics LeanPcs.Complete
open scoped ENNReal

/-- **A bad set of edges**: the edges older than an edge, its input, its output. -/
abbrev EdgeBad : Type := PermutationEdges KeccakState → KeccakState → KeccakState → Prop

/-- **Some edge is bad**, given the edges older than it. -/
def SomeBad (B : EdgeBad) : PermutationEdges KeccakState → Prop
  | [] => False
  | (x, y) :: E => B E x y ∨ SomeBad B E

/-- At most `b` points of `S` (each side's count of a bad set). -/
def CardLe (S : KeccakState → Prop) (b : ℕ) : Prop := ∀ s : Finset KeccakState, (∀ y ∈ s, S y) → s.card ≤ b

/-- **The count of the bad points of each end**: given older edges and one end of an edge, at most `b` points of
the other end are bad. -/
def Sparse (B : EdgeBad) (b : ℕ) : Prop :=
  (∀ E x, CardLe (fun y ↦ B E x y) b) ∧ ∀ E y, CardLe (fun x ↦ B E x y) b

/-- Half of `2^(k + 1)` is left after removing fewer than `2^255 ≤ 2^k`. -/
theorem half_le_sub {M n k L : ℕ} (hM : M = 2 ^ n) (hn : n = k + 1) (hL : L < 2 ^ 255) (hk : 255 ≤ k) :
    2 ^ k ≤ M - L := by
  subst hn
  have h1 : 2 ^ 255 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
  subst hM
  generalize 2 ^ k = a at *
  generalize 2 ^ 255 = c at *
  omega

section Generic

/-- The points outside a list of fewer than `2^255` of them, in a set of `2^1600`: at least `2^1599`. -/
theorem card_outside_ge_nat {S : Type} [Fintype S] [DecidableEq S] (hS : Fintype.card S = 2 ^ 1600) (l : List S) (hl : l.length < 2 ^ 255)
    [DecidablePred fun y : S ↦ y ∉ l] : 2 ^ 1599 ≤ (Finset.univ.filter fun y ↦ y ∉ l).card := by
  have h1 : (Finset.univ.filter fun y ↦ y ∉ l) = Finset.univ \ l.toFinset := by
    ext y; simp
  have h2 : (Finset.univ \ l.toFinset).card = Fintype.card S - l.toFinset.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have h3 : l.toFinset.card ≤ l.length := List.toFinset_card_le l
  rw [h1, h2]
  exact half_le_sub hS rfl (lt_of_le_of_lt h3 hl) (by norm_num)

/-- A finite set with at least `2^k` members has one. -/
theorem exists_of_two_pow_le {S : Type} {s : Finset S} {k : ℕ} (h : 2 ^ k ≤ s.card) : ∃ y, y ∈ s :=
  Finset.card_pos.mp (lt_of_lt_of_le (Nat.two_pow_pos k) h)

/-- **A fresh draw lands in a bad set** of at most `b` points with probability at most `b / 2^1599`. -/
theorem prEvent_uniformAvoiding_le {S : Type} [Fintype S] [DecidableEq S] [SampleableType S] (hS : Fintype.card S = 2 ^ 1600) (l : List S) (hl : l.length < 2 ^ 255)
    (P : S → Prop) {b : ℕ} (hP : ∀ s : Finset S, (∀ y ∈ s, P y) → s.card ≤ b) :
    Pr{let y ← uniformAvoiding l}[P y] ≤ (b : ℝ≥0∞) / 2 ^ 1599 := by
  have := Classical.decPred P
  have hne : ∃ y, y ∉ l := by
    obtain ⟨y, hy⟩ := exists_of_two_pow_le (card_outside_ge_nat hS l hl)
    exact ⟨y, (Finset.mem_filter.mp hy).2⟩
  rw [prEvent_uniformAvoiding hne P]
  refine ENNReal.div_le_div ?_ (by exact_mod_cast card_outside_ge_nat hS l hl)
  exact_mod_cast hP _ (by intro y hy; simp only [Finset.mem_filter] at hy; exact hy.2.2)

end Generic

/-- **One call's bad edge**: a call of `π` or `π⁻¹` from edges with no bad edge adds a bad one with probability at
most `cost · b / 2^1599`. -/
theorem prEvent_step_le {B : EdgeBad} {b : ℕ} (hB : Sparse B b) (t : RandomPermutationOracles.Domain)
    (E : PermutationEdges KeccakState) (hE : E.length < 2 ^ 255) (h0 : ¬ SomeBad B E) :
    Pr{let s ← (lazyRandomPermutationOracles t).run E}[SomeBad B s.2] ≤
      (permutationCallCost t : ℝ≥0∞) * ((b : ℝ≥0∞) / 2 ^ 1599) := by
  rcases t with n | q
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun s hs ↦ ?_) bot_le
    simp only [lazyRandomPermutationOracles] at hs
    simp only [add_apply_inl, StateT.run_monadLift, monadLift_self, bind_pure_comp, MonadAttach.support_map,
        support_liftM, OracleQuery.input_query, OracleQuery.cont_query, Set.range_id, Set.image_univ,
        Set.mem_range] at hs
    obtain ⟨y, rfl⟩ := hs
    exact h0
  · rcases q with x | y
    · simp only [lazyRandomPermutationOracles, lazyRandomPermutation, StateT.run_mk, permutationCallCost,
        Nat.cast_one, one_mul]
      split
      · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun s hs ↦ ?_) bot_le
        simp only [support_pure, Set.mem_singleton_iff] at hs
        subst hs
        exact h0
      · rw [prEvent_map]
        refine le_trans (prEvent_mono _ _ _ fun y hy ↦ ?_) (prEvent_uniformAvoiding_le LeanVM.Protocol.Compile.Rom.card_kstate (E.map Prod.snd) (by simp only [List.length_map]; exact hE)
          (fun y ↦ B E x y) (hB.1 E x))
        rcases hy with hy | hy
        · exact hy
        · exact absurd hy h0
    · simp only [lazyRandomPermutationOracles, lazyRandomPermutation, StateT.run_mk, permutationCallCost,
        Nat.cast_one, one_mul]
      split
      · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun s hs ↦ ?_) bot_le
        simp only [support_pure, Set.mem_singleton_iff] at hs
        subst hs
        exact h0
      · rw [prEvent_map]
        refine le_trans (prEvent_mono _ _ _ fun x hx ↦ ?_) (prEvent_uniformAvoiding_le LeanVM.Protocol.Compile.Rom.card_kstate (E.map Prod.fst) (by simp only [List.length_map]; exact hE)
          (fun x ↦ B E x y) (hB.2 E y))
        rcases hx with hx | hx
        · exact hx
        · exact absurd hx h0

/-- **Fresh edges**: a computation of at most `N` calls of `π`, `π⁻¹`, run from edges with no bad edge, fewer than
`2^255` of them with its calls, ends with a bad edge with probability at most `N · b / 2^1599`. -/
theorem Pr_someBad_le {B : EdgeBad} {b : ℕ} (hB : Sparse B b) {α : Type} (X : OracleComp RandomPermutationOracles α)
    {N : ℕ} (hX : QueryCostAtMost X permutationCallCost N) (E : PermutationEdges KeccakState)
    (hE : E.length + N < 2 ^ 255) (h0 : ¬ SomeBad B E) :
    Pr{let r ← (simulateQ lazyRandomPermutationOracles X).run E}[SomeBad B r.2] ≤
      (N : ℝ≥0∞) * ((b : ℝ≥0∞) / 2 ^ 1599) := by
  induction X using OracleComp.inductionOn generalizing N E with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure]
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun s hs ↦ ?_) bot_le
    simp only [support_pure, Set.mem_singleton_iff] at hs
    subst hs
    exact h0
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at hX
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind]
    have hc : permutationCallCost t ≤ N := hX.1
    refine le_trans (prEvent_bind_le_prEvent_add_of_support _ _ (fun s : RandomPermutationOracles.Range t × PermutationEdges KeccakState ↦ SomeBad B s.2)
      (fun r : α × PermutationEdges KeccakState ↦ SomeBad B r.2)
      (ε := ((N - permutationCallCost t : ℕ) : ℝ≥0∞) * ((b : ℝ≥0∞) / 2 ^ 1599)) fun s hs hn ↦ ?_) ?_
    · obtain ⟨-, hl⟩ := step_ext t E (by omega) s hs
      exact ih s.1 (hX.2 s.1) s.2 (by omega) hn
    · refine le_trans (add_le_add (prEvent_step_le hB t E (by omega) h0) le_rfl) ?_
      rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hc]

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.Pr_someBad_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.Pr_someBad_le
