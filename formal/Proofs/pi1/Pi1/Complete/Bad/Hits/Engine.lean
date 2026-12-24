-- New here: fresh edges with bad sets that grow with the older edges (collisions), and unions of bad sets.
module

public import Pi1.Complete.Bad.Reduce

/-!
# Fresh edges: bad sets that grow with the edges

`Pr_someBad_le` (`Bad/Engine.lean`) bounds a bad set of at most `b` points of each end, whatever the older edges.
A collision set (an edge's answer equal, on some bytes, to an older edge's) has at most `k · |E'|` bad points, `E'`
the older edges: **`Pr_someBad_le_len`** bounds such a set, for a count `b` monotone in the older edges' number, by
`N · b (L + N) / 2^1599` after `N` calls from `L` edges (quadratic for a collision set). **`Sparse.or`**: the union
of two bad sets is sparse with the sum of their counts.
-/

@[expose] public section

namespace Pi1.Complete.Bad

open OracleComp OracleSpec Common LeanVM.Semantics LeanPcs.Complete
open scoped ENNReal

/-- **A bad set whose count grows with the older edges**: each end of an edge leaves at most `b |E'|` bad points of
the other, `E'` the edges older than it. -/
def SparseLen (B : EdgeBad) (b : ℕ → ℕ) : Prop :=
  (∀ E x, CardLe (fun y ↦ B E x y) (b E.length)) ∧ ∀ E y, CardLe (fun x ↦ B E x y) (b E.length)

/-- The bad set cut to fewer than `M` older edges. -/
def Capped (B : EdgeBad) (M : ℕ) : EdgeBad := fun E x y ↦ E.length < M ∧ B E x y

/-- A bad edge of edges of at most `M` is a bad edge of the cut set. -/
theorem someBad_capped {B : EdgeBad} {M : ℕ} : ∀ {F : PermutationEdges KeccakState}, SomeBad B F →
    F.length ≤ M → SomeBad (Capped B M) F
  | [], h, _ => h
  | (_, _) :: E, h, hF => by
    simp only [List.length_cons] at hF
    rcases h with h | h
    · exact Or.inl ⟨by omega, h⟩
    · exact Or.inr (someBad_capped h (by omega))

/-- A set of points of a predicate that implies `False` has no point. -/
theorem cardLe_of_empty {S : KeccakState → Prop} (h : ∀ y, ¬ S y) (b : ℕ) : CardLe S b := by
  intro s hs
  rw [Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun y hy ↦ h y (hs y hy))]
  exact Nat.zero_le _

/-- A count implies every larger one. -/
theorem CardLe.mono {S : KeccakState → Prop} {b c : ℕ} (h : CardLe S b) (hbc : b ≤ c) : CardLe S c :=
  fun s hs ↦ (h s hs).trans hbc

/-- A smaller set has the count of a larger one. -/
theorem CardLe.of_imp {S T : KeccakState → Prop} {b : ℕ} (h : CardLe T b) (hST : ∀ y, S y → T y) :
    CardLe S b := fun s hs ↦ h s fun y hy ↦ hST y (hs y hy)

/-- The cut set is sparse with the count at its cut, for a monotone count. -/
theorem sparse_capped {B : EdgeBad} {b : ℕ → ℕ} (hB : SparseLen B b) (hb : Monotone b) (M : ℕ) :
    Sparse (Capped B M) (b M) := by
  constructor
  · intro E x
    by_cases hE : E.length < M
    · exact (CardLe.of_imp (hB.1 E x) fun _ h ↦ h.2).mono (hb hE.le)
    · exact cardLe_of_empty (fun y h ↦ hE h.1) _
  · intro E y
    by_cases hE : E.length < M
    · exact (CardLe.of_imp (hB.2 E y) fun _ h ↦ h.2).mono (hb hE.le)
    · exact cardLe_of_empty (fun x h ↦ hE h.1) _

/-- **Fresh edges, a count growing with the edges**: a computation of at most `N` calls, run from `L` edges with no
bad edge (`L + N < 2^255`), ends with a bad edge with probability at most `N · b (L + N) / 2^1599`. -/
theorem Pr_someBad_le_len {B : EdgeBad} {b : ℕ → ℕ} (hB : SparseLen B b) (hb : Monotone b) {α : Type}
    (X : OracleComp RandomPermutationOracles α) {N : ℕ} (hX : QueryCostAtMost X permutationCallCost N)
    (E : PermutationEdges KeccakState) (hE : E.length + N < 2 ^ 255) (h0 : ¬ SomeBad B E) :
    Pr{let r ← (simulateQ lazyRandomPermutationOracles X).run E}[SomeBad B r.2] ≤
      (N : ℝ≥0∞) * ((b (E.length + N) : ℝ≥0∞) / 2 ^ 1599) := by
  refine le_trans (LeanPcs.Zk.prEvent_mono_of_support _ _ (fun r ↦ SomeBad (Capped B (E.length + N)) r.2)
    fun r hr h ↦ someBad_capped h (ext_of_support hX E hE r hr).2) ?_
  exact Pr_someBad_le (sparse_capped hB hb _) X hX E hE fun h ↦ h0 (by
    have key : ∀ F : PermutationEdges KeccakState, SomeBad (Capped B (E.length + N)) F → SomeBad B F := by
      intro F
      induction F with
      | nil => exact id
      | cons e F ih => rcases e with ⟨x, y⟩; rintro (h | h); exacts [Or.inl h.2, Or.inr (ih h)]
    exact key E h)

/-- **The union of two counted sets** is counted by the sum. -/
theorem CardLe.or {S T : KeccakState → Prop} {a b : ℕ} (hS : CardLe S a) (hT : CardLe T b) :
    CardLe (fun y ↦ S y ∨ T y) (a + b) := by
  intro s hs
  classical
  rw [← Finset.card_filter_add_card_filter_not (s := s) S]
  refine Nat.add_le_add (hS _ fun y hy ↦ (Finset.mem_filter.mp hy).2) (hT _ fun y hy ↦ ?_)
  obtain ⟨hy, hn⟩ := Finset.mem_filter.mp hy
  exact (hs y hy).resolve_left hn

/-- **The union of two sparse sets** is sparse with the sum of their counts. -/
theorem Sparse.or {B C : EdgeBad} {a b : ℕ} (hB : Sparse B a) (hC : Sparse C b) :
    Sparse (fun E x y ↦ B E x y ∨ C E x y) (a + b) :=
  ⟨fun E x ↦ (hB.1 E x).or (hC.1 E x), fun E y ↦ (hB.2 E y).or (hC.2 E y)⟩

/-- **The union of two counted sets growing with the edges.** -/
theorem SparseLen.or {B C : EdgeBad} {a b : ℕ → ℕ} (hB : SparseLen B a) (hC : SparseLen C b) :
    SparseLen (fun E x y ↦ B E x y ∨ C E x y) (fun L ↦ a L + b L) :=
  ⟨fun E x ↦ (hB.1 E x).or (hC.1 E x), fun E y ↦ (hB.2 E y).or (hC.2 E y)⟩

/-- A sparse set is counted with a constant count. -/
theorem Sparse.len {B : EdgeBad} {b : ℕ} (hB : Sparse B b) : SparseLen B fun _ ↦ b := hB

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.Pr_someBad_le_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.Pr_someBad_le_len

/-- info: 'Pi1.Complete.Bad.Sparse.or' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.Sparse.or
