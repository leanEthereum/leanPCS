-- Adapted from the completeness proof of `formal/Proofs/pi1` at `9c933c59a` (`Pi1/Complete/Bad/Engine.lean`,
-- `Hits/Engine.lean`, `Hits/Window.lean`, `Bind/Chain.lean`, `Y/Walk.lean`).
module

public import PcsUse.Honest
public import PcsUse.Rate.Count
public import PcsUse.Rate.Run
public import PcsUse.Rate.Fresh
public import LeanPcs.Complete.ExpReplay
public import LeanPcs.Sponge320
public import LeanPcs.Protocol.Compile.Rom.Encoding

/-!
# Bad edges of the lazily sampled permutation

The lazily sampled permutation (`Common.lazyRandomPermutationOracles`) keeps its edges newest first. A call
adds at most one edge. A forward call `π x` draws `y` uniformly outside the range, and an inverse call `π⁻¹ y` draws
`x` uniformly outside the domain. A bad set of edges (`EdgeBad`) names the bad edges from the edges older than them.
If each end of an edge leaves at most `b L` bad points of the other end, `L` the number of older edges (`SparseLen`),
a new edge is bad with probability at most `b L / 2^1599`. So a run ends with a bad edge that has fewer than `M` older
edges (`Capped`) with probability at most `M · b M / 2^1599`, whatever the number of its calls (**`Pr_someBad_le`**).

A state's capacity (`capOf`) is what absorbing a block keeps, and a sponge starts at the capacity `capZero`. The bad
edges of a challenge (**`ChalBad P`**) continue a sponge, and their output's first challenge is in `P` or their
output's capacity is an older input's or their own input's. They are sparse (`sparseLen_chalBad`). A sponge's chain
of calls whose last output's first challenge is in `P` leaves one of them (**`chain_bad`**).
-/

@[expose] public section

namespace Pi1.Proof.Bad

open OracleComp OracleSpec LeanPcs Common LeanVM.Protocol.KeccakHash
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Parameters (keccakRC keccakRho keccakPi)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open scoped ENNReal

/-- **A bad set of edges.** It takes the edges older than an edge, the edge's input and the edge's output. -/
abbrev EdgeBad : Type := PermutationEdges KeccakState → KeccakState → KeccakState → Prop

/-- **Some edge is bad**, given the edges older than it. -/
def SomeBad (B : EdgeBad) : PermutationEdges KeccakState → Prop
  | [] => False
  | (x, y) :: E => B E x y ∨ SomeBad B E

/-- At most `b` states satisfy `S`. -/
def CardLe (S : KeccakState → Prop) (b : ℕ) : Prop := ∀ s : Finset KeccakState, (∀ y ∈ s, S y) → s.card ≤ b

/-- **Each end of an edge leaves at most `b L` bad points of the other end**, `L` the number of older edges. -/
def SparseLen (B : EdgeBad) (b : ℕ → ℕ) : Prop :=
  (∀ E x, CardLe (fun y ↦ B E x y) (b E.length)) ∧ ∀ E y, CardLe (fun x ↦ B E x y) (b E.length)

/-- The bad set cut to the edges with fewer than `M` older edges. -/
def Capped (B : EdgeBad) (M : ℕ) : EdgeBad := fun E x y ↦ E.length < M ∧ B E x y

theorem CardLe.mono {S : KeccakState → Prop} {b c : ℕ} (h : CardLe S b) (hbc : b ≤ c) : CardLe S c :=
  fun s hs ↦ (h s hs).trans hbc

theorem CardLe.of_imp {S T : KeccakState → Prop} {b : ℕ} (h : CardLe T b) (hST : ∀ y, S y → T y) : CardLe S b :=
  fun s hs ↦ h s fun y hy ↦ hST y (hs y hy)

theorem CardLe.or {S T : KeccakState → Prop} {a b : ℕ} (hS : CardLe S a) (hT : CardLe T b) :
    CardLe (fun y ↦ S y ∨ T y) (a + b) := by
  intro s hs
  classical
  rw [← Finset.card_filter_add_card_filter_not (s := s) S]
  refine Nat.add_le_add (hS _ fun y hy ↦ (Finset.mem_filter.mp hy).2) (hT _ fun y hy ↦ ?_)
  obtain ⟨hy, hn⟩ := Finset.mem_filter.mp hy
  exact (hs y hy).resolve_left hn

/-- An edge with the older edges `E'` is bad in the edges if it is in the set. -/
theorem someBad_of_split {B : EdgeBad} {x y : KeccakState} {E' : PermutationEdges KeccakState} :
    ∀ (A : PermutationEdges KeccakState), B E' x y → SomeBad B (A ++ (x, y) :: E')
  | [], h => Or.inl h
  | (_, _) :: A, h => Or.inr (someBad_of_split A h)

/-! ## Fresh edges -/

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

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 2048 in
/-- The states outside a list of fewer than `2^255` of them, in a set of `2^1600`, are at least `2^1599`. -/
theorem card_outside_ge {S : Type} [Fintype S] [DecidableEq S] (hS : Fintype.card S = 2 ^ 1600) (l : List S)
    (hl : l.length < 2 ^ 255) [DecidablePred fun y : S ↦ y ∉ l] :
    2 ^ 1599 ≤ (Finset.univ.filter fun y ↦ y ∉ l).card := by
  have h1 : (Finset.univ.filter fun y ↦ y ∉ l) = Finset.univ \ l.toFinset := by
    ext y
    simp
  rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  exact half_le_sub hS rfl ((List.toFinset_card_le l).trans_lt hl) (by norm_num)

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 2048 in
/-- **A fresh draw lands in a set of at most `b` points** with probability at most `b / 2^1599`. -/
theorem prEvent_uniformAvoiding_le {S : Type} [Fintype S] [DecidableEq S] [SampleableType S]
    (hS : Fintype.card S = 2 ^ 1600) (l : List S) (hl : l.length < 2 ^ 255) (P : S → Prop) {b : ℕ}
    (hP : ∀ s : Finset S, (∀ y ∈ s, P y) → s.card ≤ b) :
    Pr{let y ← uniformAvoiding l}[P y] ≤ (b : ℝ≥0∞) / 2 ^ 1599 := by
  have := Classical.decPred P
  have hne : ∃ y, y ∉ l := by
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (lt_of_lt_of_le (Nat.two_pow_pos 1599) (card_outside_ge hS l hl))
    exact ⟨y, (Finset.mem_filter.mp hy).2⟩
  rw [prEvent_uniformAvoiding hne P]
  refine ENNReal.div_le_div ?_ (by exact_mod_cast card_outside_ge hS l hl)
  exact_mod_cast hP _ (by intro y hy; simp only [Finset.mem_filter] at hy; exact hy.2.2)

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 2048 in
/-- **One call** keeps the edges, or adds one edge. The new edge is bad with probability at most `b M / 2^1599` when
it has fewer than `M` older edges, and never else. -/
theorem step_cases {B : EdgeBad} {b : ℕ → ℕ} (hB : SparseLen B b) (hb : Monotone b) {M : ℕ} (hM : M ≤ 2 ^ 255)
    (t : RandomPermutationOracles.Domain) (E : PermutationEdges KeccakState) (h0 : ¬ SomeBad (Capped B M) E) :
    (∀ s ∈ support ((lazyRandomPermutationOracles t).run E), s.2 = E) ∨
      (∀ s ∈ support ((lazyRandomPermutationOracles t).run E), s.2.length = E.length + 1) ∧
        Pr{let s ← (lazyRandomPermutationOracles t).run E}[SomeBad (Capped B M) s.2] ≤
          if E.length < M then (b M : ℝ≥0∞) / 2 ^ 1599 else 0 := by
  rcases t with n | q
  · left
    intro s hs
    simp only [lazyRandomPermutationOracles] at hs
    simp only [add_apply_inl, StateT.run_monadLift, monadLift_self, bind_pure_comp, MonadAttach.support_map,
      support_liftM, OracleQuery.input_query, OracleQuery.cont_query, Set.range_id, Set.image_univ,
      Set.mem_range] at hs
    obtain ⟨y, rfl⟩ := hs
    rfl
  rcases q with x | y <;> simp only [lazyRandomPermutationOracles, lazyRandomPermutation, StateT.run_mk] <;> split
  · left
    intro s hs
    simp only [support_pure, Set.mem_singleton_iff] at hs
    rw [hs]
  · refine Or.inr ⟨fun s hs ↦ ?_, ?_⟩
    · simp only [support_map, Set.mem_image] at hs
      obtain ⟨y, -, rfl⟩ := hs
      simp
    · rw [prEvent_map]
      refine (prEvent_mono _ _ (fun y ↦ E.length < M ∧ B E x y) fun z hz ↦ hz.resolve_right h0).trans ?_
      split_ifs with hE
      · refine (prEvent_mono _ _ _ fun y hy ↦ hy.2).trans ((prEvent_uniformAvoiding_le
          Protocol.Compile.Rom.card_kstate _ (by rw [List.length_map]; omega) _ (hB.1 E x)).trans ?_)
        exact ENNReal.div_le_div_right (by exact_mod_cast hb hE.le) _
      · exact le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun y _ hy ↦ hE hy.1)
  · left
    intro s hs
    simp only [support_pure, Set.mem_singleton_iff] at hs
    rw [hs]
  · refine Or.inr ⟨fun s hs ↦ ?_, ?_⟩
    · simp only [support_map, Set.mem_image] at hs
      obtain ⟨x, -, rfl⟩ := hs
      simp
    · rw [prEvent_map]
      refine (prEvent_mono _ _ (fun x ↦ E.length < M ∧ B E x y) fun z hz ↦ hz.resolve_right h0).trans ?_
      split_ifs with hE
      · refine (prEvent_mono _ _ _ fun x hx ↦ hx.2).trans ((prEvent_uniformAvoiding_le
          Protocol.Compile.Rom.card_kstate _ (by rw [List.length_map]; omega) _ (hB.2 E y)).trans ?_)
        exact ENNReal.div_le_div_right (by exact_mod_cast hb hE.le) _
      · exact le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun x _ hx ↦ hE hx.1)

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 2048 in
/-- **Bad edges with fewer than `M` older edges.** A computation run from edges with no such bad edge ends with one
with probability at most `(M - L) · b M / 2^1599`, `L` the number of edges it starts from, whatever its calls. -/
theorem Pr_someBad_le {B : EdgeBad} {b : ℕ → ℕ} (hB : SparseLen B b) (hb : Monotone b) {M : ℕ}
    (hM : M ≤ 2 ^ 255) {α : Type} (X : OracleComp RandomPermutationOracles α) (E : PermutationEdges KeccakState)
    (h0 : ¬ SomeBad (Capped B M) E) :
    Pr{let r ← (simulateQ lazyRandomPermutationOracles X).run E}[SomeBad (Capped B M) r.2] ≤
      ((M - E.length : ℕ) : ℝ≥0∞) * ((b M : ℝ≥0∞) / 2 ^ 1599) := by
  induction X using OracleComp.inductionOn generalizing E with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure]
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun s hs ↦ ?_) bot_le
    simp only [support_pure, Set.mem_singleton_iff] at hs
    subst hs
    exact h0
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind]
    rcases step_cases hB hb hM t E h0 with hs | ⟨hs, hstep⟩
    · refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun s ↦ SomeBad (Capped B M) s.2) _
        (ε := ((M - E.length : ℕ) : ℝ≥0∞) * ((b M : ℝ≥0∞) / 2 ^ 1599)) fun s hs' hn ↦ ?_).trans (le_of_eq ?_)
      · simpa only [hs s hs'] using ih s.1 s.2 hn
      · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun s hs' ↦ by rw [hs s hs']; exact h0, zero_add]
    · refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun s ↦ SomeBad (Capped B M) s.2) _
        (ε := ((M - (E.length + 1) : ℕ) : ℝ≥0∞) * ((b M : ℝ≥0∞) / 2 ^ 1599)) fun s hs' hn ↦ ?_).trans
        ((add_le_add_left hstep _).trans ?_)
      · simpa only [hs s hs'] using ih s.1 s.2 hn
      · split_ifs with hE
        · rw [show M - E.length = M - (E.length + 1) + 1 by omega, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
            add_comm]
        · rw [show M - (E.length + 1) = 0 by omega, show M - E.length = 0 by omega]
          simp

/-! ## Capacities and challenges -/

section Counts

/- The enumerations of the byte vectors must never be unfolded by unification. -/
attribute [local irreducible] instFintypeVector

open PcsUse.Rate (RateAns chalsOf card_rateAns card_chals_le challengeAt_rateOf)

/-- The capacity of a state, the part that absorbing a block keeps. -/
def capOf (x : KeccakState) : KCap := (pcsKit.state x).2

/-- The capacity of a sponge's first state. -/
def capZero : KCap := pcsKit.iv.2

/-- **The states whose capacity is one of a list's** are at most its length times `2^1088`. -/
theorem cardLe_capMem (cs : List KCap) : CardLe (fun x ↦ capOf x ∈ cs) (cs.length * 2 ^ 1088) := by
  intro s hs
  classical
  have hsub : s.map pcsKit.state.toEmbedding ⊆ (Finset.univ : Finset RateAns) ×ˢ cs.toFinset := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, List.mem_toFinset.mpr (hs x hx)⟩
  calc s.card = (s.map pcsKit.state.toEmbedding).card := (Finset.card_map _).symm
    _ ≤ _ := Finset.card_le_card hsub
    _ = 2 ^ 1088 * cs.toFinset.card := by rw [Finset.card_product, Finset.card_univ, card_rateAns]
    _ ≤ cs.length * 2 ^ 1088 := by rw [mul_comm]; exact Nat.mul_le_mul_right _ (List.toFinset_card_le cs)

/-- The first challenge of an output, its rate's bytes `16 … 40`. -/
def chalOf (y : KeccakState) : LeanVM.Parameters.E := Spec.Chain.challengeAt (Spec.rateBytes y) 0

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 2048 in
open Classical in
/-- **The outputs whose first challenge is in `P`** are at most `|P| · 2^1408`. -/
theorem cardLe_chal (P : Finset LeanVM.Parameters.E) : CardLe (fun y ↦ chalOf y ∈ P) (P.card * 2 ^ 1408) := by
  intro s hs
  let S : Finset (List LeanVM.Parameters.E) := P.image fun a ↦ [a]
  have hsub : s.map pcsKit.state.toEmbedding ⊆
      (Finset.univ.filter fun a : RateAns ↦ chalsOf 1 a ∈ S) ×ˢ (Finset.univ : Finset KCap) := by
    intro u hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hu
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨_, hs y hy, ?_⟩⟩,
      Finset.mem_univ _⟩
    have h := challengeAt_rateOf (pcsKit.state y) 0
    rw [Equiv.symm_apply_apply] at h
    show [chalOf y] = (List.range 1).map _
    rw [chalOf, h]
    rfl
  calc s.card = (s.map pcsKit.state.toEmbedding).card := (Finset.card_map _).symm
    _ ≤ _ := Finset.card_le_card hsub
    _ = (Finset.univ.filter fun a : RateAns ↦ chalsOf 1 a ∈ S).card * 2 ^ 512 := by
        rw [Finset.card_product, Finset.card_univ, card_kCap]
    _ ≤ S.card * 2 ^ (1088 - 192 * 1) * 2 ^ 512 := Nat.mul_le_mul_right _ (card_chals_le (by norm_num) S)
    _ ≤ P.card * 2 ^ 1408 := by
        rw [mul_assoc, ← pow_add]
        exact Nat.mul_le_mul_right _ Finset.card_image_le

/-- **An input that continues a sponge.** Its capacity is an older output's or a sponge's first. -/
def SpongeIn (E : PermutationEdges KeccakState) (x : KeccakState) : Prop :=
  (∃ e ∈ E, capOf x = capOf e.2) ∨ capOf x = capZero

/-- **The bad edges of a challenge in `P`.** The input continues a sponge, and the output's first challenge is in `P`
or the output's capacity is an older input's or the edge's own input's. -/
def ChalBad (P : Finset LeanVM.Parameters.E) : EdgeBad := fun E x y ↦
  SpongeIn E x ∧ (chalOf y ∈ P ∨ (∃ e ∈ E, capOf y = capOf e.1) ∨ capOf y = capOf x)

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 2048 in
/-- **The bad edges of a challenge are sparse**, at most `|P| · 2^1408 + (L + 1) · 2^1088` points of either end. -/
theorem sparseLen_chalBad (P : Finset LeanVM.Parameters.E) :
    SparseLen (ChalBad P) fun L ↦ P.card * 2 ^ 1408 + (L + 1) * 2 ^ 1088 := by
  constructor
  · intro E x
    refine CardLe.of_imp ((cardLe_chal P).or (cardLe_capMem (capOf x :: E.map fun e ↦ capOf e.1)) |>.mono
      (le_of_eq (by rw [List.length_cons, List.length_map]))) fun y hy ↦ ?_
    rcases hy.2 with h | ⟨e, he, hc⟩ | hc
    · exact Or.inl h
    · exact Or.inr (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, hc.symm⟩))
    · rw [hc]
      exact Or.inr List.mem_cons_self
  · intro E y
    refine CardLe.of_imp ((cardLe_capMem (capZero :: E.map fun e ↦ capOf e.2)).mono
      (by rw [List.length_cons, List.length_map]; exact Nat.le_add_left _ _)) fun x hx ↦ ?_
    rcases hx.1 with ⟨e, he, hc⟩ | hc
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, hc.symm⟩)
    · rw [hc]
      exact List.mem_cons_self

end Counts

/-- An edge at a later position of the same edges is older. -/
theorem mem_older {A A' E E' : PermutationEdges KeccakState} {e e' : KeccakState × KeccakState}
    (h : A ++ e :: E = A' ++ e' :: E') (hlt : A.length < A'.length) : e' ∈ E := by
  have h1 : (A ++ e :: E)[A'.length]? = some e' := by rw [h]; simp
  rw [List.getElem?_append_right (by omega)] at h1
  obtain ⟨k, hk⟩ : ∃ k, A'.length - A.length = k + 1 := ⟨A'.length - A.length - 1, by omega⟩
  rw [hk, List.getElem?_cons_succ] at h1
  exact List.mem_of_getElem? h1

/-- **A sponge's chain of calls leaves a bad edge of a challenge.** If each call `x_i → y_i` (`i ≤ n`) is an edge
with fewer than `M` older edges, `x_0` has a sponge's first capacity, `x_(i+1)` has `y_i`'s, and the first challenge
of `y_n` is in `P`, then the edges hold a bad edge of `ChalBad P` with fewer than `M` older edges. -/
theorem chain_bad {P : Finset LeanVM.Parameters.E} {M : ℕ} (F : PermutationEdges KeccakState) (x y : ℕ → KeccakState)
    (n : ℕ) (A E' : ℕ → PermutationEdges KeccakState) (hF : ∀ i ≤ n, F = A i ++ (x i, y i) :: E' i)
    (hM : ∀ i ≤ n, (E' i).length < M) (h0 : capOf (x 0) = capZero)
    (hstep : ∀ i < n, capOf (x (i + 1)) = capOf (y i)) (hP : chalOf (y n) ∈ P) :
    SomeBad (Capped (ChalBad P) M) F := by
  have edge : ∀ i ≤ n, ChalBad P (E' i) (x i) (y i) → SomeBad (Capped (ChalBad P) M) F := fun i hi h ↦ by
    rw [hF i hi]
    exact someBad_of_split _ ⟨hM i hi, h⟩
  have older : ∀ i j, i ≤ n → j ≤ n → (A i).length < (A j).length → (x j, y j) ∈ E' i :=
    fun i j hi hj h ↦ mem_older ((hF i hi).symm.trans (hF j hj)) h
  by_cases hex : ∃ i, i < n ∧ (A i).length ≤ (A (i + 1)).length
  · classical
    let i := Nat.find hex
    have hi : i < n ∧ (A i).length ≤ (A (i + 1)).length := Nat.find_spec hex
    have hmin : ∀ j < i, ¬ (j < n ∧ (A j).length ≤ (A (j + 1)).length) := fun j hj ↦ Nat.find_min hex hj
    refine edge i (by omega) ⟨?_, Or.inr ?_⟩
    · rcases Nat.eq_zero_or_pos i with hi0 | hipos
      · right
        rw [hi0]
        exact h0
      · have hlt : (A i).length < (A (i - 1)).length := by
          have := hmin (i - 1) (by omega)
          rw [Nat.sub_add_cancel hipos] at this
          omega
        refine Or.inl ⟨_, older i (i - 1) (by omega) (by omega) hlt, ?_⟩
        have := hstep (i - 1) (by omega)
        rwa [Nat.sub_add_cancel hipos] at this
    · rcases Nat.lt_or_eq_of_le hi.2 with hlt | heq
      · exact Or.inl ⟨_, older i (i + 1) (by omega) (by omega) hlt, (hstep i hi.1).symm⟩
      · right
        have e := List.append_inj ((hF i (by omega)).symm.trans (hF (i + 1) (by omega))) heq
        have e' := (Prod.mk.inj (List.cons.inj e.2).1).1
        rw [← hstep i hi.1, ← e']
  · have hord : ∀ i < n, (A (i + 1)).length < (A i).length := fun i hi ↦ by
      by_contra h
      exact hex ⟨i, hi, by omega⟩
    refine edge n le_rfl ⟨?_, Or.inl hP⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Or.inr h0
    · refine Or.inl ⟨_, older n (n - 1) le_rfl (by omega) ?_, ?_⟩
      · have := hord (n - 1) (by omega)
        rwa [Nat.sub_add_cancel hn] at this
      · have := hstep (n - 1) (by omega)
        rwa [Nat.sub_add_cancel hn] at this

end Pi1.Proof.Bad

end
