-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s last hybrid C2 ≈ C3): every leaf's chain programmed against the opened leaves' only.
-- The costs and their averaging are WP-H's (`MerkleHide.step_close`, `avg_hybCost`, `formal/MerkleHide`), here for
-- the simulator's state (the permutation's own edges, the programmed edges behind them, `progOracle`).
import MerkleHide

/-!
# Every leaf programmed against the opened leaves only

The simulator's oracle (`ZK5End`'s `progOracle`, on the edges alone `pImpl V`: coins forwarded, `π`, `π⁻¹` the lazily
sampled permutation with the programmed edges `V` behind its own) answers a computation alike whether `V` holds
**every** leaf's chain (`allChains`, `simOpen`'s `programLeaves`) or only the **opened** leaves' (`openChains`,
`adaptHyb`'s `programOpened`), both in increasing leaf order, in front of the same programmed edges `W`, unless a call
reaches an unopened chain: a forward call at one of its inputs (`hidIn`), an inverse call at one of its outputs
(`hidOut`), or a fresh answer landing on one.

* **`step_close_open`**: each step is within `openCost` (`1` at a call reaching an unopened chain, plus the chance
  that the second oracle's fresh answer lands on an unopened chain's state); so the two runs of a computation are
  within its expected cost (`close_run_open`, MerkleHide's `close_simulateQ`).
* **`sum_openCost_le`**, **`avg_open`**: averaged over a set `HΩ ×ˢ ysSet c dg R yr` of masks and chain answers
  (the masks agreeing on the opened rows, each unopened leaf's first input taking any value on at most a `p` share
  of `HΩ`'s weight; the answers with the given digests and opened answers), a step costs at most
  `β = N (p + L/|S|) + N (L/|S| + 1/F)` (`MerkleHide.hybBeta`) a call of `π`, `π⁻¹`, so a computation of `Q` calls at
  most `Q · β` (`MerkleHide.avg_expCost`, the leak trivial: the opened chains are the same on the set).
* **`close_all_open`**, **`close_open_all`**: for any distribution of the mask and the answers supported on such a
  set with weights `μ ω · w`, the two runs mixed over it are within `Q · β`, both ways.

At Keccak-f[1600] (`N ≤ 2^23` leaves, `L = 3`, `|S| = 2^1600`, `F = 2^1344`, `p = pBlock = 2^-1088`):
`β ≤ 2^23 (2^-1088 + 6 · 2^-1600 + 2^-1344)`.
-/

open OracleComp OracleSpec Common
open scoped ENNReal

set_option autoImplicit false

namespace V5z.LeafProg

open MerkleHide
open PcsQuotient.EndToEnd (CloseF)

noncomputable section

variable {S Ω Row Dg : Type} {N L : ℕ}

/-! ### The oracle on the edges alone -/

section Oracle

variable [DecidableEq S] [Fintype S] [SampleableType S]

/-- **The simulator's oracle on the edges alone**, the programmed edges `V` fixed: coins forwarded, `π`, `π⁻¹` the
lazily sampled permutation with `V` behind its own edges (`PlainZkTable.Emulate.progE` at Keccak-f[1600]). -/
def pImpl (V : PermutationEdges S) :
    QueryImpl (unifSpec + permutationOracleSpec S) (StateT (PermutationEdges S) ProbComp)
  | .inl n => StateT.mk fun E ↦ (fun u ↦ (u, E)) <$> (liftM (unifSpec.query n) : ProbComp (Fin (n + 1)))
  | .inr q => permWith V q

end Oracle

/-- **The cost that counts the calls of `π`, `π⁻¹`** (`permutationCallCost` at Keccak-f[1600]). -/
def pCost : (unifSpec + permutationOracleSpec S).Domain → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-! ### The chains -/

/-- **Every leaf's chain**, leaf `0` first (`simOpen`'s `programLeaves`). -/
def allChains (c : Chain S Row Dg L) (row : Fin N → Row) (ys : Ys N L S) : PermutationEdges S :=
  (List.finRange N).flatMap fun i ↦ c.edges (row i) (ys i)

/-- **The opened leaves' chains**, in increasing order (`adaptHyb`'s `programOpened` on `revList`). -/
def openChains (c : Chain S Row Dg L) (row : Fin N → Row) (ys : Ys N L S) (R : Finset (Fin N)) :
    PermutationEdges S :=
  ((List.finRange N).filter (· ∈ R)).flatMap fun i ↦ c.edges (row i) (ys i)

section Lookup

variable [DecidableEq S]

theorem fl_append (l₁ l₂ : PermutationEdges S) (x : S) :
    forwardLookup (l₁ ++ l₂) x = (forwardLookup l₁ x).or (forwardLookup l₂ x) := by
  induction l₁ with
  | nil => simp [forwardLookup]
  | cons e l ih =>
    obtain ⟨a, b⟩ := e
    simp only [List.cons_append, forwardLookup]
    split_ifs <;> simp [ih]

theorem il_append (l₁ l₂ : PermutationEdges S) (y : S) :
    inverseLookup (l₁ ++ l₂) y = (inverseLookup l₁ y).or (inverseLookup l₂ y) := by
  induction l₁ with
  | nil => simp [inverseLookup]
  | cons e l ih =>
    obtain ⟨a, b⟩ := e
    simp only [List.cons_append, inverseLookup]
    split_ifs <;> simp [ih]

theorem fl_none_of {l : PermutationEdges S} {x : S} (h : ∀ e ∈ l, e.1 ≠ x) : forwardLookup l x = none := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨a, b⟩ := e
    simp only [forwardLookup]
    rw [if_neg (h _ List.mem_cons_self), ih fun e he ↦ h e (List.mem_cons_of_mem _ he)]

theorem il_none_of {l : PermutationEdges S} {y : S} (h : ∀ e ∈ l, e.2 ≠ y) : inverseLookup l y = none := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨a, b⟩ := e
    simp only [inverseLookup]
    rw [if_neg (h _ List.mem_cons_self), ih fun e he ↦ h e (List.mem_cons_of_mem _ he)]

/-- **Dropping lists no input of which is `x`** keeps the forward lookup. -/
theorem fl_filter_flatMap {ι : Type} (l : List ι) (q : ι → Bool) (f : ι → PermutationEdges S) (x : S)
    (h : ∀ i ∈ l, q i = false → ∀ e ∈ f i, e.1 ≠ x) :
    forwardLookup ((l.filter q).flatMap f) x = forwardLookup (l.flatMap f) x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih fun i hi ↦ h i (List.mem_cons_of_mem _ hi)
    by_cases hq : q a = true
    · rw [List.filter_cons_of_pos hq, List.flatMap_cons, List.flatMap_cons, fl_append, fl_append, ih']
    · have hq' : q a = false := by simpa using hq
      rw [List.filter_cons_of_neg hq, List.flatMap_cons, fl_append, ih',
        fl_none_of (h a List.mem_cons_self hq'), Option.none_or]

/-- **Dropping lists no output of which is `y`** keeps the inverse lookup. -/
theorem il_filter_flatMap {ι : Type} (l : List ι) (q : ι → Bool) (f : ι → PermutationEdges S) (y : S)
    (h : ∀ i ∈ l, q i = false → ∀ e ∈ f i, e.2 ≠ y) :
    inverseLookup ((l.filter q).flatMap f) y = inverseLookup (l.flatMap f) y := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih fun i hi ↦ h i (List.mem_cons_of_mem _ hi)
    by_cases hq : q a = true
    · rw [List.filter_cons_of_pos hq, List.flatMap_cons, List.flatMap_cons, il_append, il_append, ih']
    · have hq' : q a = false := by simpa using hq
      rw [List.filter_cons_of_neg hq, List.flatMap_cons, il_append, ih',
        il_none_of (h a List.mem_cons_self hq'), Option.none_or]

end Lookup

theorem mem_allChains (c : Chain S Row Dg L) (row : Fin N → Row) (ys : Ys N L S) (q : S × S) :
    q ∈ allChains c row ys ↔ ∃ i, ∃ k, q = (c.inp (row i) (ys i) k, ys i k) := by
  simp only [allChains, List.mem_flatMap, List.mem_finRange, true_and, Chain.mem_edges]

theorem mem_openChains (c : Chain S Row Dg L) (row : Fin N → Row) (ys : Ys N L S) (R : Finset (Fin N))
    (q : S × S) : q ∈ openChains c row ys R ↔ ∃ i ∈ R, ∃ k, q = (c.inp (row i) (ys i) k, ys i k) := by
  simp only [openChains, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
    Chain.mem_edges]

/-- **The opened chains agree** on masks and answers agreeing on the opened leaves. -/
theorem openChains_congr (c : Chain S Row Dg L) (R : Finset (Fin N)) (row row' : Fin N → Row)
    (ys ys' : Ys N L S) (h : ∀ i ∈ R, row i = row' i ∧ ys i = ys' i) :
    openChains c row ys R = openChains c row' ys' R := by
  refine List.flatMap_congr fun i hi ↦ ?_
  obtain ⟨h1, h2⟩ := h i (by simpa using (List.mem_filter.1 hi).2)
  rw [h1, h2]

/-! ### One step -/

section Step

variable [DecidableEq S] [Fintype S] [SampleableType S]

open Classical in
/-- **The cost of a step** at the mask's rows `row` and the answers `ys`, the leaves `R` opened: at a forward call,
`1` if it reaches an unopened chain's input, plus the chance that the second oracle's fresh answer is an unopened
chain's output; at an inverse call the same with inputs and outputs exchanged; `0` at a coin. -/
def openCost (c : Chain S Row Dg L) (row : Fin N → Row) (ys : Ys N L S) (R : Finset (Fin N))
    (W : PermutationEdges S) : (unifSpec + permutationOracleSpec S).Domain → PermutationEdges S → ℝ≥0∞
  | .inr (.forward x), E =>
      (if hidIn c row ys R x then 1 else 0) +
        Pr{let z ← uniformAvoiding ((E ++ (openChains c row ys R ++ W)).map Prod.snd)}[hidOut ys R z]
  | .inr (.inverse y), E =>
      (if hidOut ys R y then 1 else 0) +
        Pr{let z ← uniformAvoiding ((E ++ (openChains c row ys R ++ W)).map Prod.fst)}[hidIn c row ys R z]
  | .inl _, _ => 0

theorem pw_fwd_some {V E : PermutationEdges S} {x y : S} (h : forwardLookup (E ++ V) x = some y) :
    (permWith V (.forward x)).run E = pure (y, E) := by
  simp only [permWith, StateT.run_mk, h]

theorem pw_fwd_none {V E : PermutationEdges S} {x : S} (h : forwardLookup (E ++ V) x = none) :
    (permWith V (.forward x)).run E = (fun y ↦ (y, (x, y) :: E)) <$> uniformAvoiding ((E ++ V).map Prod.snd) := by
  simp only [permWith, StateT.run_mk, h]

theorem pw_inv_some {V E : PermutationEdges S} {x y : S} (h : inverseLookup (E ++ V) y = some x) :
    (permWith V (.inverse y)).run E = pure (x, E) := by
  simp only [permWith, StateT.run_mk, h]

theorem pw_inv_none {V E : PermutationEdges S} {y : S} (h : inverseLookup (E ++ V) y = none) :
    (permWith V (.inverse y)).run E = (fun x ↦ (x, (x, y) :: E)) <$> uniformAvoiding ((E ++ V).map Prod.fst) := by
  simp only [permWith, StateT.run_mk, h]

omit [Fintype S] [SampleableType S] in
theorem map_sub {A B E W : PermutationEdges S} (f : S × S → S) (h : ∀ q ∈ B, q ∈ A) :
    ∀ z ∈ (E ++ (B ++ W)).map f, z ∈ (E ++ (A ++ W)).map f := by
  intro z hz
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hz
  refine List.mem_map_of_mem ?_
  rcases List.mem_append.1 hq with h1 | h1
  · exact List.mem_append_left _ h1
  · rcases List.mem_append.1 h1 with h2 | h2
    · exact List.mem_append_right _ (List.mem_append_left _ (h q h2))
    · exact List.mem_append_right _ (List.mem_append_right _ h2)

omit [Fintype S] [SampleableType S] in
theorem map_diff {A B E W : PermutationEdges S} (f : S × S → S) (P : S → Prop)
    (h : ∀ q ∈ A, q ∉ B → P (f q)) :
    ∀ z ∈ (E ++ (A ++ W)).map f, z ∉ (E ++ (B ++ W)).map f → P z := by
  intro z hz hz'
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hz
  rcases List.mem_append.1 hq with h1 | h1
  · exact absurd (List.mem_map_of_mem (List.mem_append_left _ h1)) hz'
  · rcases List.mem_append.1 h1 with h2 | h2
    · by_cases h3 : q ∈ B
      · exact absurd (List.mem_map_of_mem (List.mem_append_right _ (List.mem_append_left _ h3))) hz'
      · exact h q h2 h3
    · exact absurd (List.mem_map_of_mem (List.mem_append_right _ (List.mem_append_right _ h2))) hz'

/-- **One step with every chain programmed is within `openCost` of the step with the opened ones only.** -/
theorem step_close_open (c : Chain S Row Dg L) (row : Fin N → Row) (ys : Ys N L S) (R : Finset (Fin N))
    (W : PermutationEdges S) (t : (unifSpec + permutationOracleSpec S).Domain) (E : PermutationEdges S) :
    CloseF ((pImpl (allChains c row ys ++ W) t).run E) ((pImpl (openChains c row ys R ++ W) t).run E)
      (openCost c row ys R W t E) := by
  classical
  -- the open chains are among all; an edge of all that is not an open one is an unopened chain's
  have hsub : ∀ q ∈ openChains c row ys R, q ∈ allChains c row ys := fun q hq ↦ by
    obtain ⟨i, -, k, rfl⟩ := (mem_openChains c row ys R q).1 hq
    exact (mem_allChains c row ys _).2 ⟨i, k, rfl⟩
  have hdiff : ∀ q ∈ allChains c row ys, q ∉ openChains c row ys R →
      ∃ i ∉ R, ∃ k, q = (c.inp (row i) (ys i) k, ys i k) := fun q hq hq' ↦ by
    obtain ⟨i, k, rfl⟩ := (mem_allChains c row ys q).1 hq
    exact ⟨i, fun hi ↦ hq' ((mem_openChains c row ys R _).2 ⟨i, hi, k, rfl⟩), k, rfl⟩
  rcases t with n | (x | y)
  · exact (CloseF.refl _).mono zero_le
  · by_cases hx : hidIn c row ys R x
    · refine CloseF.of_one_le ?_
      simp only [openCost, hx, ite_true]
      exact le_self_add
    · have hl : forwardLookup (E ++ (allChains c row ys ++ W)) x =
          forwardLookup (E ++ (openChains c row ys R ++ W)) x := by
        rw [fl_append, fl_append, fl_append, fl_append]
        unfold allChains openChains
        rw [fl_filter_flatMap]
        intro i _ hi e he hex
        obtain ⟨k, rfl⟩ := (c.mem_edges _ _ e).1 he
        exact hx ⟨i, by simpa using hi, k, hex⟩
      cases h2 : forwardLookup (E ++ (openChains c row ys R ++ W)) x with
      | some y =>
        show CloseF ((permWith _ (.forward x)).run E) ((permWith _ (.forward x)).run E) _
        rw [pw_fwd_some (hl.trans h2), pw_fwd_some h2]
        exact (CloseF.refl _).mono zero_le
      | none =>
        show CloseF ((permWith _ (.forward x)).run E) ((permWith _ (.forward x)).run E) _
        rw [pw_fwd_none (hl.trans h2), pw_fwd_none h2]
        refine (CloseF.map (close_uniformAvoiding _ _ (hidOut ys R) (map_sub Prod.snd hsub)
          (map_diff Prod.snd (hidOut ys R) fun q hq hq' ↦ ?_)) _).mono ?_
        · obtain ⟨i, hi, k, rfl⟩ := hdiff q hq hq'
          exact ⟨i, hi, k, rfl⟩
        · simp only [openCost, hx, ite_false, zero_add, le_refl]
  · by_cases hy : hidOut ys R y
    · refine CloseF.of_one_le ?_
      simp only [openCost, hy, ite_true]
      exact le_self_add
    · have hl : inverseLookup (E ++ (allChains c row ys ++ W)) y =
          inverseLookup (E ++ (openChains c row ys R ++ W)) y := by
        rw [il_append, il_append, il_append, il_append]
        unfold allChains openChains
        rw [il_filter_flatMap]
        intro i _ hi e he hey
        obtain ⟨k, rfl⟩ := (c.mem_edges _ _ e).1 he
        exact hy ⟨i, by simpa using hi, k, hey⟩
      cases h2 : inverseLookup (E ++ (openChains c row ys R ++ W)) y with
      | some x =>
        show CloseF ((permWith _ (.inverse y)).run E) ((permWith _ (.inverse y)).run E) _
        rw [pw_inv_some (hl.trans h2), pw_inv_some h2]
        exact (CloseF.refl _).mono zero_le
      | none =>
        show CloseF ((permWith _ (.inverse y)).run E) ((permWith _ (.inverse y)).run E) _
        rw [pw_inv_none (hl.trans h2), pw_inv_none h2]
        refine (CloseF.map (close_uniformAvoiding _ _ (hidIn c row ys R) (map_sub Prod.fst hsub)
          (map_diff Prod.fst (hidIn c row ys R) fun q hq hq' ↦ ?_)) _).mono ?_
        · obtain ⟨i, hi, k, rfl⟩ := hdiff q hq hq'
          exact ⟨i, hi, k, rfl⟩
        · simp only [openCost, hy, ite_false, zero_add, le_refl]

/-- **The two runs are within the expected cost** along the second (MerkleHide's `close_simulateQ`). -/
theorem close_run_open (c : Chain S Row Dg L) (row : Fin N → Row) (ys : Ys N L S) (R : Finset (Fin N))
    (W : PermutationEdges S) {α : Type} (oa : OracleComp (unifSpec + permutationOracleSpec S) α)
    (E : PermutationEdges S) :
    CloseF ((simulateQ (pImpl (allChains c row ys ++ W)) oa).run E)
      ((simulateQ (pImpl (openChains c row ys R ++ W)) oa).run E)
      (expCost (pImpl (openChains c row ys R ++ W)) (openCost c row ys R W) oa E) :=
  close_simulateQ _ _ _ (step_close_open c row ys R W) oa E

end Step

/-! ### The costs averaged over the mask and the answers -/

section Avg

variable [DecidableEq S] [Fintype S] [SampleableType S] [DecidableEq Dg]

/-- **The setup with nothing more to reveal**: the leaves `R` revealed, a data oracle with no answer. -/
def trivSetup (c : Chain S Row Dg L) (row : Ω → Fin N → Row) (R : Finset (Fin N)) :
    Setup S Ω Unit Unit Unit Row Dg N L :=
  ⟨c, row, ⟨fun _ _ _ ↦ ((), ()), fun _ ↦ R⟩⟩

/-- **Its history sets**: the masks agree on the opened rows, and each unopened leaf's first input takes any value
on at most a `p` share of the weight. -/
def trivHist (c : Chain S Row Dg L) (row : Ω → Fin N → Row) (R : Finset (Fin N)) (μ : Ω → ℝ≥0∞) (p : ℝ≥0∞) :
    HistFamily (trivSetup c row R) μ p where
  Hist H _ := (∀ i ∈ R, ∀ ω ∈ H, ∀ ω' ∈ H, row ω i = row ω' i) ∧
    ∀ i ∉ R, ∀ x : S, ∑ ω ∈ H with c.start (row ω i) = x, μ ω ≤ p * ∑ ω ∈ H, μ ω
  step H ds hH d ω _ := by
    have e : (H.filter fun ω' ↦ (trivSetup c row R).data.step ω' ds d = (trivSetup c row R).data.step ω ds d) =
        H := Finset.filter_true_of_mem fun _ _ ↦ rfl
    rw [e]
    exact hH
  rows H _ hH i hi ω hω ω' hω' := hH.1 i hi ω hω ω' hω'
  mono _ _ _ := subset_rfl
  unpred H _ hH i hi x := hH.2 i hi x

open Classical in
/-- **A step costs on average at most `β`** a call of `π`, `π⁻¹`, over a set of masks agreeing on the opened rows
(each unopened leaf's first input unpredictable to `p`) times the answers with the given digests and opened
answers. -/
theorem sum_openCost_le (c : Chain S Row Dg L) (hnext : ∀ k r, Function.Injective fun y ↦ c.next k y r)
    (F : ℕ) (hF : 0 < F) (hfib : ∀ d, (Finset.univ.filter fun y ↦ c.out y = d).card = F)
    (row : Ω → Fin N → Row) (R : Finset (Fin N)) (μ : Ω → ℝ≥0∞) (p w : ℝ≥0∞) (HΩ : Finset Ω)
    (hrows : ∀ i ∈ R, ∀ ω ∈ HΩ, ∀ ω' ∈ HΩ, row ω i = row ω' i)
    (hunpred : ∀ i ∉ R, ∀ x : S, ∑ ω ∈ HΩ with c.start (row ω i) = x, μ ω ≤ p * ∑ ω ∈ HΩ, μ ω)
    (dg : Fin N → Dg) (yr : Ys N L S) (W : PermutationEdges S)
    (t : (unifSpec + permutationOracleSpec S).Domain) (E : PermutationEdges S) :
    ∑ θ ∈ HΩ ×ˢ ysSet c dg R yr, μ θ.1 * w * openCost c (row θ.1) θ.2 R W t E ≤
      pCost t * hybBeta S N L p F * ∑ θ ∈ HΩ ×ˢ ysSet c dg R yr, μ θ.1 * w := by
  have : Nonempty S := SampleableType.nonempty S
  set H := HΩ ×ˢ ysSet c dg R yr with hHdef
  let HF := trivHist c row R μ p
  have hH : HF.Hist HΩ () := ⟨hrows, hunpred⟩
  have hchains : ∀ θ ∈ H, ∀ ω₀ ∈ HΩ, openChains c (row θ.1) θ.2 R = openChains c (row ω₀) yr R := by
    intro θ hθ ω₀ hω₀
    rw [hHdef, Finset.mem_product] at hθ
    have hθ2 := hθ.2
    simp only [ysSet, Finset.mem_filter, Finset.mem_univ, true_and] at hθ2
    exact openChains_congr _ _ _ _ _ _ fun i hi ↦ ⟨hrows i hi θ.1 hθ.1 ω₀ hω₀, hθ2.2 i hi⟩
  rcases HΩ.eq_empty_or_nonempty with hE | ⟨ω₀, hω₀⟩
  · rw [hHdef, hE]
    simp only [Finset.empty_product, Finset.sum_empty, mul_zero, le_refl]
  have hb : ∀ (A B : (Ω × Ys N L S) → ℝ≥0∞) (bA bB : ℝ≥0∞),
      ∑ θ ∈ H, μ θ.1 * w * A θ ≤ bA * ∑ θ ∈ H, μ θ.1 * w →
      ∑ θ ∈ H, μ θ.1 * w * B θ ≤ bB * ∑ θ ∈ H, μ θ.1 * w →
      ∑ θ ∈ H, μ θ.1 * w * (A θ + B θ) ≤ (bA + bB) * ∑ θ ∈ H, μ θ.1 * w := by
    intro A B bA bB hA hB
    simp_rw [mul_add, Finset.sum_add_distrib, add_mul]
    exact add_le_add hA hB
  rcases t with n | (x | y)
  · simp only [openCost, mul_zero, Finset.sum_const_zero, zero_le]
  · have hβ : (pCost (S := S) (.inr (.forward x)) : ℝ≥0∞) * hybBeta S N L p F =
        N * (p + L * (Fintype.card S : ℝ≥0∞)⁻¹) + N * (L * (Fintype.card S : ℝ≥0∞)⁻¹ + (F : ℝ≥0∞)⁻¹) := by
      simp only [pCost, Nat.cast_one, one_mul, hybBeta]
    rw [hβ]
    refine hb (fun θ ↦ if hidIn c (row θ.1) θ.2 R x then 1 else 0)
      (fun θ ↦ Pr{let z ← uniformAvoiding ((E ++ (openChains c (row θ.1) θ.2 R ++ W)).map Prod.snd)}[
        hidOut θ.2 R z]) _ _ ?_ ?_
    · simp only [mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      exact sum_hidIn_le (trivSetup c row R) HF hnext F hF hfib w HΩ () hH dg yr x
    · rw [Finset.sum_congr rfl fun θ hθ ↦ by rw [hchains θ hθ ω₀ hω₀]]
      exact sum_mul_prEvent_le H (fun θ ↦ μ θ.1 * w)
        (uniformAvoiding ((E ++ (openChains c (row ω₀) yr R ++ W)).map Prod.snd))
        (fun θ z ↦ hidOut θ.2 R z) _ fun z ↦ sum_hidOut_le c F hF hfib μ w HΩ dg R yr z
  · have hβ : (pCost (S := S) (.inr (.inverse y)) : ℝ≥0∞) * hybBeta S N L p F =
        N * (L * (Fintype.card S : ℝ≥0∞)⁻¹ + (F : ℝ≥0∞)⁻¹) + N * (p + L * (Fintype.card S : ℝ≥0∞)⁻¹) := by
      simp only [pCost, Nat.cast_one, one_mul, hybBeta]
      exact add_comm _ _
    rw [hβ]
    refine hb (fun θ ↦ if hidOut θ.2 R y then 1 else 0)
      (fun θ ↦ Pr{let z ← uniformAvoiding ((E ++ (openChains c (row θ.1) θ.2 R ++ W)).map Prod.fst)}[
        hidIn c (row θ.1) θ.2 R z]) _ _ ?_ ?_
    · simp only [mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      exact sum_hidOut_le c F hF hfib μ w HΩ dg R yr y
    · rw [Finset.sum_congr rfl fun θ hθ ↦ by rw [hchains θ hθ ω₀ hω₀]]
      exact sum_mul_prEvent_le H (fun θ ↦ μ θ.1 * w)
        (uniformAvoiding ((E ++ (openChains c (row ω₀) yr R ++ W)).map Prod.fst))
        (fun θ z ↦ hidIn c (row θ.1) θ.2 R z) _ fun z ↦
          sum_hidIn_le (trivSetup c row R) HF hnext F hF hfib w HΩ () hH dg yr z

/-- **A computation of `Q` calls costs on average at most `Q · β`** over such a set (`avg_expCost`, the leak
trivial: the opened chains, hence the second oracle, are the same on the set). -/
theorem avg_open (c : Chain S Row Dg L) (hnext : ∀ k r, Function.Injective fun y ↦ c.next k y r)
    (F : ℕ) (hF : 0 < F) (hfib : ∀ d, (Finset.univ.filter fun y ↦ c.out y = d).card = F)
    (row : Ω → Fin N → Row) (R : Finset (Fin N)) (μ : Ω → ℝ≥0∞) (p w : ℝ≥0∞) (HΩ : Finset Ω)
    (hrows : ∀ i ∈ R, ∀ ω ∈ HΩ, ∀ ω' ∈ HΩ, row ω i = row ω' i)
    (hunpred : ∀ i ∉ R, ∀ x : S, ∑ ω ∈ HΩ with c.start (row ω i) = x, μ ω ≤ p * ∑ ω ∈ HΩ, μ ω)
    (dg : Fin N → Dg) (yr : Ys N L S) (W : PermutationEdges S) {α : Type}
    (oa : OracleComp (unifSpec + permutationOracleSpec S) α) (Q : ℕ) (hQ : QueryCostAtMost oa pCost Q)
    (E : PermutationEdges S) :
    ∑ θ ∈ HΩ ×ˢ ysSet c dg R yr, μ θ.1 * w *
        expCost (pImpl (openChains c (row θ.1) θ.2 R ++ W)) (openCost c (row θ.1) θ.2 R W) oa E ≤
      Q * hybBeta S N L p F * ∑ θ ∈ HΩ ×ˢ ysSet c dg R yr, μ θ.1 * w := by
  classical
  set H := HΩ ×ˢ ysSet c dg R yr with hHdef
  have hchains : ∀ θ ∈ H, ∀ θ' ∈ H, openChains c (row θ.1) θ.2 R = openChains c (row θ'.1) θ'.2 R := by
    intro θ hθ θ' hθ'
    rw [hHdef, Finset.mem_product] at hθ hθ'
    have h2 := hθ.2
    have h2' := hθ'.2
    simp only [ysSet, Finset.mem_filter, Finset.mem_univ, true_and] at h2 h2'
    exact openChains_congr _ _ _ _ _ _ fun i hi ↦
      ⟨hrows i hi θ.1 hθ.1 θ'.1 hθ'.1, by rw [h2.2 i hi, h2'.2 i hi]⟩
  refine avg_expCost (Λ := Unit) (fun θ : Ω × Ys N L S ↦ pImpl (openChains c (row θ.1) θ.2 R ++ W))
    (fun θ ↦ openCost c (row θ.1) θ.2 R W) (fun θ ↦ μ θ.1 * w) (fun _ _ _ ↦ ())
    (fun H' _ ↦ H' = H) pCost (hybBeta S N L p F) ?_ ?_ ?_ oa Q hQ H E rfl
  · rintro H' s rfl t θ hθ θ' hθ' -
    rw [hchains θ hθ θ' hθ']
  · rintro H' s rfl t θ - q -
    exact Finset.filter_true_of_mem fun _ _ ↦ rfl
  · rintro H' s rfl t
    exact sum_openCost_le c hnext F hF hfib row R μ p w HΩ hrows hunpred dg yr W t s

open Classical in
/-- **Mixed over the mask and the answers, every leaf programmed is within `Q · β` of the opened ones only**: for
any distribution `M` of the mask and the answers carried by `HΩ ×ˢ ysSet c dg R yr` with weights `μ ω · w`. -/
theorem close_all_open (c : Chain S Row Dg L) (hnext : ∀ k r, Function.Injective fun y ↦ c.next k y r)
    (F : ℕ) (hF : 0 < F) (hfib : ∀ d, (Finset.univ.filter fun y ↦ c.out y = d).card = F)
    (row : Ω → Fin N → Row) (R : Finset (Fin N)) (μ : Ω → ℝ≥0∞) (p w : ℝ≥0∞) (HΩ : Finset Ω)
    (hrows : ∀ i ∈ R, ∀ ω ∈ HΩ, ∀ ω' ∈ HΩ, row ω i = row ω' i)
    (hunpred : ∀ i ∉ R, ∀ x : S, ∑ ω ∈ HΩ with c.start (row ω i) = x, μ ω ≤ p * ∑ ω ∈ HΩ, μ ω)
    (dg : Fin N → Dg) (yr : Ys N L S) (M : ProbComp (Ω × Ys N L S))
    (hM : ∀ θ, Pr{let a ← M}[a = θ] = if θ ∈ HΩ ×ˢ ysSet c dg R yr then μ θ.1 * w else 0)
    (W : PermutationEdges S) {α : Type} (oa : OracleComp (unifSpec + permutationOracleSpec S) α) (Q : ℕ)
    (hQ : QueryCostAtMost oa pCost Q) (E : PermutationEdges S) :
    CloseF (M >>= fun θ ↦ (simulateQ (pImpl (allChains c (row θ.1) θ.2 ++ W)) oa).run E)
      (M >>= fun θ ↦ (simulateQ (pImpl (openChains c (row θ.1) θ.2 R ++ W)) oa).run E)
      (Q * hybBeta S N L p F) := by
  classical
  set H := HΩ ×ˢ ysSet c dg R yr with hHdef
  refine (CloseF.bind_left M _ fun θ ↦ close_run_open c (row θ.1) θ.2 R W oa E).mono ?_
  have hsum : ∑ θ ∈ H, μ θ.1 * w ≤ 1 := by
    calc ∑ θ ∈ H, μ θ.1 * w = ∑ θ ∈ H, Pr{let a ← M}[a = θ] :=
          Finset.sum_congr rfl fun θ hθ ↦ by rw [hM θ, if_pos hθ]
      _ ≤ ∑' θ, Pr{let a ← M}[a = θ] := ENNReal.sum_le_tsum H
      _ = 1 := tsum_prEvent_eq_one M
  calc ∑' θ, Pr{let a ← M}[a = θ] *
        expCost (pImpl (openChains c (row θ.1) θ.2 R ++ W)) (openCost c (row θ.1) θ.2 R W) oa E
      = ∑ θ ∈ H, μ θ.1 * w *
        expCost (pImpl (openChains c (row θ.1) θ.2 R ++ W)) (openCost c (row θ.1) θ.2 R W) oa E := by
        rw [tsum_eq_sum (s := H) fun θ hθ ↦ by rw [hM θ, if_neg hθ, zero_mul]]
        exact Finset.sum_congr rfl fun θ hθ ↦ by rw [hM θ, if_pos hθ]
    _ ≤ Q * hybBeta S N L p F * ∑ θ ∈ H, μ θ.1 * w :=
        avg_open c hnext F hF hfib row R μ p w HΩ hrows hunpred dg yr W oa Q hQ E
    _ ≤ Q * hybBeta S N L p F * 1 := by gcongr
    _ = Q * hybBeta S N L p F := mul_one _

open Classical in
/-- **`close_all_open` the other way.** -/
theorem close_open_all (c : Chain S Row Dg L) (hnext : ∀ k r, Function.Injective fun y ↦ c.next k y r)
    (F : ℕ) (hF : 0 < F) (hfib : ∀ d, (Finset.univ.filter fun y ↦ c.out y = d).card = F)
    (row : Ω → Fin N → Row) (R : Finset (Fin N)) (μ : Ω → ℝ≥0∞) (p w : ℝ≥0∞) (HΩ : Finset Ω)
    (hrows : ∀ i ∈ R, ∀ ω ∈ HΩ, ∀ ω' ∈ HΩ, row ω i = row ω' i)
    (hunpred : ∀ i ∉ R, ∀ x : S, ∑ ω ∈ HΩ with c.start (row ω i) = x, μ ω ≤ p * ∑ ω ∈ HΩ, μ ω)
    (dg : Fin N → Dg) (yr : Ys N L S) (M : ProbComp (Ω × Ys N L S))
    (hM : ∀ θ, Pr{let a ← M}[a = θ] = if θ ∈ HΩ ×ˢ ysSet c dg R yr then μ θ.1 * w else 0)
    (W : PermutationEdges S) {α : Type} (oa : OracleComp (unifSpec + permutationOracleSpec S) α) (Q : ℕ)
    (hQ : QueryCostAtMost oa pCost Q) (E : PermutationEdges S) :
    CloseF (M >>= fun θ ↦ (simulateQ (pImpl (openChains c (row θ.1) θ.2 R ++ W)) oa).run E)
      (M >>= fun θ ↦ (simulateQ (pImpl (allChains c (row θ.1) θ.2 ++ W)) oa).run E)
      (Q * hybBeta S N L p F) :=
  CloseF.symm (close_all_open c hnext F hF hfib row R μ p w HΩ hrows hunpred dg yr M hM W oa Q hQ E)

end Avg

end

end V5z.LeafProg

/-- info: 'V5z.LeafProg.close_all_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.LeafProg.close_all_open

/-- info: 'V5z.LeafProg.close_open_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.LeafProg.close_open_all
