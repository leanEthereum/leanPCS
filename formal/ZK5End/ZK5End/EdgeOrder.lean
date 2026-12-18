-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s hybrid C0 ≈ C1): the order of the edges behind the lazily sampled permutation.
-- WP-H's hybrid (`formal/MerkleHide`: `hybImpl`, `permWith`) and the simulator's (`ZK5End.Defs`: `progOracle`) look
-- the same edges up in different orders. The lazily sampled permutation is leanerVM's (`mumbai`, 6175f1a0, MIT OR
-- Apache-2.0: `Statement/RandomPermutation.lean`).
import ZK5End.MerkleTagged
import ZK5End.LeafProgOpen

/-!
# The edge-order coupling

WP-H's hybrid oracle `hybImpl` looks a call up in the permutation's own edges, then the **revealed leaves' chains**
(`chains`, the last leaf first), then the edges `E₀` it started from: `new ++ chains(revealed) ++ E₀`. The simulator
(`progOracle`, run from `(E₀, [])`, `programOpened` adding the opened leaves' chains, the first leaf first) looks
it up in `new ++ E₀ ++ openChains(revealed)`. The two orders agree when the chains are **clean** against `E₀`
(`Clean`): no chain edge shares an input or an output with another edge of the chains or of `E₀`, unless it is that
edge.

* **`uniformAvoiding_congr`**: a fresh draw depends on the avoided list only through its members, so the order of
  the lists never matters for fresh answers.
* **`permWith_swap`**: on `Compat V E₀` (no edge of `V` shares an input or an output with an edge of `E₀` but
  itself), `permWith (V ++ E₀)` from `E` is `permWith V` from `E ++ E₀`, the state mapped by `· ++ E₀`.
  **`permWith_congr`**: on `Functional V`, `permWith V = permWith V'` for any `V'` of the same members.
* **`run_worldImpl_swap`**, **`run_worldImpl_congr`**: the same for any computation run against WP-H's world.
* **`hyb_run_open`**: at clean chains (`Clean (chains univ) E₀`, a function of `(ω, ys, E₀)`), the hybrid's run
  from `([], d₀)` is the run against **`openImpl`** (the revealed leaves' `openChains` behind the own edges) from
  `(E₀, d₀)`, the state mapped by `· ++ E₀` (`hyb_run'_open`: the outputs equal).
* **`prEvent_not_clean`**: over uniform chain answers, the chains are not clean with probability at most WP-H's
  `leafErr c row E₀` (first inputs in `E₀` or of two leaves equal, counted; `2 M (|E₀| + M) / |S|` for the rest,
  `M = N (L + 1)`: a later input or an output is a fresh uniform state, `next` injective).
* **`hyb_close_openW`**, **`open_close_hybW`**, **`hyb_close_openWS`**, **`open_close_hybWS`**: the experiments
  (`MerkleTagged.hybExpW`, `hybExpWS` against `openExpW`, `openExpWS`) within `E_ω[leafErr c (row ω) E₀]`, both
  ways (the same error term as `MerkleTagged.real_close_hybW`).
-/

open OracleComp OracleSpec Common
open scoped ENNReal

set_option autoImplicit false

namespace V5z.EdgeOrder

open MerkleHide
open PcsQuotient.EndToEnd (CloseF)

noncomputable section

variable {S : Type}

/-! ### Compatible edge lists -/

/-- **`V` is compatible with `E₀`**: an edge of `V` shares an input or an output with an edge of `E₀` only if it is
that edge. -/
def Compat (V E₀ : PermutationEdges S) : Prop :=
  ∀ e ∈ V, ∀ e' ∈ E₀, (e.1 = e'.1 ∨ e.2 = e'.2) → e = e'

/-- **`V` is functional**: compatible with itself (a partial permutation, repeated edges allowed). -/
def Functional (V : PermutationEdges S) : Prop := Compat V V

/-- **`V` is clean against `E₀`**: compatible with itself and with `E₀`. -/
def Clean (V E₀ : PermutationEdges S) : Prop := Compat V (V ++ E₀)

theorem Clean.compat {V E₀ : PermutationEdges S} (h : Clean V E₀) : Compat V E₀ :=
  fun e he e' he' ↦ h e he e' (List.mem_append_right _ he')

theorem Clean.functional {V E₀ : PermutationEdges S} (h : Clean V E₀) : Functional V :=
  fun e he e' he' ↦ h e he e' (List.mem_append_left _ he')

theorem Compat.mono {V V' E₀ : PermutationEdges S} (h : Compat V E₀) (hV : ∀ e ∈ V', e ∈ V) : Compat V' E₀ :=
  fun e he e' he' ↦ h e (hV e he) e' he'

theorem Functional.mono {V V' : PermutationEdges S} (h : Functional V) (hV : ∀ e ∈ V', e ∈ V) : Functional V' :=
  fun e he e' he' ↦ h e (hV e he) e' (hV e' he')

/-! ### Lookups -/

section Lookup

variable [DecidableEq S]

theorem mem_of_fl_some {l : PermutationEdges S} {x y : S} (h : forwardLookup l x = some y) : (x, y) ∈ l := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    obtain ⟨a, b⟩ := a
    simp only [forwardLookup] at h
    split_ifs at h with hax
    · obtain rfl := Option.some.inj h
      subst hax
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem mem_of_il_some {l : PermutationEdges S} {x y : S} (h : inverseLookup l y = some x) : (x, y) ∈ l := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    obtain ⟨a, b⟩ := a
    simp only [inverseLookup] at h
    split_ifs at h with hby
    · obtain rfl := Option.some.inj h
      subst hby
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem fl_some_of_mem {l : PermutationEdges S} {x y : S} (h : (x, y) ∈ l) : ∃ y', forwardLookup l x = some y' := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    obtain ⟨a, b⟩ := a
    simp only [forwardLookup]
    split_ifs with hax
    · exact ⟨b, rfl⟩
    · rcases List.mem_cons.1 h with h | h
      · exact absurd (congrArg Prod.fst h).symm hax
      · exact ih h

theorem il_some_of_mem {l : PermutationEdges S} {x y : S} (h : (x, y) ∈ l) : ∃ x', inverseLookup l y = some x' := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    obtain ⟨a, b⟩ := a
    simp only [inverseLookup]
    split_ifs with hby
    · exact ⟨a, rfl⟩
    · rcases List.mem_cons.1 h with h | h
      · exact absurd (congrArg Prod.snd h).symm hby
      · exact ih h

/-- Compatible lists' forward lookups commute. -/
theorem fl_or_comm {V E₀ : PermutationEdges S} (h : Compat V E₀) (x : S) :
    (forwardLookup V x).or (forwardLookup E₀ x) = (forwardLookup E₀ x).or (forwardLookup V x) := by
  cases h1 : forwardLookup V x with
  | none => cases forwardLookup E₀ x <;> rfl
  | some y =>
    cases h2 : forwardLookup E₀ x with
    | none => rfl
    | some y' =>
      have := h _ (mem_of_fl_some h1) _ (mem_of_fl_some h2) (Or.inl rfl)
      simp only [Prod.mk.injEq, true_and] at this
      subst this
      rfl

/-- Compatible lists' inverse lookups commute. -/
theorem il_or_comm {V E₀ : PermutationEdges S} (h : Compat V E₀) (y : S) :
    (inverseLookup V y).or (inverseLookup E₀ y) = (inverseLookup E₀ y).or (inverseLookup V y) := by
  cases h1 : inverseLookup V y with
  | none => cases inverseLookup E₀ y <;> rfl
  | some x =>
    cases h2 : inverseLookup E₀ y with
    | none => rfl
    | some x' =>
      have := h _ (mem_of_il_some h1) _ (mem_of_il_some h2) (Or.inr rfl)
      simp only [Prod.mk.injEq, and_true] at this
      subst this
      rfl

/-- A functional list's forward lookup depends only on its members. -/
theorem fl_eq_of_functional {V V' : PermutationEdges S} (hV : Functional V) (hmem : ∀ e, e ∈ V ↔ e ∈ V')
    (x : S) : forwardLookup V x = forwardLookup V' x := by
  cases h1 : forwardLookup V x with
  | none =>
    cases h2 : forwardLookup V' x with
    | none => rfl
    | some y' =>
      obtain ⟨y, hy⟩ := fl_some_of_mem ((hmem _).2 (mem_of_fl_some h2))
      rw [h1] at hy
      cases hy
  | some y =>
    obtain ⟨y', hy'⟩ := fl_some_of_mem ((hmem _).1 (mem_of_fl_some h1))
    rw [hy']
    have := hV _ (mem_of_fl_some h1) _ ((hmem _).2 (mem_of_fl_some hy')) (Or.inl rfl)
    simp only [Prod.mk.injEq, true_and] at this
    rw [this]

/-- A functional list's inverse lookup depends only on its members. -/
theorem il_eq_of_functional {V V' : PermutationEdges S} (hV : Functional V) (hmem : ∀ e, e ∈ V ↔ e ∈ V')
    (y : S) : inverseLookup V y = inverseLookup V' y := by
  cases h1 : inverseLookup V y with
  | none =>
    cases h2 : inverseLookup V' y with
    | none => rfl
    | some x' =>
      obtain ⟨x, hx⟩ := il_some_of_mem ((hmem _).2 (mem_of_il_some h2))
      rw [h1] at hx
      cases hx
  | some x =>
    obtain ⟨x', hx'⟩ := il_some_of_mem ((hmem _).1 (mem_of_il_some h1))
    rw [hx']
    have := hV _ (mem_of_il_some h1) _ ((hmem _).2 (mem_of_il_some hx')) (Or.inr rfl)
    simp only [Prod.mk.injEq, and_true] at this
    rw [this]

end Lookup

/-! ### Fresh draws: the avoided list's order -/

section Fresh

variable [Fintype S] [SampleableType S]

/-- `uniformAvoiding` on a predicate. -/
def uniformOff (p : S → Prop) [DecidablePred p] : ProbComp S :=
  if h : ∃ y, p y then
    letI : Nonempty {y // p y} := ⟨⟨h.choose, h.choose_spec⟩⟩
    letI : SampleableType {y // p y} := SampleableType.subtype S p
    Subtype.val <$> ($ᵗ {y // p y})
  else $ᵗ S

theorem uniformOff_congr {p q : S → Prop} [DecidablePred p] [DecidablePred q] (h : p = q) :
    uniformOff p = uniformOff q := by
  subst h
  congr

/-- **A fresh draw depends on the avoided list only through its members.** -/
theorem uniformAvoiding_congr [DecidableEq S] {l l' : List S} (h : ∀ y, y ∈ l ↔ y ∈ l') :
    uniformAvoiding l = uniformAvoiding l' := by
  have e1 : uniformAvoiding l = uniformOff (· ∉ l) := rfl
  have e2 : uniformAvoiding l' = uniformOff (· ∉ l') := rfl
  rw [e1, e2]
  exact uniformOff_congr (funext fun y ↦ by simp only [h y])

end Fresh

/-! ### One call -/

section Perm

variable [DecidableEq S] [Fintype S] [SampleableType S]

/-- **The edges `E₀` moved from behind `V` into the state**: on compatible lists, `permWith (V ++ E₀)` from `E` is
`permWith V` from `E ++ E₀`, the state mapped by `· ++ E₀`. -/
theorem permWith_swap {V E₀ : PermutationEdges S} (h : Compat V E₀) (q : PermutationQuery S)
    (E : PermutationEdges S) :
    (fun p ↦ (p.1, p.2 ++ E₀)) <$> (permWith (V ++ E₀) q).run E = (permWith V q).run (E ++ E₀) := by
  have hf : ∀ x, forwardLookup (E ++ (V ++ E₀)) x = forwardLookup (E ++ E₀ ++ V) x := fun x ↦ by
    rw [List.append_assoc]
    simp only [forwardLookup_append]
    rw [fl_or_comm h]
  have hi : ∀ y, inverseLookup (E ++ (V ++ E₀)) y = inverseLookup (E ++ E₀ ++ V) y := fun y ↦ by
    rw [List.append_assoc]
    simp only [inverseLookup_append]
    rw [il_or_comm h]
  have hs : uniformAvoiding ((E ++ (V ++ E₀)).map Prod.snd) = uniformAvoiding ((E ++ E₀ ++ V).map Prod.snd) :=
    uniformAvoiding_congr fun y ↦ by simp only [List.map_append, List.mem_append]; tauto
  have hs' : uniformAvoiding ((E ++ (V ++ E₀)).map Prod.fst) = uniformAvoiding ((E ++ E₀ ++ V).map Prod.fst) :=
    uniformAvoiding_congr fun y ↦ by simp only [List.map_append, List.mem_append]; tauto
  rcases q with x | y
  · simp only [permWith, StateT.run_mk]
    rw [hf x, hs]
    cases forwardLookup (E ++ E₀ ++ V) x <;> simp [Functor.map_map]
  · simp only [permWith, StateT.run_mk]
    rw [hi y, hs']
    cases inverseLookup (E ++ E₀ ++ V) y <;> simp [Functor.map_map]

/-- **A functional list's order does not matter**: `permWith V = permWith V'` for `V'` of the same members. -/
theorem permWith_congr {V V' : PermutationEdges S} (hV : Functional V) (hmem : ∀ e, e ∈ V ↔ e ∈ V') :
    permWith V = permWith V' := by
  funext q
  have hf : ∀ E x, forwardLookup (E ++ V) x = forwardLookup (E ++ V') x := fun E x ↦ by
    simp only [forwardLookup_append]
    rw [fl_eq_of_functional hV hmem]
  have hi : ∀ E y, inverseLookup (E ++ V) y = inverseLookup (E ++ V') y := fun E y ↦ by
    simp only [inverseLookup_append]
    rw [il_eq_of_functional hV hmem]
  have hs : ∀ E : PermutationEdges S,
      uniformAvoiding ((E ++ V).map Prod.snd) = uniformAvoiding ((E ++ V').map Prod.snd) := fun E ↦
    uniformAvoiding_congr fun y ↦ by
      simp only [List.map_append, List.mem_append, List.mem_map]
      constructor
      · rintro (h | ⟨e, he, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨e, (hmem e).1 he, rfl⟩
      · rintro (h | ⟨e, he, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨e, (hmem e).2 he, rfl⟩
  have hs' : ∀ E : PermutationEdges S,
      uniformAvoiding ((E ++ V).map Prod.fst) = uniformAvoiding ((E ++ V').map Prod.fst) := fun E ↦
    uniformAvoiding_congr fun y ↦ by
      simp only [List.map_append, List.mem_append, List.mem_map]
      constructor
      · rintro (h | ⟨e, he, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨e, (hmem e).1 he, rfl⟩
      · rintro (h | ⟨e, he, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨e, (hmem e).2 he, rfl⟩
  rcases q with x | y
  · simp only [permWith, hf, hs]
  · simp only [permWith, hi, hs']

end Perm

/-! ### WP-H's world -/

section World

variable {Ω DS DQ DA Row Dg : Type} {N L : ℕ}
variable [DecidableEq S] [Fintype S] [SampleableType S]

/-- **One step of WP-H's world, `E₀` moved into the state.** -/
theorem worldImpl_swap (D : DataOracle Ω DS DQ DA N) (ω : Ω) (V : DS → PermutationEdges S)
    (E₀ : PermutationEdges S) (hV : ∀ ds, Compat (V ds) E₀) (t : (ℕ ⊕ PermutationQuery S) ⊕ DQ)
    (s : PermutationEdges S × DS) :
    (fun p ↦ (p.1, (p.2.1 ++ E₀, p.2.2))) <$> (worldImpl D ω (fun ds ↦ V ds ++ E₀) t).run s =
      (worldImpl D ω V t).run (s.1 ++ E₀, s.2) := by
  rcases t with (n | q) | d
  · simp [worldImpl]
  · simp only [worldImpl, StateT.run_mk]
    rw [← permWith_swap (hV s.2) q s.1]
    simp [Functor.map_map]
  · simp [worldImpl]

/-- **A run against WP-H's world, `E₀` moved into the state**: with the fixed edges `V ds ++ E₀` behind the own
edges, from `E`, it is the run with `V ds` behind them from `E ++ E₀`, the state mapped by `· ++ E₀`, when every
`V ds` is compatible with `E₀`. -/
theorem run_worldImpl_swap {α : Type} (D : DataOracle Ω DS DQ DA N) (ω : Ω) (V : DS → PermutationEdges S)
    (E₀ : PermutationEdges S) (hV : ∀ ds, Compat (V ds) E₀) (oa : OracleComp (GSpec S DQ DA) α)
    (E : PermutationEdges S) (d : DS) :
    (fun p ↦ (p.1, (p.2.1 ++ E₀, p.2.2))) <$> (simulateQ (worldImpl D ω fun ds ↦ V ds ++ E₀) oa).run (E, d) =
      (simulateQ (worldImpl D ω V) oa).run (E ++ E₀, d) :=
  map_run_simulateQ_eq _ _ (fun s ↦ (s.1 ++ E₀, s.2)) (worldImpl_swap D ω V E₀ hV) oa (E, d)

/-- **WP-H's world with fixed edges of the same members**, each functional, is the same oracle. -/
theorem worldImpl_congr (D : DataOracle Ω DS DQ DA N) (ω : Ω) (V V' : DS → PermutationEdges S)
    (hV : ∀ ds, Functional (V ds)) (hmem : ∀ ds e, e ∈ V ds ↔ e ∈ V' ds) :
    worldImpl D ω V = worldImpl D ω V' := by
  have h : ∀ ds, permWith (V ds) = permWith (V' ds) := fun ds ↦ permWith_congr (hV ds) (hmem ds)
  funext t
  rcases t with (n | q) | d
  · rfl
  · simp only [worldImpl, h]
  · rfl

/-! ### The hybrid against the simulator's order -/

/-- **The simulator's order in WP-H's world**: the revealed leaves' chains (`openChains`, the first leaf first)
behind the own edges, `E₀` in the state. -/
def openImpl (X : Setup S Ω DS DQ DA Row Dg N L) (ω : Ω) (ys : Ys N L S) :
    QueryImpl (GSpec S DQ DA) (StateT (PermutationEdges S × DS) ProbComp) :=
  worldImpl X.data ω fun ds ↦ V5z.LeafProg.openChains X.chain (X.row ω) ys (X.data.revealed ds)

omit [DecidableEq S] [Fintype S] [SampleableType S] in
theorem mem_chains_univ (c : Chain S Row Dg L) (row : Fin N → Row) (ys : Ys N L S) (R : Finset (Fin N))
    (e : S × S) (he : e ∈ c.chains row ys R) : e ∈ c.chains row ys Finset.univ := by
  obtain ⟨i, -, k, rfl⟩ := (c.mem_chains row ys R e).1 he
  exact (c.mem_chains row ys Finset.univ _).2 ⟨i, Finset.mem_univ _, k, rfl⟩

omit [DecidableEq S] [Fintype S] [SampleableType S] in
theorem mem_chains_open (c : Chain S Row Dg L) (row : Fin N → Row) (ys : Ys N L S) (R : Finset (Fin N))
    (e : S × S) : e ∈ c.chains row ys R ↔ e ∈ V5z.LeafProg.openChains c row ys R := by
  rw [c.mem_chains, V5z.LeafProg.mem_openChains]

/-- **The hybrid's run in the simulator's order**: at clean chains, the hybrid (`new ++ chains(revealed) ++ E₀`,
from `([], d₀)`) is the run against `openImpl` (`new ++ E₀ ++ openChains(revealed)`, from `(E₀, d₀)`), the state
mapped by `· ++ E₀`, for any computation. -/
theorem hyb_run_open (X : Setup S Ω DS DQ DA Row Dg N L) (E₀ : PermutationEdges S) (ω : Ω) (ys : Ys N L S)
    (hc : Clean (X.chain.chains (X.row ω) ys Finset.univ) E₀) {α : Type} (oa : OracleComp (GSpec S DQ DA) α)
    (d₀ : DS) :
    (fun p ↦ (p.1, (p.2.1 ++ E₀, p.2.2))) <$> (simulateQ (hybImpl X E₀ ω ys) oa).run ([], d₀) =
      (simulateQ (openImpl X ω ys) oa).run (E₀, d₀) := by
  have h1 := run_worldImpl_swap X.data ω (fun ds ↦ X.chain.chains (X.row ω) ys (X.data.revealed ds)) E₀
    (fun ds ↦ hc.compat.mono (mem_chains_univ _ _ _ _)) oa [] d₀
  rw [List.nil_append] at h1
  rw [hybImpl, h1, openImpl,
    worldImpl_congr X.data ω _ _ (fun ds ↦ hc.functional.mono (mem_chains_univ _ _ _ _))
      (fun ds e ↦ mem_chains_open _ _ _ _ e)]

/-- The outputs alone. -/
theorem hyb_run'_open (X : Setup S Ω DS DQ DA Row Dg N L) (E₀ : PermutationEdges S) (ω : Ω) (ys : Ys N L S)
    (hc : Clean (X.chain.chains (X.row ω) ys Finset.univ) E₀) {α : Type} (oa : OracleComp (GSpec S DQ DA) α)
    (d₀ : DS) :
    (simulateQ (hybImpl X E₀ ω ys) oa).run' ([], d₀) = (simulateQ (openImpl X ω ys) oa).run' (E₀, d₀) := by
  rw [StateT.run'_eq, StateT.run'_eq, ← hyb_run_open X E₀ ω ys hc oa d₀, Functor.map_map]

/-- The outputs and the data oracle's final state. -/
theorem hyb_runS_open (X : Setup S Ω DS DQ DA Row Dg N L) (E₀ : PermutationEdges S) (ω : Ω) (ys : Ys N L S)
    (hc : Clean (X.chain.chains (X.row ω) ys Finset.univ) E₀) {α : Type} (oa : OracleComp (GSpec S DQ DA) α)
    (d₀ : DS) :
    (fun p ↦ (p.1, p.2.2)) <$> (simulateQ (hybImpl X E₀ ω ys) oa).run ([], d₀) =
      (fun p ↦ (p.1, p.2.2)) <$> (simulateQ (openImpl X ω ys) oa).run (E₀, d₀) := by
  rw [← hyb_run_open X E₀ ω ys hc oa d₀, Functor.map_map]

end World

/-! ### The chains are clean but with probability `leafErr` -/

section Prob

variable {Ω DS DQ DA Row Dg : Type} {N L : ℕ}
variable [DecidableEq S] [Fintype S] [SampleableType S]

/-- **A fresh coordinate**: a uniform function's value at `a` meets a relation with at most one solution against
anything computed from the other values with probability at most `1/|X|`. -/
theorem prEvent_fresh_le {ι X Z : Type} [DecidableEq ι] [Fintype X] [SampleableType X] [SampleableType (ι → X)]
    (a : ι) (h : (ι → X) → Z) (hh : ∀ f x, h (Function.update f a x) = h f) (R : X → Z → Prop)
    (hR : ∀ z x x', R x z → R x' z → x = x') :
    Pr{let f ← ($ᵗ (ι → X) : ProbComp (ι → X))}[R (f a) (h f)] ≤ (Fintype.card X : ℝ≥0∞)⁻¹ := by
  have hbij : Function.Bijective
      (Function.uncurry fun (g : ι → X) (x : X) ↦ (Function.update g a x, g a)) := by
    refine ⟨fun ⟨g, x⟩ ⟨g', x'⟩ he ↦ ?_, fun ⟨f, b⟩ ↦ ⟨(Function.update f a b, f a), ?_⟩⟩
    · simp only [Function.uncurry_apply_pair, Prod.mk.injEq] at he
      obtain ⟨h1, h2⟩ := he
      have hx : x = x' := by simpa using congrFun h1 a
      subst hx
      refine Prod.ext (funext fun j ↦ ?_) rfl
      by_cases hj : j = a
      · subst hj; exact h2
      · simpa [hj] using congrFun h1 j
    · simp
  have key : ∀ g : ι → X, Pr{let x ← ($ᵗ X : ProbComp X)}[R x (h g)] ≤ (Fintype.card X : ℝ≥0∞)⁻¹ := by
    intro g
    by_cases hx : ∃ x₀, R x₀ (h g)
    · obtain ⟨x₀, hx₀⟩ := hx
      calc Pr{let x ← ($ᵗ X : ProbComp X)}[R x (h g)] ≤ Pr{let x ← ($ᵗ X : ProbComp X)}[x = x₀] :=
            prEvent_mono _ _ _ fun x hx' ↦ hR _ _ _ hx' hx₀
        _ = _ := SampleableType.prEvent_uniformSample_eq_singleton x₀
    · calc Pr{let x ← ($ᵗ X : ProbComp X)}[R x (h g)] ≤ Pr{let _ ← ($ᵗ X : ProbComp X)}[False] :=
            prEvent_mono _ _ _ fun x hx' ↦ hx ⟨x, hx'⟩
        _ = 0 := prEvent_false _
        _ ≤ _ := zero_le
  calc Pr{let f ← ($ᵗ (ι → X) : ProbComp (ι → X))}[R (f a) (h f)]
      = Pr{let z ← ($ᵗ ((ι → X) × X) : ProbComp _)}[R (z.1 a) (h z.1)] :=
        (SampleableType.prEvent_uniformSample_fst (β := X) (fun f : ι → X ↦ R (f a) (h f))).symm
    _ = Pr{let g ← ($ᵗ (ι → X) : ProbComp (ι → X)); let x ← ($ᵗ X : ProbComp X)}[R x (h g)] := by
        rw [← SampleableType.prEvent_uniformSample_pair_of_bijective hbij
          (fun z : (ι → X) × X ↦ R (z.1 a) (h z.1))]
        simp only [Function.update_self, hh]
    _ ≤ _ := by
        have := prEvent_bind_le_of_forall_le ($ᵗ (ι → X) : ProbComp (ι → X))
          (fun g ↦ (fun x ↦ (g, x)) <$> ($ᵗ X : ProbComp X)) (fun z ↦ R z.2 (h z.1)) fun g ↦ by
            simpa only [prEvent_norm] using key g
        simpa only [prEvent_norm] using this

variable (c : Chain S Row Dg L) (row : Fin N → Row)

/-- **A chain input** given the answers as one function of (leaf, call). -/
def inpU (u : Fin N × Fin (L + 1) → S) (p : Fin N × Fin (L + 1)) : S :=
  c.inp (row p.1) (fun k ↦ u (p.1, k)) p.2

omit [DecidableEq S] [Fintype S] [SampleableType S] in
theorem inpU_zero (u : Fin N × Fin (L + 1) → S) (i : Fin N) : inpU c row u (i, 0) = c.start (row i) := by
  simp [inpU, Chain.inp]

omit [DecidableEq S] [Fintype S] [SampleableType S] in
theorem inpU_succ (u : Fin N × Fin (L + 1) → S) (i : Fin N) (k : Fin L) :
    inpU c row u (i, k.succ) = c.next k (u (i, k.castSucc)) (row i) := by
  simp [inpU, Chain.inp]

omit [DecidableEq S] [Fintype S] [SampleableType S] in
theorem inpU_update (u : Fin N × Fin (L + 1) → S) (p a : Fin N × Fin (L + 1)) (x : S)
    (ha : ∀ k : Fin L, p.2 = k.succ → a ≠ (p.1, k.castSucc)) :
    inpU c row (Function.update u a x) p = inpU c row u p := by
  obtain ⟨i, k⟩ := p
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
  · rw [inpU_zero, inpU_zero]
  · rw [inpU_succ, inpU_succ, Function.update_of_ne (ha k' rfl).symm]

omit [DecidableEq S] [Fintype S] [SampleableType S] in
theorem mem_chains_curry (u : Fin N × Fin (L + 1) → S) (e : S × S) :
    e ∈ c.chains row (Function.curry u) Finset.univ ↔ ∃ p, e = (inpU c row u p, u p) := by
  rw [c.mem_chains]
  constructor
  · rintro ⟨i, -, k, rfl⟩
    exact ⟨(i, k), rfl⟩
  · rintro ⟨⟨i, k⟩, rfl⟩
    exact ⟨i, Finset.mem_univ _, k, rfl⟩

omit [DecidableEq S] in
/-- An input of a later call meets a state with probability at most `1/|S|`. -/
theorem prEvent_inp_le (hnext : ∀ k r, Function.Injective fun y ↦ c.next k y r) (p : Fin N × Fin (L + 1))
    (h : (Fin N × Fin (L + 1) → S) → S)
    (hh : ∀ u x k, p.2 = Fin.succ k → h (Function.update u (p.1, k.castSucc) x) = h u) :
    Pr{let u ← ($ᵗ (Fin N × Fin (L + 1) → S) : ProbComp _)}[p.2 ≠ 0 ∧ inpU c row u p = h u] ≤
      (Fintype.card S : ℝ≥0∞)⁻¹ := by
  obtain ⟨i, k⟩ := p
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
  · calc _ ≤ Pr{let _ ← ($ᵗ (Fin N × Fin (L + 1) → S) : ProbComp _)}[False] :=
          prEvent_mono _ _ _ fun _ hu ↦ hu.1 rfl
      _ = 0 := prEvent_false _
      _ ≤ _ := zero_le
  · calc _ ≤ Pr{let u ← ($ᵗ (Fin N × Fin (L + 1) → S) : ProbComp _)}[c.next k' (u (i, k'.castSucc)) (row i) = h u] :=
          prEvent_mono _ _ _ fun u hu ↦ by rw [← inpU_succ]; exact hu.2
      _ ≤ _ := prEvent_fresh_le (i, k'.castSucc) h (fun u x ↦ hh u x k' rfl)
          (fun x z ↦ c.next k' x (row i) = z) fun z x x' hx hx' ↦ hnext k' (row i) (hx.trans hx'.symm)

/-- **The chains are clean but with probability `leafErr`**: over uniform chain answers, a chain edge shares an
input or an output with another chain edge or an edge of `E₀` with probability at most WP-H's `leafErr c row E₀`. -/
theorem prEvent_not_clean (hnext : ∀ k r, Function.Injective fun y ↦ c.next k y r) (E₀ : PermutationEdges S) :
    Pr{let ys ← ($ᵗ (Ys N L S) : ProbComp (Ys N L S))}[¬ Clean (c.chains row ys Finset.univ) E₀] ≤
      leafErr c row E₀ := by
  classical
  set M := Fin N × Fin (L + 1)
  set s : ℝ≥0∞ := (Fintype.card S : ℝ≥0∞)⁻¹
  -- the events
  let A : Prop := ∃ i : Fin N, c.start (row i) ∈ E₀.map Prod.fst ∨ ∃ j < i, c.start (row j) = c.start (row i)
  let Q' : M × Fin E₀.length → (M → S) → Prop := fun q u ↦
    u q.1 = (E₀.get q.2).2 ∨ (q.1.2 ≠ 0 ∧ inpU c row u q.1 = (E₀.get q.2).1)
  let Q : M × M → (M → S) → Prop := fun q u ↦
    q.1 ≠ q.2 ∧ (u q.1 = u q.2 ∨ (q.1.2 ≠ 0 ∧ inpU c row u q.1 = inpU c row u q.2))
  have himp : ∀ u : M → S, ¬ Clean (c.chains row (Function.curry u) Finset.univ) E₀ →
      A ∨ (∃ q, Q' q u) ∨ (∃ q, Q q u) := by
    intro u hu
    simp only [Clean, Compat, not_forall] at hu
    obtain ⟨e, he, e', he', hsh, hne⟩ := hu
    obtain ⟨p, rfl⟩ := (mem_chains_curry c row u e).1 he
    rcases List.mem_append.1 he' with he' | he'
    · obtain ⟨p', rfl⟩ := (mem_chains_curry c row u e').1 he'
      have hpp : p ≠ p' := fun h ↦ hne (by rw [h])
      rcases hsh with hsh | hsh
      · by_cases h0 : p.2 = 0
        · by_cases h0' : p'.2 = 0
          · -- two first inputs equal: two leaves' first blocks
            left
            have hi : p.1 ≠ p'.1 := fun h ↦ hpp (Prod.ext h (h0.trans h0'.symm))
            have hs : c.start (row p.1) = c.start (row p'.1) := by
              have := hsh
              obtain ⟨i, k⟩ := p
              obtain ⟨i', k'⟩ := p'
              simp only at h0 h0' this
              subst h0 h0'
              rwa [inpU_zero, inpU_zero] at this
            rcases lt_or_gt_of_ne hi with hlt | hlt
            · exact ⟨p'.1, Or.inr ⟨p.1, hlt, hs⟩⟩
            · exact ⟨p.1, Or.inr ⟨p'.1, hlt, hs.symm⟩⟩
          · exact Or.inr (Or.inr ⟨(p', p), hpp.symm, Or.inr ⟨h0', hsh.symm⟩⟩)
        · exact Or.inr (Or.inr ⟨(p, p'), hpp, Or.inr ⟨h0, hsh⟩⟩)
      · exact Or.inr (Or.inr ⟨(p, p'), hpp, Or.inl hsh⟩)
    · obtain ⟨m, hm⟩ := List.get_of_mem he'
      subst hm
      rcases hsh with hsh | hsh
      · by_cases h0 : p.2 = 0
        · left
          refine ⟨p.1, Or.inl (List.mem_map.2 ⟨E₀.get m, List.get_mem _ _, ?_⟩)⟩
          obtain ⟨i, k⟩ := p
          simp only at h0 hsh
          subst h0
          rw [← hsh, inpU_zero]
        · exact Or.inr (Or.inl ⟨(p, m), Or.inr ⟨h0, hsh⟩⟩)
      · exact Or.inr (Or.inl ⟨(p, m), Or.inl hsh⟩)
  -- the bounds
  have hA : Pr{let _ ← ($ᵗ (M → S) : ProbComp (M → S))}[A] ≤
      ((Finset.univ.filter fun i : Fin N ↦
        c.start (row i) ∈ E₀.map Prod.fst ∨ ∃ j < i, c.start (row j) = c.start (row i)).card : ℝ≥0∞) := by
    by_cases hA : A
    · obtain ⟨i, hi⟩ := hA
      refine (prEvent_le_one _).trans ?_
      exact Nat.one_le_cast.2 (Finset.card_pos.2 ⟨i, by simpa using hi⟩)
    · calc _ ≤ Pr{let _ ← ($ᵗ (M → S) : ProbComp (M → S))}[False] := prEvent_mono _ _ _ fun _ h ↦ hA h
        _ = 0 := prEvent_false _
        _ ≤ _ := zero_le
  have hQ' : ∀ q, Pr{let u ← ($ᵗ (M → S) : ProbComp (M → S))}[Q' q u] ≤ 2 * s := fun q ↦ by
    refine (prEvent_or_le _ _ _).trans ?_
    rw [two_mul]
    refine add_le_add ?_ ?_
    · exact prEvent_fresh_le q.1 (fun _ ↦ (E₀.get q.2).2) (fun _ _ ↦ rfl) (fun x z ↦ x = z)
        fun z x x' hx hx' ↦ hx.trans hx'.symm
    · exact prEvent_inp_le c row hnext q.1 (fun _ ↦ (E₀.get q.2).1) fun _ _ _ _ ↦ rfl
  have hQ : ∀ q, Pr{let u ← ($ᵗ (M → S) : ProbComp (M → S))}[Q q u] ≤ 2 * s := fun q ↦ by
    by_cases hq : q.1 = q.2
    · calc _ ≤ Pr{let _ ← ($ᵗ (M → S) : ProbComp (M → S))}[False] :=
            prEvent_mono _ _ _ fun _ h ↦ h.1 hq
        _ = 0 := prEvent_false _
        _ ≤ _ := zero_le
    refine (prEvent_mono _ _ _ fun u h ↦ h.2).trans ((prEvent_or_le _ _ _).trans ?_)
    rw [two_mul]
    refine add_le_add ?_ ?_
    · exact prEvent_fresh_le q.1 (fun u ↦ u q.2) (fun u x ↦ Function.update_of_ne (Ne.symm hq) _ _)
        (fun x z ↦ x = z) fun z x x' hx hx' ↦ hx.trans hx'.symm
    · obtain ⟨⟨i, j⟩, ⟨i', j'⟩⟩ := q
      refine prEvent_inp_le c row hnext (i, j) (fun u ↦ inpU c row u (i', j')) fun u x k hk ↦ ?_
      refine inpU_update c row u (i', j') _ x fun k' hk' he ↦ hq ?_
      simp only [Prod.mk.injEq] at he hk hk'
      obtain ⟨rfl, he⟩ := he
      have : k = k' := Fin.castSucc_injective _ he
      subst this
      exact Prod.ext rfl (hk.trans hk'.symm)
  -- the union
  have hcard1 : (Fintype.card (M × Fin E₀.length) : ℝ≥0∞) = ((N * (L + 1) * E₀.length : ℕ) : ℝ≥0∞) := by
    simp [M, Fintype.card_prod, Fintype.card_fin]
  have hcard2 : (Fintype.card (M × M) : ℝ≥0∞) = ((N * (L + 1) * (N * (L + 1)) : ℕ) : ℝ≥0∞) := by
    simp [M, Fintype.card_prod, Fintype.card_fin]
  calc Pr{let ys ← ($ᵗ (Ys N L S) : ProbComp (Ys N L S))}[¬ Clean (c.chains row ys Finset.univ) E₀]
      = Pr{let u ← ($ᵗ (M → S) : ProbComp (M → S))}[¬ Clean (c.chains row (Function.curry u) Finset.univ) E₀] :=
        (SampleableType.prEvent_uniformSample_equiv (Equiv.curry (Fin N) (Fin (L + 1)) S)
          (fun ys ↦ ¬ Clean (c.chains row ys Finset.univ) E₀)).symm
    _ ≤ Pr{let u ← ($ᵗ (M → S) : ProbComp (M → S))}[A ∨ ((∃ q, Q' q u) ∨ (∃ q, Q q u))] :=
        prEvent_mono _ _ _ himp
    _ ≤ Pr{let _ ← ($ᵗ (M → S) : ProbComp (M → S))}[A] +
          (Pr{let u ← ($ᵗ (M → S) : ProbComp (M → S))}[∃ q, Q' q u] +
            Pr{let u ← ($ᵗ (M → S) : ProbComp (M → S))}[∃ q, Q q u]) :=
        (prEvent_or_le _ _ _).trans (add_le_add le_rfl (prEvent_or_le _ _ _))
    _ ≤ ((Finset.univ.filter fun i : Fin N ↦
          c.start (row i) ∈ E₀.map Prod.fst ∨ ∃ j < i, c.start (row j) = c.start (row i)).card : ℝ≥0∞) +
          (Fintype.card (M × Fin E₀.length) * (2 * s) + Fintype.card (M × M) * (2 * s)) :=
        add_le_add hA (add_le_add (prEvent_exists_le_card_mul _ _ hQ') (prEvent_exists_le_card_mul _ _ hQ))
    _ = leafErr c row E₀ := by
        rw [leafErr, hcard1, hcard2]
        congr 1
        simp only [s, div_eq_mul_inv]
        push_cast
        ring

end Prob

/-! ### The experiments -/

section Exp

variable {Ω DS DQ DA Row Dg : Type} {N L : ℕ}
variable [DecidableEq S] [Fintype S] [SampleableType S]
variable (X : Setup S Ω DS DQ DA Row Dg N L) {α : Type}
  (G : (Fin N → Dg) → OracleComp (GSpec S DQ DA) α) (E₀ : PermutationEdges S) (d₀ : DS)

/-- **The hybrid in the simulator's order, the secret returned** (`MerkleTagged.hybExpW` with `openImpl` from
`(E₀, d₀)`). -/
def openExpW (samp : ProbComp Ω) : ProbComp (Ω × α) := do
  let ω ← samp
  let ys ← $ᵗ (Ys N L S)
  (fun a ↦ (ω, a)) <$> (simulateQ (openImpl X ω ys) (G (X.chain.digests ys))).run' (E₀, d₀)

/-- **The hybrid in the simulator's order, the secret and the data oracle's final state returned**
(`MerkleTagged.hybExpWS` with `openImpl` from `(E₀, d₀)`). -/
def openExpWS (samp : ProbComp Ω) : ProbComp (Ω × α × DS) := do
  let ω ← samp
  let ys ← $ᵗ (Ys N L S)
  (fun p ↦ (ω, p.1, p.2.2)) <$> (simulateQ (openImpl X ω ys) (G (X.chain.digests ys))).run (E₀, d₀)

/-- **Two experiments equal at clean chains** are within the expected `leafErr`. -/
theorem close_of_clean {γ : Type} (hnext : ∀ k r, Function.Injective fun y ↦ X.chain.next k y r)
    (samp : ProbComp Ω) (F F' : Ω → Ys N L S → ProbComp γ)
    (hF : ∀ ω ys, Clean (X.chain.chains (X.row ω) ys Finset.univ) E₀ → F ω ys = F' ω ys) :
    CloseF (samp >>= fun ω ↦ ($ᵗ (Ys N L S) : ProbComp (Ys N L S)) >>= F ω)
      (samp >>= fun ω ↦ ($ᵗ (Ys N L S) : ProbComp (Ys N L S)) >>= F' ω)
      (∑' ω, Pr{let w ← samp}[w = ω] * leafErr X.chain (X.row ω) E₀) := by
  classical
  refine (CloseF.bind_left samp
    (fun ω ↦ Pr{let ys ← ($ᵗ (Ys N L S) : ProbComp (Ys N L S))}[¬ Clean (X.chain.chains (X.row ω) ys Finset.univ) E₀])
    fun ω ↦ ?_).mono (ENNReal.tsum_le_tsum fun ω ↦ by
      gcongr
      exact prEvent_not_clean X.chain (X.row ω) hnext E₀)
  rw [← expect_ind]
  refine CloseF.bind_left _ _ fun ys ↦ ?_
  by_cases h : Clean (X.chain.chains (X.row ω) ys Finset.univ) E₀
  · rw [hF ω ys h]
    exact (CloseF.refl _).mono zero_le
  · exact CloseF.of_one_le (by simp [h])

/-- **The hybrid against the simulator's order**, the secret and the data oracle's state returned: within the
expected `leafErr`. -/
theorem hyb_close_openWS (hnext : ∀ k r, Function.Injective fun y ↦ X.chain.next k y r) (samp : ProbComp Ω) :
    CloseF (V5z.MerkleTagged.hybExpWS X G E₀ d₀ samp) (openExpWS X G E₀ d₀ samp)
      (∑' ω, Pr{let w ← samp}[w = ω] * leafErr X.chain (X.row ω) E₀) :=
  close_of_clean X E₀ hnext samp _ _ fun ω ys hc ↦ by
    rw [← hyb_run_open X E₀ ω ys hc _ d₀, Functor.map_map]

/-- The other way. -/
theorem open_close_hybWS (hnext : ∀ k r, Function.Injective fun y ↦ X.chain.next k y r) (samp : ProbComp Ω) :
    CloseF (openExpWS X G E₀ d₀ samp) (V5z.MerkleTagged.hybExpWS X G E₀ d₀ samp)
      (∑' ω, Pr{let w ← samp}[w = ω] * leafErr X.chain (X.row ω) E₀) :=
  close_of_clean X E₀ hnext samp _ _ fun ω ys hc ↦ by
    rw [← hyb_run_open X E₀ ω ys hc _ d₀, Functor.map_map]

/-- **The hybrid against the simulator's order**, the secret returned. -/
theorem hyb_close_openW (hnext : ∀ k r, Function.Injective fun y ↦ X.chain.next k y r) (samp : ProbComp Ω) :
    CloseF (V5z.MerkleTagged.hybExpW X G E₀ d₀ samp) (openExpW X G E₀ d₀ samp)
      (∑' ω, Pr{let w ← samp}[w = ω] * leafErr X.chain (X.row ω) E₀) :=
  close_of_clean X E₀ hnext samp _ _ fun ω ys hc ↦ by
    rw [hybRun, hyb_run'_open X E₀ ω ys hc _ d₀]

/-- The other way. -/
theorem open_close_hybW (hnext : ∀ k r, Function.Injective fun y ↦ X.chain.next k y r) (samp : ProbComp Ω) :
    CloseF (openExpW X G E₀ d₀ samp) (V5z.MerkleTagged.hybExpW X G E₀ d₀ samp)
      (∑' ω, Pr{let w ← samp}[w = ω] * leafErr X.chain (X.row ω) E₀) :=
  close_of_clean X E₀ hnext samp _ _ fun ω ys hc ↦ by
    rw [hybRun, hyb_run'_open X E₀ ω ys hc _ d₀]

end Exp

end

end V5z.EdgeOrder

/-- info: 'V5z.EdgeOrder.hyb_run_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.EdgeOrder.hyb_run_open

/-- info: 'V5z.EdgeOrder.prEvent_not_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.EdgeOrder.prEvent_not_clean

/-- info: 'V5z.EdgeOrder.hyb_close_openWS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.EdgeOrder.hyb_close_openWS

/-- info: 'V5z.EdgeOrder.open_close_hybWS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.EdgeOrder.open_close_hybWS

/-- info: 'V5z.EdgeOrder.hyb_close_openW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.EdgeOrder.hyb_close_openW

/-- info: 'V5z.EdgeOrder.open_close_hybW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.EdgeOrder.open_close_hybW
