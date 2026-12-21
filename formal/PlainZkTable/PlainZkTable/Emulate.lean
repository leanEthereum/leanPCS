-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P: `W`'s step in the `T`-first hybrid order). The programmed permutation is WP-H's
-- (`MerkleHide.permWith`); the lazily sampled draws are leanerVM `mumbai`'s (6175f1a0, MIT OR Apache-2.0:
-- `uniformAvoiding`); `CloseF` is `formal/EndToEnd/ZK/PcsFresh.lean`'s.
import PlainZkTable.PrefixDefs
import ZK.PcsFresh
import ZK.ProverBridgeEager

/-!
# Programming is a private lookup, up to collisions

The simulator's oracle (`progImpl`, `ZK5End`'s `progOracle`: the lazily sampled permutation with programmed edges
behind its own) with edges `V` programmed in front of the programmed edges `W` answers like the oracle with `W` alone
behind a **private lookup** of `V` (`emulate V`: a query `V` answers is answered from `V`, any other passed on). The
second is a computation of the model (`simulateQ (emulate V) oa`), so an environment that programs `V` can be replaced
by one that keeps `V` to itself.

They differ only when a fresh answer of the second lands on `V` (an input or output `V` already has): its draws avoid
the edges and `W`, not `V`. **`close_prog_emulate`**, **`close_emulate_prog`**: for a computation of at most `Q`
calls of `π`, `π⁻¹`, from edges `E` that do not conflict with `V` (`NoConf`: an edge of `V` and an edge of `E` or `W`
sharing an input or an output are equal), with `|E| + |V| + |W| + Q ≤ Lmax < |state|`, the two runs (output and
the permutation's edges) are within `Q δ` and `2 Q δ` on every `[0, 1]`-valued observation,
`δ = |V| / (|state| − Lmax)` (`|state| = 2^1600`).
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable.Emulate

open OracleComp OracleSpec Common MerkleHide PcsQuotient.EndToEnd PcsQuotient.EndToEnd.Eager
open LeanVM.Semantics LeanVM.Protocol
open scoped ENNReal

set_option autoImplicit false

noncomputable section

/-- Lists of edges. -/
abbrev PE : Type := PermutationEdges KeccakState

/-! ## The oracles -/

/-- **The simulator's oracle** (`ZK5End.Defs.progOracle`): coins forwarded, `π` and `π⁻¹` the lazily sampled
permutation with the programmed edges (the state's second component) behind its own. -/
def progImpl : QueryImpl RandomPermutationOracles (StateT (PE × PE) ProbComp)
  | .inl n => StateT.mk fun s ↦ (fun u ↦ (u, s)) <$> (liftM (unifSpec.query n) : ProbComp (Fin (n + 1)))
  | .inr q => StateT.mk fun s ↦ (fun p ↦ (p.1, (p.2, s.2))) <$> (permWith s.2 q).run s.1

/-- **A private lookup of `V`**: a query `V` answers is answered from `V`, any other passed on to the model. -/
def emulate (V : PE) : QueryImpl RandomPermutationOracles (OracleComp RandomPermutationOracles)
  | .inl n => liftM (RandomPermutationOracles.query (.inl n))
  | .inr (.forward x) => match forwardLookup V x with
    | some y => pure y
    | none => liftM (RandomPermutationOracles.query (.inr (.forward x)))
  | .inr (.inverse y) => match inverseLookup V y with
    | some x => pure x
    | none => liftM (RandomPermutationOracles.query (.inr (.inverse y)))

/-- A coin, the edges kept. -/
def coinE (n : ℕ) : StateT PE ProbComp (Fin (n + 1)) :=
  StateT.mk fun E ↦ (fun u ↦ (u, E)) <$> (liftM (unifSpec.query n) : ProbComp (Fin (n + 1)))

/-- The simulator's oracle on the edges alone, the programmed edges `W` fixed. -/
def progE (W : PE) : QueryImpl RandomPermutationOracles (StateT PE ProbComp)
  | .inl n => coinE n
  | .inr q => permWith W q

/-- The private lookup of `V` in front of the simulator's oracle with `W`, on the edges alone. -/
def privE (V W : PE) : QueryImpl RandomPermutationOracles (StateT PE ProbComp)
  | .inl n => coinE n
  | .inr (.forward x) => match forwardLookup V x with
    | some y => pure y
    | none => permWith W (.forward x)
  | .inr (.inverse y) => match inverseLookup V y with
    | some x => pure x
    | none => permWith W (.inverse y)

/-! ## The oracles on the edges alone -/

theorem run_qb {σ α : Type} (impl : QueryImpl RandomPermutationOracles (StateT σ ProbComp))
    (t : RandomPermutationOracles.Domain) (k : RandomPermutationOracles.Range t → OracleComp RandomPermutationOracles α)
    (s : σ) :
    (simulateQ impl (liftM (RandomPermutationOracles.query t) >>= k)).run s =
      (impl t).run s >>= fun z ↦ (simulateQ impl (k z.1)).run z.2 := by
  simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
    StateT.run_bind]

theorem progImpl_run (W : PE) (t : RandomPermutationOracles.Domain) (E : PE) :
    (progImpl t).run (E, W) = (fun z ↦ (z.1, (z.2, W))) <$> (progE W t).run E := by
  rcases t with n | q
  · simp only [progImpl, progE, coinE, StateT.run_mk, Functor.map_map]
    rfl
  · simp only [progImpl, progE, StateT.run_mk]
    rfl

/-- **The simulator's oracle, the programmed edges fixed**, is `progE`. -/
theorem run_progImpl {α : Type} (W : PE) (oa : OracleComp RandomPermutationOracles α) (E : PE) :
    (simulateQ progImpl oa).run (E, W) = (fun z ↦ (z.1, (z.2, W))) <$> (simulateQ (progE W) oa).run E := by
  induction oa using OracleComp.inductionOn generalizing E with
  | pure a => simp
  | query_bind t k ih =>
    rw [run_qb, run_qb, progImpl_run, bind_map_left, map_bind]
    exact bind_congr fun z ↦ ih z.1 z.2

theorem emulate_run (V W : PE) (t : RandomPermutationOracles.Domain) (E : PE) :
    (simulateQ progImpl (emulate V t)).run (E, W) = (fun z ↦ (z.1, (z.2, W))) <$> (privE V W t).run E := by
  rcases t with n | (x | y)
  · simp only [emulate, privE, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
    rw [progImpl_run]
    rfl
  · simp only [emulate, privE]
    cases forwardLookup V x with
    | some y => simp
    | none =>
      simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
      rw [progImpl_run]
      rfl
  · simp only [emulate, privE]
    cases inverseLookup V y with
    | some x => simp
    | none =>
      simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
      rw [progImpl_run]
      rfl

/-- **The private lookup run by the simulator's oracle** is `privE`. -/
theorem run_emulate {α : Type} (V W : PE) (oa : OracleComp RandomPermutationOracles α) (E : PE) :
    (simulateQ progImpl (simulateQ (emulate V) oa)).run (E, W) =
      (fun z ↦ (z.1, (z.2, W))) <$> (simulateQ (privE V W) oa).run E := by
  induction oa using OracleComp.inductionOn generalizing E with
  | pure a => simp
  | query_bind t k ih =>
    rw [run_qb]
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind]
    rw [emulate_run, bind_map_left, map_bind]
    exact bind_congr fun z ↦ ih z.1 z.2

/-! ## Closeness -/

/-- **No conflict** between the edges `V` and the edges `E` or `W`: two sharing an input or an output are equal. -/
def NoConf (V W E : PE) : Prop := ∀ e ∈ V, ∀ e' ∈ E ++ W, (e.1 = e'.1 ∨ e.2 = e'.2) → e = e'


/-! ### Lookups -/

theorem forwardLookup_append (l₁ l₂ : PE) (x : KeccakState) :
    forwardLookup (l₁ ++ l₂) x = (forwardLookup l₁ x).or (forwardLookup l₂ x) := by
  induction l₁ with
  | nil => simp [forwardLookup]
  | cons e l ih =>
    obtain ⟨a, b⟩ := e
    simp only [List.cons_append, forwardLookup]
    split_ifs <;> simp [ih]

theorem inverseLookup_append (l₁ l₂ : PE) (y : KeccakState) :
    inverseLookup (l₁ ++ l₂) y = (inverseLookup l₁ y).or (inverseLookup l₂ y) := by
  induction l₁ with
  | nil => simp [inverseLookup]
  | cons e l ih =>
    obtain ⟨a, b⟩ := e
    simp only [List.cons_append, inverseLookup]
    split_ifs <;> simp [ih]

theorem permWith_fwd_some {W E : PE} {x y : KeccakState} (h : forwardLookup (E ++ W) x = some y) :
    (permWith W (.forward x)).run E = pure (y, E) := by
  simp only [permWith, StateT.run_mk, h]

theorem permWith_fwd_none {W E : PE} {x : KeccakState} (h : forwardLookup (E ++ W) x = none) :
    (permWith W (.forward x)).run E = (fun y ↦ (y, (x, y) :: E)) <$> uniformAvoiding ((E ++ W).map Prod.snd) := by
  simp only [permWith, StateT.run_mk, h]

theorem permWith_inv_some {W E : PE} {x y : KeccakState} (h : inverseLookup (E ++ W) y = some x) :
    (permWith W (.inverse y)).run E = pure (x, E) := by
  simp only [permWith, StateT.run_mk, h]

theorem permWith_inv_none {W E : PE} {y : KeccakState} (h : inverseLookup (E ++ W) y = none) :
    (permWith W (.inverse y)).run E = (fun x ↦ (x, (x, y) :: E)) <$> uniformAvoiding ((E ++ W).map Prod.fst) := by
  simp only [permWith, StateT.run_mk, h]

/-- A known forward input: both oracles answer it alike. -/
theorem fwd_some {V W E : PE} (hNC : NoConf V W E) {x y : KeccakState}
    (h : forwardLookup (E ++ (V ++ W)) x = some y) :
    (progE (V ++ W) (.inr (.forward x))).run E = pure (y, E) ∧
      (privE V W (.inr (.forward x))).run E = pure (y, E) := by
  refine ⟨permWith_fwd_some h, ?_⟩
  rw [forwardLookup_append, forwardLookup_append] at h
  cases hE : forwardLookup E x with
  | some yE =>
    rw [hE] at h
    simp only [Option.some_or, Option.some.injEq] at h
    subst h
    cases hV : forwardLookup V x with
    | some y' =>
      have := hNC _ (forwardLookup_mem hV) _ (List.mem_append_left _ (forwardLookup_mem hE)) (Or.inl rfl)
      simp only [Prod.mk.injEq, true_and] at this
      simp only [privE, hV, this]
      rfl
    | none =>
      simp only [privE, hV]
      exact permWith_fwd_some (by rw [forwardLookup_append, hE, Option.some_or])
  | none =>
    rw [hE] at h
    simp only [Option.none_or] at h
    cases hV : forwardLookup V x with
    | some y' =>
      rw [hV] at h
      simp only [Option.some_or, Option.some.injEq] at h
      subst h
      simp only [privE, hV]
      rfl
    | none =>
      rw [hV, Option.none_or] at h
      simp only [privE, hV]
      exact permWith_fwd_some (by rw [forwardLookup_append, hE, Option.none_or, h])

/-- A known inverse input: both oracles answer it alike. -/
theorem inv_some {V W E : PE} (hNC : NoConf V W E) {x y : KeccakState}
    (h : inverseLookup (E ++ (V ++ W)) y = some x) :
    (progE (V ++ W) (.inr (.inverse y))).run E = pure (x, E) ∧
      (privE V W (.inr (.inverse y))).run E = pure (x, E) := by
  refine ⟨permWith_inv_some h, ?_⟩
  rw [inverseLookup_append, inverseLookup_append] at h
  cases hE : inverseLookup E y with
  | some xE =>
    rw [hE] at h
    simp only [Option.some_or, Option.some.injEq] at h
    subst h
    cases hV : inverseLookup V y with
    | some x' =>
      have := hNC _ (inverseLookup_mem hV) _ (List.mem_append_left _ (inverseLookup_mem hE)) (Or.inr rfl)
      simp only [Prod.mk.injEq, and_true] at this
      simp only [privE, hV, this]
      rfl
    | none =>
      simp only [privE, hV]
      exact permWith_inv_some (by rw [inverseLookup_append, hE, Option.some_or])
  | none =>
    rw [hE] at h
    simp only [Option.none_or] at h
    cases hV : inverseLookup V y with
    | some x' =>
      rw [hV] at h
      simp only [Option.some_or, Option.some.injEq] at h
      subst h
      simp only [privE, hV]
      rfl
    | none =>
      rw [hV, Option.none_or] at h
      simp only [privE, hV]
      exact permWith_inv_some (by rw [inverseLookup_append, hE, Option.none_or, h])

/-! ### Uniform draws outside a list -/

section Generic

set_option linter.unusedSectionVars false

variable {S : Type} [DecidableEq S] [Fintype S] [SampleableType S]


/-- `|state| − Lmax`'s inverse. -/
abbrev cInv (S : Type) [Fintype S] (Lmax : ℕ) : ℝ≥0∞ := ((Fintype.card S - Lmax : ℕ) : ℝ≥0∞)⁻¹

theorem card_outside_ge (l : List S) :
    Fintype.card S - l.length ≤ (outside l).card := by
  have h : (Finset.univ : Finset S) ⊆ outside l ∪ l.toFinset := fun y _ ↦ by
    rcases em (y ∈ l) with hy | hy
    · exact Finset.mem_union_right _ (List.mem_toFinset.2 hy)
    · exact Finset.mem_union_left _ (mem_outside.2 hy)
  have h1 := (Finset.card_le_card h).trans (Finset.card_union_le _ _)
  have h2 := List.toFinset_card_le l
  rw [Finset.card_univ] at h1
  generalize Fintype.card S = N at *
  omega

theorem exists_not_mem (l : List S) (hl : l.length < Fintype.card S) : ∃ y, y ∉ l := by
  by_contra h
  simp only [not_exists, not_not] at h
  have : (Finset.univ : Finset S) ⊆ l.toFinset := fun y _ ↦ List.mem_toFinset.2 (h y)
  have := (Finset.card_le_card this).trans (List.toFinset_card_le l)
  rw [Finset.card_univ] at this
  generalize Fintype.card S = N at *
  omega

theorem prEvent_uA (l : List S) (hl : l.length < Fintype.card S) (b : S) :
    Pr{let y ← uniformAvoiding l}[y = b] = if b ∈ l then 0 else ((outside l).card : ℝ≥0∞)⁻¹ := by
  rw [Eager.prEvent_uniformAvoiding l (exists_not_mem l hl) b]

theorem inv_outside_le (l : List S) {Lmax : ℕ} (hl : l.length ≤ Lmax) :
    ((outside l).card : ℝ≥0∞)⁻¹ ≤ cInv S Lmax := by
  refine ENNReal.inv_le_inv.2 (Nat.cast_le.2 ?_)
  have := card_outside_ge l
  generalize Fintype.card S = N at *
  omega

theorem tsum_ite_mem_le (l : List S) (c : ℝ≥0∞) :
    ∑' y, (if y ∈ l then c else 0) ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    calc ∑' y, (if y ∈ a :: l then c else 0) ≤ ∑' y, ((if y = a then c else 0) + if y ∈ l then c else 0) :=
          ENNReal.tsum_le_tsum fun y ↦ by
            by_cases h1 : y = a <;> by_cases h2 : y ∈ l <;> simp [h1, h2]
      _ = c + ∑' y, (if y ∈ l then c else 0) := by rw [ENNReal.tsum_add, tsum_ite_eq]
      _ ≤ c + l.length * c := by gcongr
      _ = ((a :: l).length : ℝ≥0∞) * c := by rw [List.length_cons, Nat.cast_succ]; ring

/-- The draws outside `l₂` that land in `l₁` (so in `Vout`). -/
theorem hit_le {l₁ l₂ Vout : List S} {Lmax : ℕ} (hl₂ : l₂.length ≤ Lmax)
    (hL : Lmax < Fintype.card S) (hex : ∀ y ∈ l₁, y ∉ l₂ → y ∈ Vout) :
    ∑' y, (if y ∉ l₁ then 0 else Pr{let z ← uniformAvoiding l₂}[z = y]) ≤ Vout.length * cInv S Lmax := by
  refine (ENNReal.tsum_le_tsum fun y ↦ ?_).trans (tsum_ite_mem_le Vout (cInv S Lmax))
  by_cases h1 : y ∈ l₁
  · rw [prEvent_uA l₂ (hl₂.trans_lt hL)]
    by_cases h2 : y ∈ l₂
    · simp [h2]
    · simp only [h1, h2, hex y h1 h2, not_true_eq_false, ↓reduceIte]
      exact inv_outside_le l₂ hl₂
  · simp [h1]

/-! ### Closeness steps -/

/-- **Dominance off a bad set, the other way.** -/
theorem closeF_of_dom' {γ : Type} {X Y : ProbComp γ} (G : γ → Prop) [DecidablePred G]
    (hdom : ∀ a, G a → Pr{let y ← X}[y = a] ≤ Pr{let y ← Y}[y = a]) {ε : ℝ≥0∞}
    (hbad : ∑' a, (if G a then 0 else Pr{let y ← X}[y = a]) ≤ ε) : CloseF X Y ε := fun g hg ↦ by
  calc ∑' a, Pr{let y ← X}[y = a] * g a
      ≤ ∑' a, (Pr{let y ← Y}[y = a] * g a + if G a then 0 else Pr{let y ← X}[y = a]) :=
        ENNReal.tsum_le_tsum fun a ↦ by
          split_ifs with ha
          · rw [add_zero]; gcongr; exact hdom a ha
          · exact le_add_left (mul_le_of_le_one_right' (hg a))
    _ ≤ _ := by rw [ENNReal.tsum_add]; gcongr

theorem bind_left_const {γ δ' : Type} (X : ProbComp γ) {f f' : γ → ProbComp δ'} {ε : ℝ≥0∞}
    (h : ∀ a, CloseF (f a) (f' a) ε) : CloseF (X >>= f) (X >>= f') ε := by
  refine (CloseF.bind_left X (fun _ ↦ ε) h).mono ?_
  rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

theorem tsum_ite_le {l₁ : List S} (hl₁ : l₁.length < Fintype.card S) (ε : ℝ≥0∞) :
    ∑' y, Pr{let z ← uniformAvoiding l₁}[z = y] * (if y ∈ l₁ then 1 else ε) ≤ ε := by
  refine le_of_eq ?_
  calc ∑' y, Pr{let z ← uniformAvoiding l₁}[z = y] * (if y ∈ l₁ then 1 else ε)
      = ∑' y, Pr{let z ← uniformAvoiding l₁}[z = y] * ε := tsum_congr fun y ↦ by
        by_cases h : y ∈ l₁
        · simp only [prEvent_uA l₁ hl₁, h, ↓reduceIte, zero_mul]
        · simp only [h, ↓reduceIte]
    _ = ε := by rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

theorem closeUA {l₁ l₂ Vout : List S} {Lmax : ℕ} (hsub : ∀ y ∈ l₂, y ∈ l₁)
    (hex : ∀ y ∈ l₁, y ∉ l₂ → y ∈ Vout) (hl₁ : l₁.length ≤ Lmax) (hl₂ : l₂.length ≤ Lmax)
    (hL : Lmax < Fintype.card S) :
    CloseF (uniformAvoiding l₁) (uniformAvoiding l₂) (Vout.length * cInv S Lmax) ∧
      CloseF (uniformAvoiding l₂) (uniformAvoiding l₁) (Vout.length * cInv S Lmax) := by
  have hdom : ∀ a, a ∉ l₁ → Pr{let y ← uniformAvoiding l₂}[y = a] ≤ Pr{let y ← uniformAvoiding l₁}[y = a] := by
    intro a ha
    have ha₂ : a ∉ l₂ := fun h ↦ ha (hsub a h)
    simp only [prEvent_uA l₂ (hl₂.trans_lt hL), prEvent_uA l₁ (hl₁.trans_lt hL), ha, ha₂, ↓reduceIte]
    refine ENNReal.inv_le_inv.2 (Nat.cast_le.2 (Finset.card_le_card fun y hy ↦ ?_))
    exact mem_outside.2 fun h ↦ mem_outside.1 hy (hsub y h)
  exact ⟨CloseF.of_dom (fun a ↦ a ∉ l₁) hdom (hit_le hl₂ hL hex),
    closeF_of_dom' (fun a ↦ a ∉ l₁) hdom (hit_le hl₂ hL hex)⟩

/-- **A fresh draw**, the simulator's first. -/
theorem close_fresh {β γ : Type} {l₁ l₂ Vout : List S} {Lmax : ℕ} (hsub : ∀ y ∈ l₂, y ∈ l₁)
    (hex : ∀ y ∈ l₁, y ∉ l₂ → y ∈ Vout) (hl₁ : l₁.length ≤ Lmax) (hl₂ : l₂.length ≤ Lmax)
    (hL : Lmax < Fintype.card S) (g : S → β) (f₁ f₂ : β → ProbComp γ) (ε : ℝ≥0∞)
    (h : ∀ y, y ∉ l₁ → CloseF (f₁ (g y)) (f₂ (g y)) ε) :
    CloseF (g <$> uniformAvoiding l₁ >>= f₁) (g <$> uniformAvoiding l₂ >>= f₂) (ε + Vout.length * cInv S Lmax) := by
  rw [bind_map_left, bind_map_left]
  refine CloseF.trans (Y := uniformAvoiding l₁ >>= fun y ↦ f₂ (g y)) ?_
    (CloseF.bind_right (closeUA hsub hex hl₁ hl₂ hL).1 _)
  refine (CloseF.bind_left (uniformAvoiding l₁) (fun y ↦ if y ∈ l₁ then 1 else ε) fun y ↦ ?_).mono
    (tsum_ite_le (hl₁.trans_lt hL) ε)
  split_ifs with hy
  · exact CloseF.of_one_le le_rfl
  · exact h y hy

/-- **A fresh draw**, the private lookup's first. -/
theorem close_fresh' {β γ : Type} {l₁ l₂ Vout : List S} {Lmax : ℕ} (hsub : ∀ y ∈ l₂, y ∈ l₁)
    (hex : ∀ y ∈ l₁, y ∉ l₂ → y ∈ Vout) (hl₁ : l₁.length ≤ Lmax) (hl₂ : l₂.length ≤ Lmax)
    (hL : Lmax < Fintype.card S) (g : S → β) (f₁ f₂ : β → ProbComp γ) (ε : ℝ≥0∞)
    (h : ∀ y, y ∉ l₁ → CloseF (f₂ (g y)) (f₁ (g y)) ε) :
    CloseF (g <$> uniformAvoiding l₂ >>= f₂) (g <$> uniformAvoiding l₁ >>= f₁)
      (ε + 2 * Vout.length * cInv S Lmax) := by
  rw [bind_map_left, bind_map_left]
  have hA : CloseF (uniformAvoiding l₂ >>= fun y ↦ f₂ (g y)) (uniformAvoiding l₂ >>= fun y ↦ f₁ (g y))
      (Vout.length * cInv S Lmax + ε) := by
    refine (CloseF.bind_left (uniformAvoiding l₂) (fun y ↦ if y ∈ l₁ then 1 else ε) fun y ↦ ?_).mono ?_
    · split_ifs with hy
      · exact CloseF.of_one_le le_rfl
      · exact h y hy
    · calc ∑' y, Pr{let z ← uniformAvoiding l₂}[z = y] * (if y ∈ l₁ then 1 else ε)
          ≤ ∑' y, ((if y ∉ l₁ then 0 else Pr{let z ← uniformAvoiding l₂}[z = y]) +
              Pr{let z ← uniformAvoiding l₂}[z = y] * ε) := ENNReal.tsum_le_tsum fun y ↦ by
            by_cases hy : y ∈ l₁
            · simp [hy]
            · simp [hy]
        _ ≤ Vout.length * cInv S Lmax + ε := by
            rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
            gcongr
            exact hit_le hl₂ hL hex
  exact (hA.trans (CloseF.bind_right (closeUA hsub hex hl₁ hl₂ hL).2 _)).mono (le_of_eq (by ring))

end Generic

/-! ## The two runs -/

/-- The per-call error: `|V| / (|state| − Lmax)`. -/
abbrev δ (V : PE) (Lmax : ℕ) : ℝ≥0∞ := V.length * cInv KeccakState Lmax

theorem fl_none {S : Type} [DecidableEq S] {l : List (S × S)} {x : S} (h : forwardLookup l x = none) :
    ∀ e ∈ l, e.1 ≠ x := by
  induction l with
  | nil => simp
  | cons e l ih =>
    obtain ⟨a, b⟩ := e
    simp only [forwardLookup] at h
    split_ifs at h with hax
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact hax
    · exact ih h e he

theorem il_none {S : Type} [DecidableEq S] {l : List (S × S)} {y : S} (h : inverseLookup l y = none) :
    ∀ e ∈ l, e.2 ≠ y := by
  induction l with
  | nil => simp
  | cons e l ih =>
    obtain ⟨a, b⟩ := e
    simp only [inverseLookup] at h
    split_ifs at h with hby
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact hby
    · exact ih h e he

theorem err_step {Q : ℕ} (hQ : 1 ≤ Q) (V : PE) (Lmax : ℕ) :
    ((Q - 1 : ℕ) : ℝ≥0∞) * δ V Lmax + V.length * cInv KeccakState Lmax = Q * δ V Lmax ∧
      2 * ((Q - 1 : ℕ) : ℝ≥0∞) * δ V Lmax + 2 * V.length * cInv KeccakState Lmax = 2 * Q * δ V Lmax := by
  have h : ((Q - 1 : ℕ) : ℝ≥0∞) + 1 = Q := by exact_mod_cast Nat.sub_add_cancel hQ
  constructor
  · rw [← h]; ring
  · rw [← h]; ring

set_option maxHeartbeats 4000000 in
/-- **The two runs are close**: the simulator's oracle with `V` programmed in front of `W`, and the private lookup
of `V` in front of the simulator's oracle with `W`, on the edges alone. -/
theorem close_both (V W : PE) {Lmax : ℕ} (hL : Lmax < Fintype.card KeccakState) {α : Type}
    (oa : OracleComp RandomPermutationOracles α) :
    ∀ (Q : ℕ), QueryCostAtMost oa permutationCallCost Q → ∀ E : PE, NoConf V W E →
      E.length + V.length + W.length + Q ≤ Lmax →
      CloseF ((simulateQ (progE (V ++ W)) oa).run E) ((simulateQ (privE V W) oa).run E) (Q * δ V Lmax) ∧
        CloseF ((simulateQ (privE V W) oa).run E) ((simulateQ (progE (V ++ W)) oa).run E)
          (2 * Q * δ V Lmax) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro Q _ E _ _
    simp only [simulateQ_pure, StateT.run_pure]
    exact ⟨(CloseF.refl _).mono bot_le, (CloseF.refl _).mono bot_le⟩
  | query_bind t k ih =>
    intro Q hQ E hNC hlen
    rw [isWeightBound_query_bind_iff] at hQ
    rw [run_qb, run_qb]
    rcases t with n | (x | y)
    · have hQ' : ∀ u, QueryCostAtMost (k u) permutationCallCost Q := fun u ↦ by
        simpa [permutationCallCost] using hQ.2 u
      have e₁ : (progE (V ++ W) (.inl n)).run E =
          (fun u ↦ (u, E)) <$> (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) := rfl
      have e₂ : (privE V W (.inl n)).run E =
          (fun u ↦ (u, E)) <$> (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) := rfl
      rw [e₁, e₂, bind_map_left, bind_map_left]
      exact ⟨bind_left_const _ fun u ↦ (ih u Q (hQ' u) E hNC hlen).1,
        bind_left_const _ fun u ↦ (ih u Q (hQ' u) E hNC hlen).2⟩
    · have hQ1 : 1 ≤ Q := by simpa [permutationCallCost] using hQ.1
      have hQ' : ∀ u, QueryCostAtMost (k u) permutationCallCost (Q - 1) := fun u ↦ by
        simpa [permutationCallCost] using hQ.2 u
      rcases hfx : forwardLookup (E ++ (V ++ W)) x with _ | y
      · have h3 := hfx
        rw [forwardLookup_append, forwardLookup_append] at h3
        have hE : forwardLookup E x = none := by cases h : forwardLookup E x <;> simp_all
        have hV : forwardLookup V x = none := by cases h : forwardLookup V x <;> simp_all
        have hW : forwardLookup W x = none := by cases h : forwardLookup W x <;> simp_all
        have hEW : forwardLookup (E ++ W) x = none := by rw [forwardLookup_append, hE, hW]; rfl
        have e₁ : (progE (V ++ W) (.inr (.forward x))).run E =
            (fun z ↦ (z, (x, z) :: E)) <$> uniformAvoiding ((E ++ (V ++ W)).map Prod.snd) :=
          permWith_fwd_none hfx
        have e₂ : (privE V W (.inr (.forward x))).run E =
            (fun z ↦ (z, (x, z) :: E)) <$> uniformAvoiding ((E ++ W).map Prod.snd) := by
          simp only [privE, hV]
          exact permWith_fwd_none hEW
        rw [e₁, e₂]
        have hsub : ∀ z ∈ (E ++ W).map Prod.snd, z ∈ (E ++ (V ++ W)).map Prod.snd := by
          intro z hz
          simp only [List.map_append, List.mem_append] at hz ⊢
          rcases hz with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        have hex : ∀ z ∈ (E ++ (V ++ W)).map Prod.snd, z ∉ (E ++ W).map Prod.snd → z ∈ V.map Prod.snd := by
          intro z hz hz'
          simp only [List.map_append, List.mem_append, not_or] at hz hz' ⊢
          rcases hz with h | h | h
          · exact absurd h hz'.1
          · exact h
          · exact absurd h hz'.2
        have hl₁ : ((E ++ (V ++ W)).map Prod.snd).length ≤ Lmax := by
          simp only [List.length_map, List.length_append]; omega
        have hl₂ : ((E ++ W).map Prod.snd).length ≤ Lmax := by
          simp only [List.length_map, List.length_append]; omega
        have hnc : ∀ z, z ∉ (E ++ (V ++ W)).map Prod.snd → NoConf V W ((x, z) :: E) := by
          intro z hz e he e' he' hshare
          simp only [List.cons_append, List.mem_cons] at he'
          rcases he' with rfl | he'
          · rcases hshare with h1 | h2
            · exact absurd h1 (fl_none hV e he)
            · refine absurd ?_ hz
              simp only [List.map_append, List.mem_append, List.mem_map]
              exact Or.inr (Or.inl ⟨e, he, h2⟩)
          · exact hNC e he e' he' hshare
        have hlen' : ∀ z, ((x, z) :: E).length + V.length + W.length + (Q - 1) ≤ Lmax := by
          intro z; simp only [List.length_cons]; omega
        have hVl : (V.map Prod.snd).length = V.length := List.length_map _
        constructor
        · refine (close_fresh (Vout := V.map Prod.snd) hsub hex hl₁ hl₂ hL (fun z ↦ (z, (x, z) :: E))
            (fun p ↦ (simulateQ (progE (V ++ W)) (k p.1)).run p.2)
            (fun p ↦ (simulateQ (privE V W) (k p.1)).run p.2) ((Q - 1 : ℕ) * δ V Lmax)
            fun z hz ↦ (ih z (Q - 1) (hQ' z) _ (hnc z hz) (hlen' z)).1).mono (le_of_eq ?_)
          rw [hVl]; exact (err_step hQ1 V Lmax).1
        · refine (close_fresh' (Vout := V.map Prod.snd) hsub hex hl₁ hl₂ hL (fun z ↦ (z, (x, z) :: E))
            (fun p ↦ (simulateQ (progE (V ++ W)) (k p.1)).run p.2)
            (fun p ↦ (simulateQ (privE V W) (k p.1)).run p.2) (2 * (Q - 1 : ℕ) * δ V Lmax)
            fun z hz ↦ (ih z (Q - 1) (hQ' z) _ (hnc z hz) (hlen' z)).2).mono (le_of_eq ?_)
          rw [hVl]; exact (err_step hQ1 V Lmax).2
      · obtain ⟨e₁, e₂⟩ := fwd_some hNC hfx
        rw [e₁, e₂, pure_bind, pure_bind]
        have h := ih y (Q - 1) (hQ' y) E hNC (by omega)
        refine ⟨h.1.mono ?_, h.2.mono ?_⟩
        · gcongr; omega
        · gcongr; omega
    · have hQ1 : 1 ≤ Q := by simpa [permutationCallCost] using hQ.1
      have hQ' : ∀ u, QueryCostAtMost (k u) permutationCallCost (Q - 1) := fun u ↦ by
        simpa [permutationCallCost] using hQ.2 u
      rcases hfy : inverseLookup (E ++ (V ++ W)) y with _ | x
      · have h3 := hfy
        rw [inverseLookup_append, inverseLookup_append] at h3
        have hE : inverseLookup E y = none := by cases h : inverseLookup E y <;> simp_all
        have hV : inverseLookup V y = none := by cases h : inverseLookup V y <;> simp_all
        have hW : inverseLookup W y = none := by cases h : inverseLookup W y <;> simp_all
        have hEW : inverseLookup (E ++ W) y = none := by rw [inverseLookup_append, hE, hW]; rfl
        have e₁ : (progE (V ++ W) (.inr (.inverse y))).run E =
            (fun z ↦ (z, (z, y) :: E)) <$> uniformAvoiding ((E ++ (V ++ W)).map Prod.fst) :=
          permWith_inv_none hfy
        have e₂ : (privE V W (.inr (.inverse y))).run E =
            (fun z ↦ (z, (z, y) :: E)) <$> uniformAvoiding ((E ++ W).map Prod.fst) := by
          simp only [privE, hV]
          exact permWith_inv_none hEW
        rw [e₁, e₂]
        have hsub : ∀ z ∈ (E ++ W).map Prod.fst, z ∈ (E ++ (V ++ W)).map Prod.fst := by
          intro z hz
          simp only [List.map_append, List.mem_append] at hz ⊢
          rcases hz with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        have hex : ∀ z ∈ (E ++ (V ++ W)).map Prod.fst, z ∉ (E ++ W).map Prod.fst → z ∈ V.map Prod.fst := by
          intro z hz hz'
          simp only [List.map_append, List.mem_append, not_or] at hz hz' ⊢
          rcases hz with h | h | h
          · exact absurd h hz'.1
          · exact h
          · exact absurd h hz'.2
        have hl₁ : ((E ++ (V ++ W)).map Prod.fst).length ≤ Lmax := by
          simp only [List.length_map, List.length_append]; omega
        have hl₂ : ((E ++ W).map Prod.fst).length ≤ Lmax := by
          simp only [List.length_map, List.length_append]; omega
        have hnc : ∀ z, z ∉ (E ++ (V ++ W)).map Prod.fst → NoConf V W ((z, y) :: E) := by
          intro z hz e he e' he' hshare
          simp only [List.cons_append, List.mem_cons] at he'
          rcases he' with rfl | he'
          · rcases hshare with h1 | h2
            · refine absurd ?_ hz
              simp only [List.map_append, List.mem_append, List.mem_map]
              exact Or.inr (Or.inl ⟨e, he, h1⟩)
            · exact absurd h2 (il_none hV e he)
          · exact hNC e he e' he' hshare
        have hlen' : ∀ z, ((z, y) :: E).length + V.length + W.length + (Q - 1) ≤ Lmax := by
          intro z; simp only [List.length_cons]; omega
        have hVl : (V.map Prod.fst).length = V.length := List.length_map _
        constructor
        · refine (close_fresh (Vout := V.map Prod.fst) hsub hex hl₁ hl₂ hL (fun z ↦ (z, (z, y) :: E))
            (fun p ↦ (simulateQ (progE (V ++ W)) (k p.1)).run p.2)
            (fun p ↦ (simulateQ (privE V W) (k p.1)).run p.2) ((Q - 1 : ℕ) * δ V Lmax)
            fun z hz ↦ (ih z (Q - 1) (hQ' z) _ (hnc z hz) (hlen' z)).1).mono (le_of_eq ?_)
          rw [hVl]; exact (err_step hQ1 V Lmax).1
        · refine (close_fresh' (Vout := V.map Prod.fst) hsub hex hl₁ hl₂ hL (fun z ↦ (z, (z, y) :: E))
            (fun p ↦ (simulateQ (progE (V ++ W)) (k p.1)).run p.2)
            (fun p ↦ (simulateQ (privE V W) (k p.1)).run p.2) (2 * (Q - 1 : ℕ) * δ V Lmax)
            fun z hz ↦ (ih z (Q - 1) (hQ' z) _ (hnc z hz) (hlen' z)).2).mono (le_of_eq ?_)
          rw [hVl]; exact (err_step hQ1 V Lmax).2
      · obtain ⟨e₁, e₂⟩ := inv_some hNC hfy
        rw [e₁, e₂, pure_bind, pure_bind]
        have h := ih x (Q - 1) (hQ' x) E hNC (by omega)
        refine ⟨h.1.mono ?_, h.2.mono ?_⟩
        · gcongr; omega
        · gcongr; omega

/-! ## Programming is a private lookup -/

/-- **Programming `V` in front of `W` is within `Q δ` of keeping `V` private** (output and the permutation's edges,
every `[0, 1]`-valued observation). -/
theorem close_prog_emulate (V W : PE) {Lmax : ℕ} (hL : Lmax < Fintype.card KeccakState) {α : Type}
    (oa : OracleComp RandomPermutationOracles α) {Q : ℕ} (hQ : QueryCostAtMost oa permutationCallCost Q)
    (E : PE) (hNC : NoConf V W E) (hlen : E.length + V.length + W.length + Q ≤ Lmax) :
    CloseF ((fun z ↦ (z.1, z.2.1)) <$> (simulateQ progImpl oa).run (E, V ++ W))
      ((fun z ↦ (z.1, z.2.1)) <$> (simulateQ progImpl (simulateQ (emulate V) oa)).run (E, W)) (Q * δ V Lmax) := by
  rw [run_progImpl, run_emulate, Functor.map_map, Functor.map_map]
  simpa using (close_both V W hL oa Q hQ E hNC hlen).1

/-- **Keeping `V` private is within `2 Q δ` of programming it in front of `W`.** -/
theorem close_emulate_prog (V W : PE) {Lmax : ℕ} (hL : Lmax < Fintype.card KeccakState) {α : Type}
    (oa : OracleComp RandomPermutationOracles α) {Q : ℕ} (hQ : QueryCostAtMost oa permutationCallCost Q)
    (E : PE) (hNC : NoConf V W E) (hlen : E.length + V.length + W.length + Q ≤ Lmax) :
    CloseF ((fun z ↦ (z.1, z.2.1)) <$> (simulateQ progImpl (simulateQ (emulate V) oa)).run (E, W))
      ((fun z ↦ (z.1, z.2.1)) <$> (simulateQ progImpl oa).run (E, V ++ W)) (2 * Q * δ V Lmax) := by
  rw [run_emulate, run_progImpl, Functor.map_map, Functor.map_map]
  simpa using (close_both V W hL oa Q hQ E hNC hlen).2

end

/-- info: 'V5zCore.PlainZkTable.Emulate.close_prog_emulate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms close_prog_emulate

/-- info: 'V5zCore.PlainZkTable.Emulate.close_emulate_prog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms close_emulate_prog

end V5zCore.PlainZkTable.Emulate
