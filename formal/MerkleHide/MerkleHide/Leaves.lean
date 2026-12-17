-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-H). The lazily sampled permutation is leanerVM's (`mumbai`, 6175f1a0,
-- MIT OR Apache-2.0: `Statement/RandomPermutation.lean`); the probability laws are VCVio's.
import MerkleHide.Defs

/-!
# The leaves' commitment is close to fresh answers

* **The projection** (`run_worldImpl_proj`): a run against the permutation with fixed edges `W` behind its own, from
  the edges `E`, is the run against the plain lazy permutation from `E ++ W`, its edges mapped by `· ++ W`.
* **The leaves hashed by `π` are close to fresh answers** (`leaves_close`): the run of `leaves` against the lazily
  sampled permutation, from the edges `E₀`, is within `leafErr` of drawing every chain's answers uniformly, the
  digests theirs and every chain recorded as edges. `leafErr` counts the leaves whose first input is already an
  input of `E₀` or another leaf's before it (a collision of first blocks, which the hiding argument excludes by the
  leaves' masks), plus `2 M (|E₀| + M) / |S|`, `M = N (L + 1)` the permutation calls. The route: each forward call is
  close to a fresh uniform answer recorded as an edge (`close_step`, cost `1[x already an input] + |E| / |S|`;
  `close_simulateQ`), the run with fresh answers is the uniform draw in closed form (`run_freshLeaves`), and the
  costs expected along it are bounded (`expCost_leaves`): a chain's later inputs are `next` of fresh answers,
  injective, so they hit a given set of states with probability at most its size over `|S|`.
* **The experiments** (`real_close_ideal`): the real experiment is within the expected `leafErr` of the ideal one.
-/

open OracleComp OracleSpec Common
open scoped ENNReal

namespace MerkleHide

open PcsQuotient.EndToEnd (CloseF)

variable {S Ω DS DQ DA Row Dg : Type} {N L : ℕ}

/-! ### Closeness and equality in distribution -/

theorem CloseF.congr_right {γ : Type} {X Y Y' : ProbComp γ} {ε : ℝ≥0∞} (h : CloseF X Y ε) (hY : Y =ᵈ Y') :
    CloseF X Y' ε := fun g hg ↦ by
  refine (h g hg).trans_eq ?_
  congr 1
  exact tsum_congr fun a ↦ congrArg (· * g a) (hY (· = a))

theorem CloseF.congr_left {γ : Type} {X X' Y : ProbComp γ} {ε : ℝ≥0∞} (h : CloseF X Y ε) (hX : X =ᵈ X') :
    CloseF X' Y ε := fun g hg ↦ by
  refine le_trans (le_of_eq ?_) (h g hg)
  exact tsum_congr fun a ↦ congrArg (· * g a) (hX (· = a)).symm

theorem tsum_congr_evalDistEq {γ : Type} {X Y : ProbComp γ} (h : X =ᵈ Y) (f : γ → ℝ≥0∞) :
    ∑' a, Pr{let y ← X}[y = a] * f a = ∑' a, Pr{let y ← Y}[y = a] * f a :=
  tsum_congr fun a ↦ congrArg (· * f a) (h (· = a))

/-! ### The projection: fixed edges moved into the state -/

section Projection

variable [DecidableEq S] [Fintype S] [SampleableType S]

/-- **A simulation projected step by step is projected.** -/
theorem map_run_simulateQ_eq {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ₁ σ₂ α : Type}
    (impl₁ : QueryImpl spec (StateT σ₁ ProbComp)) (impl₂ : QueryImpl spec (StateT σ₂ ProbComp))
    (f : σ₁ → σ₂) (h : ∀ t s, (fun p ↦ (p.1, f p.2)) <$> (impl₁ t).run s = (impl₂ t).run (f s))
    (oa : OracleComp spec α) (s : σ₁) :
    (fun p ↦ (p.1, f p.2)) <$> (simulateQ impl₁ oa).run s = (simulateQ impl₂ oa).run (f s) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t k ih =>
    rw [run_query_bind, run_query_bind, map_bind, ← h, bind_map_left]
    exact bind_congr fun p ↦ ih p.1 p.2

/-- One step of the game's oracles: the fixed edges `W` behind the permutation's own are the same as `W`
appended to them. -/
theorem worldImpl_proj (D : DataOracle Ω DS DQ DA N) (ω : Ω) (W : PermutationEdges S)
    (t : (ℕ ⊕ PermutationQuery S) ⊕ DQ) (s : PermutationEdges S × DS) :
    (fun p ↦ (p.1, (p.2.1 ++ W, p.2.2))) <$> (worldImpl D ω (fun _ ↦ W) t).run s =
      (worldImpl D ω (fun _ ↦ []) t).run (s.1 ++ W, s.2) := by
  rcases t with (n | (x | y)) | d
  · simp [worldImpl]
  · simp only [worldImpl, permWith, StateT.run_mk, List.append_nil]
    cases forwardLookup (s.1 ++ W) x <;> simp [Functor.map_map]
  · simp only [worldImpl, permWith, StateT.run_mk, List.append_nil]
    cases inverseLookup (s.1 ++ W) y <;> simp [Functor.map_map]
  · simp [worldImpl]

/-- **The projection.** The run against the permutation with the fixed edges `W` behind its own, from `E`, its
edges mapped by `· ++ W`, is the run against the plain lazy permutation from `E ++ W`. -/
theorem run_worldImpl_proj {α : Type} (D : DataOracle Ω DS DQ DA N) (ω : Ω) (W E : PermutationEdges S)
    (G : OracleComp (GSpec S DQ DA) α) (ds : DS) :
    (fun p ↦ (p.1, (p.2.1 ++ W, p.2.2))) <$> (simulateQ (worldImpl D ω fun _ ↦ W) G).run (E, ds) =
      (simulateQ (worldImpl D ω fun _ ↦ []) G).run (E ++ W, ds) :=
  map_run_simulateQ_eq _ _ (fun s ↦ (s.1 ++ W, s.2)) (worldImpl_proj D ω W) G (E, ds)

/-- The projection, outputs only. -/
theorem run'_worldImpl_proj {α : Type} (D : DataOracle Ω DS DQ DA N) (ω : Ω) (W E : PermutationEdges S)
    (G : OracleComp (GSpec S DQ DA) α) (ds : DS) :
    (simulateQ (worldImpl D ω fun _ ↦ W) G).run' (E, ds) =
      (simulateQ (worldImpl D ω fun _ ↦ []) G).run' (E ++ W, ds) := by
  rw [StateT.run'_eq, StateT.run'_eq, ← run_worldImpl_proj, Functor.map_map]

end Projection

/-! ### Fresh answers -/

section Fresh

variable [DecidableEq S] [Fintype S] [SampleableType S]

/-- **The game's oracles with fresh forward answers**: a forward call of `π` answers a uniform state and records
the edge, the edges not looked at; the rest as in the game (`worldImpl`, no fixed edges). -/
noncomputable def freshImpl (D : DataOracle Ω DS DQ DA N) (ω : Ω) :
    QueryImpl (GSpec S DQ DA) (StateT (PermutationEdges S × DS) ProbComp)
  | .inl (.inl n) => worldImpl D ω (fun _ ↦ []) (.inl (.inl n))
  | .inl (.inr (.forward x)) => StateT.mk fun s ↦ (fun y ↦ (y, ((x, y) :: s.1, s.2))) <$> ($ᵗ S : ProbComp S)
  | .inl (.inr (.inverse y)) => worldImpl D ω (fun _ ↦ []) (.inl (.inr (.inverse y)))
  | .inr d => worldImpl D ω (fun _ ↦ []) (.inr d)

/-- **The local cost of a step**: a forward call of `π` at `x` costs `1` if `x` is already an input, plus the
fraction of states already used as answers; other steps cost nothing. -/
noncomputable def freshCost : (ℕ ⊕ PermutationQuery S) ⊕ DQ → PermutationEdges S × DS → ℝ≥0∞
  | .inl (.inr (.forward x)), s =>
      (if x ∈ s.1.map Prod.fst then 1 else 0) + s.1.length * (Fintype.card S : ℝ≥0∞)⁻¹
  | _, _ => 0

theorem freshImpl_fwd_run (D : DataOracle Ω DS DQ DA N) (ω : Ω) (x : S) (s : PermutationEdges S × DS) :
    (freshImpl D ω (.inl (.inr (.forward x)))).run s =
      (fun y ↦ (y, ((x, y) :: s.1, s.2))) <$> ($ᵗ S : ProbComp S) := rfl

omit [Fintype S] [SampleableType S] in
theorem forwardLookup_eq_none_iff (E : PermutationEdges S) (x : S) :
    forwardLookup E x = none ↔ x ∉ E.map Prod.fst := by
  induction E with
  | nil => simp [forwardLookup]
  | cons e E ih =>
    obtain ⟨a, b⟩ := e
    by_cases h : a = x
    · subst h; simp [forwardLookup]
    · simp [forwardLookup, h, ih, Ne.symm h]

/-- **An injective image of a uniform state** lies in a list with probability at most its length over `|S|`. -/
theorem prEvent_uniform_inj_mem {f : S → S} (hf : Function.Injective f) (l : List S) :
    Pr{let a ← ($ᵗ S : ProbComp S)}[f a ∈ l] ≤ l.length * (Fintype.card S : ℝ≥0∞)⁻¹ := by
  classical
  rw [SampleableType.prEvent_uniformSample, div_eq_mul_inv]
  gcongr
  have : (Finset.univ.filter fun a ↦ f a ∈ l).card ≤ l.toFinset.card :=
    Finset.card_le_card_of_injOn f (fun a ha ↦ by simpa using ha) hf.injOn
  exact_mod_cast this.trans (List.toFinset_card_le l)

/-- **A fresh lazy answer is close to a uniform one.** -/
theorem close_uniformAvoiding (l : List S) :
    CloseF (uniformAvoiding l) ($ᵗ S) (l.length * (Fintype.card S : ℝ≥0∞)⁻¹) := by
  classical
  refine CloseF.of_dom (fun y ↦ y ∉ l) (fun y hy ↦ PcsQuotient.EndToEnd.uniform_le_uniformAvoiding l y hy) ?_
  calc ∑' y, (if y ∉ l then 0 else Pr{let z ← ($ᵗ S : ProbComp S)}[z = y])
      = Pr{let z ← ($ᵗ S : ProbComp S)}[z ∈ l] := by
        rw [prEvent_eq_tsum_ite]
        refine tsum_congr fun y ↦ ?_
        by_cases h : y ∈ l <;> simp [h]
    _ ≤ _ := prEvent_uniform_inj_mem Function.injective_id l

theorem CloseF.map {γ δ : Type} {X Y : ProbComp γ} {ε : ℝ≥0∞} (h : CloseF X Y ε) (f : γ → δ) :
    CloseF (f <$> X) (f <$> Y) ε := by
  simpa only [map_eq_bind_pure_comp] using h.bind_right (pure ∘ f)

/-- **Each step of the game is close to its fresh version.** -/
theorem close_step (D : DataOracle Ω DS DQ DA N) (ω : Ω) (t : (ℕ ⊕ PermutationQuery S) ⊕ DQ)
    (s : PermutationEdges S × DS) :
    CloseF ((worldImpl D ω (fun _ ↦ []) t).run s) ((freshImpl D ω t).run s) (freshCost t s) := by
  rcases t with (n | (x | y)) | d
  · exact CloseF.refl _
  · cases hx : forwardLookup s.1 x with
    | some y =>
      refine CloseF.of_one_le ?_
      have : x ∈ s.1.map Prod.fst := by
        by_contra h
        rw [← forwardLookup_eq_none_iff] at h
        rw [h] at hx
        cases hx
      simp only [freshCost, this, ite_true]
      exact le_self_add
    | none =>
      have hR : (worldImpl D ω (fun _ ↦ []) (.inl (.inr (.forward x)))).run s =
          (fun y ↦ (y, ((x, y) :: s.1, s.2))) <$> uniformAvoiding (s.1.map Prod.snd) := by
        simp only [worldImpl, permWith, StateT.run_mk, List.append_nil, hx]
        simp [Functor.map_map]
      rw [hR, freshImpl_fwd_run]
      refine (CloseF.map (close_uniformAvoiding _) _).mono ?_
      simp only [freshCost, List.length_map]
      exact le_add_self
  · exact CloseF.refl _
  · exact CloseF.refl _

end Fresh

/-! ### Uniform functions -/

section Uniform

/-- **A uniform function, one value redrawn, is uniform.** -/
theorem update_uniform {ι X : Type} [DecidableEq ι] [SampleableType X] [SampleableType (ι → X)] (i : ι) :
    (do let a ← ($ᵗ X : ProbComp X); let g ← ($ᵗ (ι → X) : ProbComp (ι → X)); pure (Function.update g i a)) =ᵈ
      ($ᵗ (ι → X) : ProbComp (ι → X)) := by
  intro p
  have hbij : Function.Bijective
      (Function.uncurry fun (a : X) (g : ι → X) ↦ (Function.update g i a, g i)) := by
    refine ⟨fun ⟨a, g⟩ ⟨a', g'⟩ h ↦ ?_, fun ⟨f, b⟩ ↦ ⟨(f i, Function.update f i b), ?_⟩⟩
    · simp only [Function.uncurry_apply_pair, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have ha : a = a' := by simpa using congrFun h1 i
      subst ha
      refine Prod.ext rfl (funext fun j ↦ ?_)
      by_cases hj : j = i
      · subst hj; exact h2
      · simpa [hj] using congrFun h1 j
    · simp
  have := SampleableType.prEvent_uniformSample_pair_of_bijective hbij (fun z ↦ p z.1)
  rw [SampleableType.prEvent_uniformSample_fst] at this
  simpa only [prEvent_norm] using this

/-- **A uniform function's value** at a point is uniform. -/
theorem prEvent_uniform_apply {ι X : Type} [DecidableEq ι] [SampleableType X] [SampleableType (ι → X)] (i : ι)
    (q : X → Prop) :
    Pr{let f ← ($ᵗ (ι → X) : ProbComp (ι → X))}[q (f i)] = Pr{let a ← ($ᵗ X : ProbComp X)}[q a] := by
  rw [← (update_uniform i) (fun f ↦ q (f i))]
  simp only [prEvent_norm, Function.update_self]
  have := (SampleableType.prEvent_uniformSample_prod (fun z : X × (ι → X) ↦ q z.1)).symm.trans
    (SampleableType.prEvent_uniformSample_fst (β := ι → X) q)
  simpa only [prEvent_norm] using this

/-- **A uniform tuple is its first value and the rest, drawn uniformly.** -/
theorem cons_uniform {X : Type} [SampleableType X] (n : ℕ) :
    (do let a ← ($ᵗ X : ProbComp X); let g ← ($ᵗ (Fin n → X) : ProbComp (Fin n → X))
        pure (Fin.cons a g : Fin (n + 1) → X)) =ᵈ ($ᵗ (Fin (n + 1) → X) : ProbComp (Fin (n + 1) → X)) := by
  intro p
  have hbij : Function.Bijective
      (Function.uncurry fun (a : X) (g : Fin n → X) ↦ (Fin.cons a g : Fin (n + 1) → X)) :=
    (Fin.consEquiv fun _ : Fin (n + 1) ↦ X).bijective
  have := SampleableType.prEvent_uniformSample_pair_of_bijective hbij p
  simpa only [prEvent_norm] using this

end Uniform

/-! ### The run with fresh answers, in closed form -/

section ClosedForm

variable [DecidableEq S] [Fintype S] [SampleableType S]

/-- `chainHash` after its first call: `n` calls, the `k`-th at `nx k` of the previous answer. -/
def foldFwd (n : ℕ) (nx : Fin n → S → S) (y : S) : OracleComp (GSpec S DQ DA) S :=
  (List.finRange n).foldlM (fun y k ↦ fwd (nx k y)) y

/-- The edges `foldFwd` records with fresh answers `z`, after the answer `y`, the last first. -/
def foldEdges (n : ℕ) (nx : Fin n → S → S) (y : S) (z : Fin n → S) : PermutationEdges S :=
  (List.finRange n).reverse.map fun k ↦ (nx k ((Fin.cons y z : Fin (n + 1) → S) k.castSucc), z k)

omit [DecidableEq S] [Fintype S] [SampleableType S] in
theorem foldFwd_zero (nx : Fin 0 → S → S) (y : S) : foldFwd (DQ := DQ) (DA := DA) 0 nx y = pure y := by
  simp [foldFwd]

omit [DecidableEq S] [Fintype S] [SampleableType S] in
theorem foldFwd_succ (n : ℕ) (nx : Fin (n + 1) → S → S) (y : S) :
    foldFwd (DQ := DQ) (DA := DA) (n + 1) nx y = fwd (nx 0 y) >>= foldFwd n fun k ↦ nx k.succ := by
  simp only [foldFwd, List.finRange_succ, List.foldlM_cons, List.foldlM_map]
  rfl

omit [DecidableEq S] [Fintype S] [SampleableType S] in
theorem foldEdges_succ (n : ℕ) (nx : Fin (n + 1) → S → S) (y a : S) (z : Fin n → S) :
    foldEdges (n + 1) nx y (Fin.cons a z) = foldEdges n (fun k ↦ nx k.succ) a z ++ [(nx 0 y, a)] := by
  simp only [foldEdges, List.finRange_succ, List.reverse_cons, List.map_append, List.map_reverse, List.map_map,
    List.map_cons, List.map_nil]
  congr 2

/-- **`foldFwd` with fresh answers**: uniform answers `z`, recorded. -/
theorem run_foldFwd (D : DataOracle Ω DS DQ DA N) (ω : Ω) (n : ℕ) (nx : Fin n → S → S) (y : S)
    (E : PermutationEdges S) (d : DS) :
    (simulateQ (freshImpl D ω) (foldFwd n nx y)).run (E, d) =ᵈ
      (do let z ← ($ᵗ (Fin n → S) : ProbComp (Fin n → S))
          pure ((Fin.cons y z : Fin (n + 1) → S) (Fin.last n), (foldEdges n nx y z ++ E, d))) := by
  induction n generalizing y E with
  | zero =>
    rw [foldFwd_zero, simulateQ_pure, StateT.run_pure]
    have h : ∀ z : Fin 0 → S,
        ((Fin.cons y z : Fin 1 → S) (Fin.last 0), (foldEdges 0 nx y z ++ E, d)) = (y, (E, d)) := fun z ↦ by
      simp [foldEdges]
    simp only [h]
    exact (EvalDistEq.bind_const _ _).symm
  | succ n ih =>
    rw [foldFwd_succ, fwd, run_query_bind, freshImpl_fwd_run, bind_map_left]
    refine (EvalDistEq.bind_right _ fun a ↦ ih (fun k ↦ nx k.succ) a _).trans ?_
    refine EvalDistEq.symm ((EvalDistEq.bind_left (cons_uniform n).symm _).trans ?_)
    simp only [bind_assoc, pure_bind]
    refine EvalDistEq.bind_right _ fun a ↦ EvalDistEq.bind_right _ fun z ↦ ?_
    rw [foldEdges_succ, ← Fin.succ_last, Fin.cons_succ, List.append_assoc, List.singleton_append]

omit [DecidableEq S] [Fintype S] [SampleableType S] in
theorem edges_cons (c : Chain S Row Dg L) (r : Row) (a : S) (z : Fin L → S) :
    c.edges r (Fin.cons a z) = foldEdges L (fun k y ↦ c.next k y r) a z ++ [(c.start r, a)] := by
  simp only [Chain.edges, foldEdges, List.finRange_succ, List.reverse_cons, List.map_append, List.map_reverse,
    List.map_map, List.map_cons, List.map_nil]
  congr 2

/-- **A leaf hashed with fresh answers**: its chain's answers uniform, recorded. -/
theorem run_chainHash (D : DataOracle Ω DS DQ DA N) (ω : Ω) (c : Chain S Row Dg L) (r : Row)
    (E : PermutationEdges S) (d : DS) :
    (simulateQ (freshImpl D ω) (chainHash c r)).run (E, d) =ᵈ
      (do let y ← ($ᵗ (Fin (L + 1) → S) : ProbComp (Fin (L + 1) → S))
          pure (y (Fin.last L), (c.edges r y ++ E, d))) := by
  have hc : chainHash (DQ := DQ) (DA := DA) c r = fwd (c.start r) >>= foldFwd L fun k y ↦ c.next k y r := rfl
  rw [hc, fwd, run_query_bind, freshImpl_fwd_run, bind_map_left]
  refine (EvalDistEq.bind_right _ fun a ↦ run_foldFwd D ω L _ a _ d).trans ?_
  refine EvalDistEq.symm ((EvalDistEq.bind_left (cons_uniform L).symm _).trans ?_)
  simp only [bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun a ↦ EvalDistEq.bind_right _ fun z ↦ ?_
  rw [edges_cons, List.append_assoc, List.singleton_append]

/-- One leaf of `leaves`. -/
def leafStep [Inhabited Dg] (c : Chain S Row Dg L) (row : Fin N → Row) (acc : Fin N → Dg) (i : Fin N) :
    OracleComp (GSpec S DQ DA) (Fin N → Dg) := do
  let y ← chainHash c (row i)
  pure (Function.update acc i (c.out y))

omit [DecidableEq S] [Fintype S] [SampleableType S] in
theorem leaves_eq [Inhabited Dg] (c : Chain S Row Dg L) (row : Fin N → Row) :
    leaves (DQ := DQ) (DA := DA) c row = (List.finRange N).foldlM (leafStep c row) fun _ ↦ default := rfl

/-- The digests after the leaves of `l`, from `acc`. -/
def updAll (c : Chain S Row Dg L) (acc : Fin N → Dg) (l : List (Fin N)) (ys : Ys N L S) : Fin N → Dg :=
  l.foldl (fun acc i ↦ Function.update acc i (c.out (ys i (Fin.last L)))) acc

/-- The chains of the leaves of `l`, the last first. -/
def edgesL (c : Chain S Row Dg L) (row : Fin N → Row) (l : List (Fin N)) (ys : Ys N L S) : PermutationEdges S :=
  l.reverse.flatMap fun i ↦ c.edges (row i) (ys i)

omit [DecidableEq S] [Fintype S] [SampleableType S] in
theorem updAll_apply (c : Chain S Row Dg L) (acc : Fin N → Dg) (l : List (Fin N)) (ys : Ys N L S) (j : Fin N) :
    updAll c acc l ys j = if j ∈ l then c.out (ys j (Fin.last L)) else acc j := by
  induction l generalizing acc with
  | nil => simp [updAll]
  | cons i l ih =>
    simp only [updAll, List.foldl_cons] at ih ⊢
    rw [ih]
    by_cases hj : j ∈ l
    · simp [hj]
    · by_cases hji : j = i
      · subst hji; simp
      · simp [hj, hji]

omit [DecidableEq S] [Fintype S] [SampleableType S] in
theorem updAll_update (c : Chain S Row Dg L) (acc : Fin N → Dg) (l : List (Fin N)) (ys : Ys N L S) (i : Fin N)
    (y : Fin (L + 1) → S) (hi : i ∉ l) : updAll c acc l (Function.update ys i y) = updAll c acc l ys := by
  funext j
  rw [updAll_apply, updAll_apply]
  by_cases hj : j ∈ l
  · have : j ≠ i := fun h ↦ hi (h ▸ hj)
    simp [hj, this]
  · simp [hj]

omit [DecidableEq S] [Fintype S] [SampleableType S] in
theorem edgesL_cons (c : Chain S Row Dg L) (row : Fin N → Row) (i : Fin N) (l : List (Fin N)) (ys : Ys N L S) :
    edgesL c row (i :: l) ys = edgesL c row l ys ++ c.edges (row i) (ys i) := by
  simp [edgesL]

omit [DecidableEq S] [Fintype S] [SampleableType S] in
theorem edgesL_update (c : Chain S Row Dg L) (row : Fin N → Row) (l : List (Fin N)) (ys : Ys N L S) (i : Fin N)
    (y : Fin (L + 1) → S) (hi : i ∉ l) : edgesL c row l (Function.update ys i y) = edgesL c row l ys := by
  refine List.flatMap_congr fun j hj ↦ ?_
  have : j ≠ i := fun h ↦ hi (h ▸ List.mem_reverse.1 hj)
  simp [this]

/-- **The leaves of a list, hashed with fresh answers**: uniform answers, the digests theirs, the chains
recorded. -/
theorem run_leavesL [Inhabited Dg] (D : DataOracle Ω DS DQ DA N) (ω : Ω) (c : Chain S Row Dg L)
    (row : Fin N → Row) (l : List (Fin N)) (hl : l.Nodup) (acc : Fin N → Dg) (E : PermutationEdges S) (d : DS) :
    (simulateQ (freshImpl D ω) (l.foldlM (leafStep c row) acc)).run (E, d) =ᵈ
      (do let ys ← ($ᵗ (Ys N L S) : ProbComp (Ys N L S))
          pure (updAll c acc l ys, (edgesL c row l ys ++ E, d))) := by
  induction l generalizing acc E d with
  | nil =>
    rw [List.foldlM_nil, simulateQ_pure, StateT.run_pure]
    have h : ∀ ys : Ys N L S, (updAll c acc [] ys, (edgesL c row [] ys ++ E, d)) = (acc, (E, d)) := fun _ ↦ rfl
    simp only [h]
    exact (EvalDistEq.bind_const _ _).symm
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.1 hl
    simp only [List.foldlM_cons, leafStep, simulateQ_bind, StateT.run_bind, bind_assoc, pure_bind]
    refine (EvalDistEq.bind_right _ fun (p : S × PermutationEdges S × DS) ↦ ih hl _ p.2.1 p.2.2).trans ?_
    refine (EvalDistEq.bind_left (run_chainHash D ω c (row i) E d) _).trans ?_
    refine EvalDistEq.symm ((EvalDistEq.bind_left (update_uniform i).symm _).trans ?_)
    simp only [bind_assoc, pure_bind]
    refine EvalDistEq.bind_right _ fun y ↦ EvalDistEq.bind_right _ fun ys ↦ ?_
    simp only [updAll, List.foldl_cons, Function.update_self]
    rw [← updAll, ← updAll, updAll_update c _ l ys i y hi, edgesL_cons, edgesL_update c row l ys i y hi,
      Function.update_self, List.append_assoc]

/-- **The leaves hashed with fresh answers.** -/
theorem run_freshLeaves [Inhabited Dg] (D : DataOracle Ω DS DQ DA N) (ω : Ω) (c : Chain S Row Dg L)
    (row : Fin N → Row) (E₀ : PermutationEdges S) (d₀ : DS) :
    (simulateQ (freshImpl D ω) (leaves c row)).run (E₀, d₀) =ᵈ
      (do let ys ← ($ᵗ (Ys N L S) : ProbComp (Ys N L S))
          pure (c.digests ys, (c.chains row ys Finset.univ ++ E₀, d₀))) := by
  rw [leaves_eq]
  refine (run_leavesL D ω c row _ (List.nodup_finRange N) _ E₀ d₀).trans ?_
  have h1 : ∀ ys : Ys N L S, updAll c (fun _ ↦ default) (List.finRange N) ys = c.digests ys := fun ys ↦ by
    funext j; simp [updAll_apply, Chain.digests, List.mem_finRange]
  have h2 : ∀ ys : Ys N L S, edgesL c row (List.finRange N) ys = c.chains row ys Finset.univ := fun ys ↦ by
    simp [edgesL, Chain.chains]
  simp only [h1, h2]
  exact EvalDistEq.rfl

end ClosedForm

/-! ### The costs expected along the run with fresh answers -/

section Cost

variable [DecidableEq S] [Fintype S] [SampleableType S]

theorem expect_le_of_le {γ : Type} (X : ProbComp γ) {f : γ → ℝ≥0∞} {B : ℝ≥0∞} (h : ∀ a, f a ≤ B) :
    ∑' a, Pr{let y ← X}[y = a] * f a ≤ B :=
  calc ∑' a, Pr{let y ← X}[y = a] * f a ≤ ∑' a, Pr{let y ← X}[y = a] * B :=
        ENNReal.tsum_le_tsum fun a ↦ by gcongr; exact h a
    _ = B := by rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

theorem expect_const {γ : Type} (X : ProbComp γ) (B : ℝ≥0∞) : ∑' a, Pr{let y ← X}[y = a] * B = B := by
  rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

theorem expect_add {γ : Type} (X : ProbComp γ) (f g : γ → ℝ≥0∞) :
    ∑' a, Pr{let y ← X}[y = a] * (f a + g a) =
      ∑' a, Pr{let y ← X}[y = a] * f a + ∑' a, Pr{let y ← X}[y = a] * g a := by
  simp_rw [mul_add]
  exact ENNReal.tsum_add

theorem expect_ind {γ : Type} (X : ProbComp γ) (P : γ → Prop) [DecidablePred P] :
    ∑' a, Pr{let y ← X}[y = a] * (if P a then 1 else 0) = Pr{let y ← X}[P y] := by
  rw [prEvent_eq_tsum_ite]
  exact tsum_congr fun a ↦ by split_ifs <;> simp

/-- **The fold's expected cost**, after a fresh answer `y`: its first call is at `nx 0 y`, injective in `y`. -/
theorem expCost_foldFwd (D : DataOracle Ω DS DQ DA N) (ω : Ω) (n : ℕ) (nx : Fin n → S → S)
    (hnx : ∀ k, Function.Injective (nx k)) (x₀ : S) (E : PermutationEdges S) (d : DS) :
    ∑' y, Pr{let a ← ($ᵗ S : ProbComp S)}[a = y] *
        expCost (freshImpl D ω) freshCost (foldFwd n nx y) ((x₀, y) :: E, d) ≤
      ((2 * n * (E.length + 1 + n) : ℕ) : ℝ≥0∞) * (Fintype.card S : ℝ≥0∞)⁻¹ := by
  induction n generalizing x₀ E with
  | zero => simp [foldFwd_zero]
  | succ n ih =>
    have hstep : ∀ y, expCost (freshImpl D ω) freshCost (foldFwd (n + 1) nx y) ((x₀, y) :: E, d) =
        (if nx 0 y ∈ x₀ :: E.map Prod.fst then 1 else 0) +
          ((E.length + 1 : ℕ) : ℝ≥0∞) * (Fintype.card S : ℝ≥0∞)⁻¹ +
          ∑' a, Pr{let a' ← ($ᵗ S : ProbComp S)}[a' = a] *
            expCost (freshImpl D ω) freshCost (foldFwd n (fun k ↦ nx k.succ) a) ((nx 0 y, a) :: (x₀, y) :: E, d) := by
      intro y
      rw [foldFwd_succ, fwd, expCost_query_bind, freshImpl_fwd_run, tsum_prEvent_map_mul]
      rfl
    simp_rw [hstep]
    rw [expect_add, expect_add, expect_ind]
    calc _ ≤ ((E.length + 1 : ℕ) : ℝ≥0∞) * (Fintype.card S : ℝ≥0∞)⁻¹ +
          ((E.length + 1 : ℕ) : ℝ≥0∞) * (Fintype.card S : ℝ≥0∞)⁻¹ +
          ((2 * n * ((E.length + 1) + 1 + n) : ℕ) : ℝ≥0∞) * (Fintype.card S : ℝ≥0∞)⁻¹ := by
          gcongr
          · refine (prEvent_uniform_inj_mem (hnx 0) _).trans_eq ?_
            simp
          · exact expect_le_of_le _ fun _ ↦ le_rfl
          · exact expect_le_of_le _ fun y ↦ by simpa using ih (fun k ↦ nx k.succ) (fun k ↦ hnx k.succ) (nx 0 y) ((x₀, y) :: E)
      _ ≤ _ := by
          rw [← add_mul, ← add_mul]
          gcongr
          norm_cast
          nlinarith

/-- **A leaf's expected cost**: `1` if its first input is already an input, then `O(L (|E| + L) / |S|)`. -/
theorem expCost_chainHash (D : DataOracle Ω DS DQ DA N) (ω : Ω) (c : Chain S Row Dg L)
    (hnext : ∀ k r, Function.Injective fun y ↦ c.next k y r) (r : Row) (E : PermutationEdges S) (d : DS) :
    expCost (freshImpl D ω) freshCost (chainHash c r) (E, d) ≤
      (if c.start r ∈ E.map Prod.fst then 1 else 0) +
        ((2 * (L + 1) * (E.length + L + 1) : ℕ) : ℝ≥0∞) * (Fintype.card S : ℝ≥0∞)⁻¹ := by
  have hc : chainHash (DQ := DQ) (DA := DA) c r = fwd (c.start r) >>= foldFwd L fun k y ↦ c.next k y r := rfl
  rw [hc, fwd, expCost_query_bind, freshImpl_fwd_run, tsum_prEvent_map_mul]
  have h := expCost_foldFwd D ω L (fun k y ↦ c.next k y r) (fun k ↦ hnext k r) (c.start r) E d
  calc _ ≤ (if c.start r ∈ E.map Prod.fst then 1 else 0) +
        (E.length : ℝ≥0∞) * (Fintype.card S : ℝ≥0∞)⁻¹ +
        ((2 * L * (E.length + 1 + L) : ℕ) : ℝ≥0∞) * (Fintype.card S : ℝ≥0∞)⁻¹ := by
        simp only [freshCost]
        gcongr
    _ ≤ _ := by
        rw [add_assoc, ← add_mul]
        gcongr
        norm_cast
        nlinarith

/-- **The first-block collisions** of the leaves of `l`, among themselves and with the inputs `U`. -/
def collL (c : Chain S Row Dg L) (row : Fin N → Row) : List (Fin N) → List S → ℕ
  | [], _ => 0
  | i :: l, U => (if c.start (row i) ∈ U then 1 else 0) + collL c row l (c.start (row i) :: U)

omit [Fintype S] [SampleableType S] in
/-- More inputs, more collisions: each extra input `P` adds at most the leaves whose first input it is. -/
theorem collL_le (c : Chain S Row Dg L) (row : Fin N → Row) (P : S → Prop) [DecidablePred P] (l : List (Fin N))
    (U U' : List S) (hU : ∀ x ∈ U', x ∈ U ∨ P x) :
    (collL c row l U' : ℝ≥0∞) ≤
      collL c row l U + (l.map fun j ↦ if P (c.start (row j)) then (1 : ℝ≥0∞) else 0).sum := by
  induction l generalizing U U' with
  | nil => simp [collL]
  | cons i l ih =>
    have h := ih (c.start (row i) :: U) (c.start (row i) :: U') fun x hx ↦ by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Or.inl List.mem_cons_self
      · rcases hU x hx with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h
    have hi : (if c.start (row i) ∈ U' then (1 : ℝ≥0∞) else 0) ≤
        (if c.start (row i) ∈ U then 1 else 0) + if P (c.start (row i)) then 1 else 0 := by
      by_cases h' : c.start (row i) ∈ U'
      · rcases hU _ h' with h | h <;> simp [h, h']
      · simp [h']
    simp only [collL, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, List.map_cons, List.sum_cons]
    calc _ ≤ ((if c.start (row i) ∈ U then (1 : ℝ≥0∞) else 0) + if P (c.start (row i)) then 1 else 0) +
          ((collL c row l (c.start (row i) :: U) : ℝ≥0∞) +
            (l.map fun j ↦ if P (c.start (row j)) then (1 : ℝ≥0∞) else 0).sum) := add_le_add hi h
      _ = _ := by ring

omit [DecidableEq S] [Fintype S] [SampleableType S] in
theorem mem_inputs_edges (c : Chain S Row Dg L) (r : Row) (y : Fin (L + 1) → S) (E : PermutationEdges S) (x : S)
    (hx : x ∈ (c.edges r y ++ E).map Prod.fst) :
    x ∈ c.start r :: E.map Prod.fst ∨ ∃ k : Fin L, c.next k (y k.castSucc) r = x := by
  simp only [List.map_append, List.mem_append, Chain.edges, List.map_map, List.mem_map, List.mem_reverse,
    Function.comp_apply] at hx
  rcases hx with ⟨k, -, rfl⟩ | ⟨e, he, rfl⟩
  · cases k using Fin.cases with
    | zero => exact Or.inl (by simp [Chain.inp])
    | succ k => exact Or.inr ⟨k, by simp [Chain.inp]⟩
  · exact Or.inl (List.mem_cons_of_mem _ (List.mem_map_of_mem he))

/-- **A fresh chain's later inputs** hit the first inputs of the leaves of `l` with expected count at most
`|l| L / |S|`. -/
theorem expect_hits (c : Chain S Row Dg L) (hnext : ∀ k r, Function.Injective fun y ↦ c.next k y r)
    (row : Fin N → Row) (r : Row) (l : List (Fin N)) :
    ∑' y, Pr{let y' ← ($ᵗ (Fin (L + 1) → S) : ProbComp (Fin (L + 1) → S))}[y' = y] *
        (l.map fun j ↦ if (∃ k : Fin L, c.next k (y k.castSucc) r = c.start (row j)) then (1 : ℝ≥0∞) else 0).sum ≤
      l.length * (L * (Fintype.card S : ℝ≥0∞)⁻¹) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    rw [expect_add, expect_ind, add_mul, one_mul, add_comm (_ * _)]
    gcongr
    refine (prEvent_exists_le_card_mul (ε := (Fintype.card S : ℝ≥0∞)⁻¹) _ _ fun k ↦ ?_).trans_eq (by simp)
    rw [prEvent_uniform_apply (k.castSucc) fun a ↦ c.next k a r = c.start (row j)]
    simpa using prEvent_uniform_inj_mem (hnext k r) [c.start (row j)]

theorem expCost_leafStep [Inhabited Dg] (D : DataOracle Ω DS DQ DA N) (ω : Ω) (c : Chain S Row Dg L)
    (row : Fin N → Row) (acc : Fin N → Dg) (i : Fin N) (s : PermutationEdges S × DS) :
    expCost (freshImpl D ω) freshCost (leafStep c row acc i) s =
      expCost (freshImpl D ω) freshCost (chainHash c (row i)) s := by
  rw [leafStep, expCost_bind]
  simp

theorem tsum_run_leafStep [Inhabited Dg] (D : DataOracle Ω DS DQ DA N) (ω : Ω) (c : Chain S Row Dg L)
    (row : Fin N → Row) (acc : Fin N → Dg) (i : Fin N) (s : PermutationEdges S × DS)
    (f : PermutationEdges S × DS → ℝ≥0∞) :
    ∑' p, Pr{let y ← (simulateQ (freshImpl D ω) (leafStep c row acc i)).run s}[y = p] * f p.2 =
      ∑' p, Pr{let y ← (simulateQ (freshImpl D ω) (chainHash c (row i))).run s}[y = p] * f p.2 := by
  simp only [leafStep, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure]
  rw [tsum_prEvent_bind_mul]
  simp only [tsum_prEvent_pure_mul]

/-- **The leaves' expected cost**, for a list of leaves. -/
theorem expCost_leavesL [Inhabited Dg] (D : DataOracle Ω DS DQ DA N) (ω : Ω) (c : Chain S Row Dg L)
    (hnext : ∀ k r, Function.Injective fun y ↦ c.next k y r) (row : Fin N → Row) (l : List (Fin N))
    (acc : Fin N → Dg) (E : PermutationEdges S) (d : DS) :
    expCost (freshImpl D ω) freshCost (l.foldlM (leafStep c row) acc) (E, d) ≤
      (collL c row l (E.map Prod.fst) : ℝ≥0∞) +
        ((2 * l.length * (L + 1) * (E.length + l.length * (L + 1)) : ℕ) : ℝ≥0∞) * (Fintype.card S : ℝ≥0∞)⁻¹ := by
  induction l generalizing acc E d with
  | nil => simp [collL]
  | cons i l ih =>
    rw [List.foldlM_cons, expCost_bind, expCost_leafStep]
    set κ := (Fintype.card S : ℝ≥0∞)⁻¹
    set K : ℕ := 2 * l.length * (L + 1) * (E.length + (L + 1) + l.length * (L + 1)) with hK
    have h2 : ∑' p, Pr{let y ← (simulateQ (freshImpl D ω) (leafStep c row acc i)).run (E, d)}[y = p] *
          expCost (freshImpl D ω) freshCost (l.foldlM (leafStep c row) p.1) p.2 ≤
        (collL c row l (c.start (row i) :: E.map Prod.fst) : ℝ≥0∞) + l.length * (L * κ) + K * κ := by
      calc _ ≤ ∑' p, Pr{let y ← (simulateQ (freshImpl D ω) (leafStep c row acc i)).run (E, d)}[y = p] *
            ((collL c row l (p.2.1.map Prod.fst) : ℝ≥0∞) +
              ((2 * l.length * (L + 1) * (p.2.1.length + l.length * (L + 1)) : ℕ) : ℝ≥0∞) * κ) :=
            ENNReal.tsum_le_tsum fun p ↦ by gcongr; exact ih p.1 p.2.1 p.2.2
        _ = ∑' y, Pr{let y' ← ($ᵗ (Fin (L + 1) → S) : ProbComp (Fin (L + 1) → S))}[y' = y] *
            ((collL c row l ((c.edges (row i) y ++ E).map Prod.fst) : ℝ≥0∞) + K * κ) := by
            rw [tsum_run_leafStep (f := fun s ↦ (collL c row l (s.1.map Prod.fst) : ℝ≥0∞) +
              ((2 * l.length * (L + 1) * (s.1.length + l.length * (L + 1)) : ℕ) : ℝ≥0∞) * κ),
              tsum_congr_evalDistEq (run_chainHash D ω c (row i) E d), tsum_prEvent_bind_mul]
            refine tsum_congr fun y ↦ ?_
            rw [tsum_prEvent_pure_mul]
            have hlen : (c.edges (row i) y ++ E).length = E.length + (L + 1) := by
              simp [Chain.edges]
              omega
            simp only [hlen, hK]
        _ ≤ ∑' y, Pr{let y' ← ($ᵗ (Fin (L + 1) → S) : ProbComp (Fin (L + 1) → S))}[y' = y] *
            (((collL c row l (c.start (row i) :: E.map Prod.fst) : ℝ≥0∞) + K * κ) +
              (l.map fun j ↦ if (∃ k : Fin L, c.next k (y k.castSucc) (row i) = c.start (row j))
                then (1 : ℝ≥0∞) else 0).sum) := by
            refine ENNReal.tsum_le_tsum fun y ↦ mul_le_mul' le_rfl ?_
            have := collL_le c row (fun x ↦ ∃ k : Fin L, c.next k (y k.castSucc) (row i) = x) l
              (c.start (row i) :: E.map Prod.fst) ((c.edges (row i) y ++ E).map Prod.fst)
              (mem_inputs_edges c (row i) y E)
            calc _ ≤ (collL c row l (c.start (row i) :: E.map Prod.fst) : ℝ≥0∞) +
                  (l.map fun j ↦ if (∃ k : Fin L, c.next k (y k.castSucc) (row i) = c.start (row j))
                    then (1 : ℝ≥0∞) else 0).sum + K * κ := add_le_add this le_rfl
              _ = _ := by ring
        _ ≤ _ := by
            rw [expect_add, expect_const]
            calc _ ≤ ((collL c row l (c.start (row i) :: E.map Prod.fst) : ℝ≥0∞) + K * κ) +
                  l.length * (L * κ) := add_le_add le_rfl (expect_hits c hnext row (row i) l)
              _ = _ := by ring
    have hK' : ((2 * (L + 1) * (E.length + L + 1) : ℕ) : ℝ≥0∞) * κ + l.length * (L * κ) + K * κ ≤
        ((2 * (i :: l).length * (L + 1) * (E.length + (i :: l).length * (L + 1)) : ℕ) : ℝ≥0∞) * κ := by
      rw [← mul_assoc, ← add_mul, ← add_mul]
      gcongr
      norm_cast
      simp only [hK, List.length_cons]
      nlinarith [Nat.zero_le (l.length * L * L), Nat.zero_le (l.length * L), Nat.zero_le l.length]
    calc _ ≤ ((if c.start (row i) ∈ E.map Prod.fst then 1 else 0) +
          ((2 * (L + 1) * (E.length + L + 1) : ℕ) : ℝ≥0∞) * κ) +
          ((collL c row l (c.start (row i) :: E.map Prod.fst) : ℝ≥0∞) + l.length * (L * κ) + K * κ) :=
          add_le_add (expCost_chainHash D ω c hnext (row i) E d) h2
      _ = ((if c.start (row i) ∈ E.map Prod.fst then 1 else 0) +
            (collL c row l (c.start (row i) :: E.map Prod.fst) : ℝ≥0∞)) +
          (((2 * (L + 1) * (E.length + L + 1) : ℕ) : ℝ≥0∞) * κ + l.length * (L * κ) + K * κ) := by ring
      _ ≤ _ := by
          simp only [collL, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
          gcongr

omit [Fintype S] [SampleableType S] in
theorem collL_map_succ (c : Chain S Row Dg L) (row : Fin (N + 1) → Row) (l : List (Fin N)) (U : List S) :
    collL c row (l.map Fin.succ) U = collL c (row ∘ Fin.succ) l U := by
  induction l generalizing U with
  | nil => rfl
  | cons i l ih => simp [collL, ih]

omit [Fintype S] [SampleableType S] in
/-- **The first-block collisions of all leaves**: the leaves whose first input is an input of `U` or another
leaf's before it. -/
theorem collL_finRange (c : Chain S Row Dg L) (row : Fin N → Row) (U : List S) :
    collL c row (List.finRange N) U = (Finset.univ.filter fun i : Fin N ↦
      c.start (row i) ∈ U ∨ ∃ j < i, c.start (row j) = c.start (row i)).card := by
  induction N generalizing U with
  | zero => simp [collL]
  | succ N ih =>
    rw [List.finRange_succ, collL, collL_map_succ, ih, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hiff : (c.start ((row ∘ Fin.succ) i) ∈ c.start (row 0) :: U ∨
            ∃ j < i, c.start ((row ∘ Fin.succ) j) = c.start ((row ∘ Fin.succ) i)) ↔
          (c.start (row i.succ) ∈ U ∨ ∃ j < i.succ, c.start (row j) = c.start (row i.succ)) := by
        simp only [Function.comp_apply, List.mem_cons, Fin.exists_fin_succ, Fin.succ_pos, Fin.succ_lt_succ_iff,
          true_and, eq_comm (a := c.start (row 0))]
        tauto
      simp only [hiff]

/-- **The leaves' error**: the leaves whose first input is an input of `E₀` or another leaf's before it, plus
`2 M (|E₀| + M) / |S|`, `M = N (L + 1)` the permutation calls of `leaves`. -/
noncomputable def leafErr (c : Chain S Row Dg L) (row : Fin N → Row) (E₀ : PermutationEdges S) : ℝ≥0∞ :=
  ((Finset.univ.filter fun i : Fin N ↦
      c.start (row i) ∈ E₀.map Prod.fst ∨ ∃ j < i, c.start (row j) = c.start (row i)).card : ℝ≥0∞) +
    2 * (N * (L + 1) : ℕ) * (E₀.length + N * (L + 1) : ℕ) / Fintype.card S

/-- **The leaves' expected cost** is at most `leafErr`. -/
theorem expCost_leaves [Inhabited Dg] (D : DataOracle Ω DS DQ DA N) (ω : Ω) (c : Chain S Row Dg L)
    (hnext : ∀ k r, Function.Injective fun y ↦ c.next k y r) (row : Fin N → Row) (E₀ : PermutationEdges S)
    (d₀ : DS) :
    expCost (freshImpl D ω) freshCost (leaves c row) (E₀, d₀) ≤ leafErr c row E₀ := by
  rw [leaves_eq]
  refine (expCost_leavesL D ω c hnext row _ _ E₀ d₀).trans_eq ?_
  rw [collL_finRange, leafErr, List.length_finRange, div_eq_mul_inv]
  push_cast
  ring

end Cost

/-! ### The leaves, and the experiments -/

section Close

variable [DecidableEq S] [Fintype S] [SampleableType S]

/-- **The leaves hashed by `π` are close to fresh answers**: within `leafErr` of uniform answers `ys`, the
digests theirs, every chain recorded behind the edges `E₀`. -/
theorem leaves_close [Inhabited Dg] (c : Chain S Row Dg L)
    (hnext : ∀ k r, Function.Injective fun y ↦ c.next k y r) (row : Fin N → Row)
    (D : DataOracle Ω DS DQ DA N) (ω : Ω) (E₀ : PermutationEdges S) (d₀ : DS) :
    CloseF ((simulateQ (worldImpl D ω fun _ ↦ []) (leaves c row)).run (E₀, d₀))
      (do let ys ← $ᵗ (Ys N L S); pure (c.digests ys, (c.chains row ys Finset.univ ++ E₀, d₀)))
      (leafErr c row E₀) :=
  CloseF.mono (CloseF.congr_right
    (close_simulateQ _ (freshImpl D ω) freshCost (close_step D ω) (leaves c row) (E₀, d₀))
    (run_freshLeaves D ω c row E₀ d₀)) (expCost_leaves D ω c hnext row E₀ d₀)

/-- **The real experiment is close to the ideal one**, within the leaves' error averaged over the secret. -/
theorem real_close_ideal [Inhabited Dg] (X : Setup S Ω DS DQ DA Row Dg N L)
    (hnext : ∀ k r, Function.Injective fun y ↦ X.chain.next k y r) {α : Type}
    (G : (Fin N → Dg) → OracleComp (GSpec S DQ DA) α) (E₀ : PermutationEdges S) (d₀ : DS)
    (samp : ProbComp Ω) :
    CloseF (realExp X G E₀ d₀ samp) (idealExp X G E₀ d₀ samp)
      (∑' ω, Pr{let w ← samp}[w = ω] * leafErr X.chain (X.row ω) E₀) := by
  refine CloseF.bind_left samp _ fun ω ↦ ?_
  have h1 : realRun X G E₀ d₀ ω =
      (simulateQ (worldImpl X.data ω fun _ ↦ []) (leaves X.chain (X.row ω))).run (E₀, d₀) >>=
        fun p ↦ (simulateQ (worldImpl X.data ω fun _ ↦ []) (G p.1)).run' p.2 := by
    simp only [realRun, StateT.run'_eq, simulateQ_bind, StateT.run_bind, map_bind]
  have h2 : (do let ys ← ($ᵗ (Ys N L S) : ProbComp (Ys N L S)); idealRun X G E₀ d₀ ω ys) =
      (do let ys ← ($ᵗ (Ys N L S) : ProbComp (Ys N L S))
          pure (X.chain.digests ys, (X.chain.chains (X.row ω) ys Finset.univ ++ E₀, d₀))) >>=
        fun p ↦ (simulateQ (worldImpl X.data ω fun _ ↦ []) (G p.1)).run' p.2 := by
    simp only [bind_assoc, pure_bind]
    refine bind_congr fun ys ↦ ?_
    rw [idealRun, idealImpl, run'_worldImpl_proj]
    rfl
  rw [h1, h2]
  exact CloseF.bind_right (leaves_close X.chain hnext (X.row ω) X.data ω E₀ d₀) _

end Close

end MerkleHide

/-! ### Axioms -/

/-- info: 'MerkleHide.leaves_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MerkleHide.leaves_close

/-- info: 'MerkleHide.real_close_ideal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MerkleHide.real_close_ideal

/-- info: 'MerkleHide.run_worldImpl_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MerkleHide.run_worldImpl_proj
