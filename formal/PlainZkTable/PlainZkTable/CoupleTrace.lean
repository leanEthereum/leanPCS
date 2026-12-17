-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I; `docs/ZK_PLAIN_WHIR.md` §3, Lemma 2 and "(V5)"). WP-H's hybrid
-- (`formal/MerkleHide`), run in leanerVM `mumbai`'s random-permutation model (6175f1a0, MIT OR Apache-2.0); the
-- probability laws are VCVio's.
import PlainZkTable.PrefixDefs

/-!
# Lemma 2 on the hybrid: two data oracles with matching histories give the same hybrid

WP-H's hybrid (`MerkleHide.hybExp`) depends on the secret only through the data oracle's answers and the rows of the
revealed leaves (whose chains are behind the permutation's edges). **`hybExp_tsum_eq`**: two setups with the same
chain and the same revealed leaves, and a relation `R H H' ds` between sets of secrets (`TraceRel`) that

* gives the two sets equal weights (`mass`),
* makes the revealed rows agree across the two sets (`rows`),
* is kept by refining both sets by a data step's whole output (`step`),

and holds of the whole secret space at the start, give equal hybrids (every `[0, ∞]`-valued observation has the same
expectation). The proof is an induction along the game (`sum_run_eq`): coins are common, a permutation call is the
same step on both sides (the revealed chains agree), a data call splits both sets into the fibres of its output.

**`TGame.freeze_hyb_eq`**: the frozen table game (`TGame.freeze` at a prefix view's bad steps, `TGame.frz P`, the
same term as `PrefixView.Γf`) at data `D` and `D'` with Lemma 2's shifts at every good state (`PrefixView.Shifts`)
gives equal hybrids: the relation is "both sets are the classes, at the state, of one set of class values, the state
good, the revealed rows equal" (`frzRel`), its mass the shift's bijection `r ↦ r + ρ`, its refinement the prefix
congruence. This is `Game.Sound.coupled` with `εc = 0` for the frozen game.
-/

namespace V5zCore.PlainZkTable

open LeanVM.Parameters LeanVM.Protocol LeanVM.Semantics LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec Common MerkleHide MerkleHide.KeccakLeaf
open PcsQuotient.EndToEnd (CloseF)
open scoped ENNReal

noncomputable section

/-! ## The generic coupling of two hybrids -/

section Generic

variable {S Ω DS DQ DA Row Dg : Type} {N L : ℕ} [DecidableEq S] [Fintype S] [SampleableType S]

omit [DecidableEq S] [Fintype S] [SampleableType S] in
/-- A finite weighted sum of expectations is the expectation of the weighted sums. -/
theorem sum_tsum_swap {β : Type} (H : Finset Ω) (μ : Ω → ℝ≥0∞) (ν : β → ℝ≥0∞) (F : Ω → β → ℝ≥0∞) :
    ∑ ω ∈ H, μ ω * ∑' u, ν u * F ω u = ∑' u, ν u * ∑ ω ∈ H, μ ω * F ω u := by
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable]
  refine tsum_congr fun u ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ ↦ by ring

omit [DecidableEq S] [Fintype S] [SampleableType S] in
/-- Two finite weighted sums commute. -/
theorem sum_sum_swap {β : Type} [Fintype Ω] [Fintype β] (μ : Ω → ℝ≥0∞) (ν : β → ℝ≥0∞)
    (F : Ω → β → ℝ≥0∞) : ∑ ω, μ ω * ∑ u, ν u * F ω u = ∑ u, ν u * ∑ ω, μ ω * F ω u := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun ω _ ↦ by ring

omit [DecidableEq S] [Fintype S] [SampleableType S] in
/-- Steps that are one common step on a set: the weighted sum through it. -/
theorem sum_common {β γ : Type} (H : Finset Ω) (μ : Ω → ℝ≥0∞) (m : Ω → ProbComp β) (m₀ : ProbComp γ)
    (φ : γ → β) (hm : ∀ ω ∈ H, m ω = φ <$> m₀) (F : Ω → β → ℝ≥0∞) :
    ∑ ω ∈ H, μ ω * ∑' x, Pr{let y ← m ω}[y = x] * F ω x =
      ∑' u, Pr{let y ← m₀}[y = u] * ∑ ω ∈ H, μ ω * F ω (φ u) := by
  rw [Finset.sum_congr rfl fun ω hω ↦ by rw [hm ω hω, tsum_prEvent_map_mul]]
  exact sum_tsum_swap H μ _ _

omit [DecidableEq S] [Fintype S] [SampleableType S] in
open Classical in
/-- **Matching histories of two data oracles**: a relation between sets of secrets of the two setups, with equal
weights, the revealed rows agreeing across them, kept by refining both by a data step's output. -/
structure TraceRel (X X' : Setup S Ω DS DQ DA Row Dg N L) (μ : Ω → ℝ≥0∞)
    (R : Finset Ω → Finset Ω → DS → Prop) : Prop where
  mass : ∀ H H' ds, R H H' ds → ∑ ω ∈ H, μ ω = ∑ ω ∈ H', μ ω
  rows : ∀ H H' ds, R H H' ds → ∀ i ∈ X.data.revealed ds, ∀ ω ∈ H, ∀ ω' ∈ H', X.row ω i = X'.row ω' i
  step : ∀ H H' ds, R H H' ds → ∀ (d : DQ) (a : DA × DS),
    R (H.filter fun ω ↦ X.data.step ω ds d = a) (H'.filter fun ω ↦ X'.data.step ω ds d = a) a.2

variable (X X' : Setup S Ω DS DQ DA Row Dg N L) (hc : X.chain = X'.chain)
  (hrev : X.data.revealed = X'.data.revealed) {μ : Ω → ℝ≥0∞} {R : Finset Ω → Finset Ω → DS → Prop}
  (hR : TraceRel X X' μ R) (E₀ : PermutationEdges S)

include hc hrev hR in
/-- **The coupling along the game**: on related sets, the weighted runs of any computation against the two
hybrids have the same expectations. -/
theorem sum_run_eq (ys : Ys N L S) {α : Type} (oa : OracleComp (GSpec S DQ DA) α)
    (f : α × (PermutationEdges S × DS) → ℝ≥0∞) (H H' : Finset Ω) (s : PermutationEdges S × DS)
    (h : R H H' s.2) :
    ∑ ω ∈ H, μ ω * ∑' z, Pr{let y ← (simulateQ (hybImpl X E₀ ω ys) oa).run s}[y = z] * f z =
      ∑ ω ∈ H', μ ω * ∑' z, Pr{let y ← (simulateQ (hybImpl X' E₀ ω ys) oa).run s}[y = z] * f z := by
  classical
  induction oa using OracleComp.inductionOn generalizing H H' s with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, tsum_prEvent_pure_mul]
    rw [← Finset.sum_mul, ← Finset.sum_mul, hR.mass H H' s.2 h]
  | query_bind t k ih =>
    by_cases h0 : ∑ ω ∈ H, μ ω = 0
    · have h0' : ∑ ω ∈ H', μ ω = 0 := (hR.mass H H' s.2 h) ▸ h0
      rw [Finset.sum_eq_zero fun ω hω ↦ by rw [(Finset.sum_eq_zero_iff.1 h0) ω hω, zero_mul],
        Finset.sum_eq_zero fun ω hω ↦ by rw [(Finset.sum_eq_zero_iff.1 h0') ω hω, zero_mul]]
    have hne : H.Nonempty := Finset.nonempty_of_sum_ne_zero h0
    have hne' : H'.Nonempty := Finset.nonempty_of_sum_ne_zero ((hR.mass H H' s.2 h) ▸ h0)
    simp_rw [run_query_bind, tsum_prEvent_bind_mul]
    rcases t with (n | q) | d
    · -- the model's coins: the same on both sides
      have e : ∀ (Y : Setup S Ω DS DQ DA Row Dg N L) ω,
          (hybImpl Y E₀ ω ys (.inl (.inl n))).run s =
            (fun u ↦ (u, s)) <$> (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) := fun _ _ ↦ rfl
      simp_rw [e, tsum_prEvent_map_mul]
      rw [sum_tsum_swap, sum_tsum_swap]
      exact tsum_congr fun u ↦ by rw [ih u H H' s h]
    · -- a permutation call: the revealed chains agree, so the step is common
      obtain ⟨ω₀, hω₀⟩ := hne
      obtain ⟨ω₀', hω₀'⟩ := hne'
      have eX : ∀ ω ∈ H, (hybImpl X E₀ ω ys (.inl (.inr q))).run s =
          (fun p ↦ (p.1, (p.2, s.2))) <$>
            (permWith (X.chain.chains (X.row ω₀) ys (X.data.revealed s.2) ++ E₀) q).run s.1 := by
        intro ω hω
        show (fun p ↦ (p.1, (p.2, s.2))) <$>
            (permWith (X.chain.chains (X.row ω) ys (X.data.revealed s.2) ++ E₀) q).run s.1 = _
        rw [Chain.chains_congr _ _ (X.row ω) (X.row ω₀) ys ys fun i hi ↦
          ⟨(hR.rows H H' s.2 h i hi ω hω ω₀' hω₀').trans (hR.rows H H' s.2 h i hi ω₀ hω₀ ω₀' hω₀').symm, rfl⟩]
      have eX' : ∀ ω ∈ H', (hybImpl X' E₀ ω ys (.inl (.inr q))).run s =
          (fun p ↦ (p.1, (p.2, s.2))) <$>
            (permWith (X.chain.chains (X.row ω₀) ys (X.data.revealed s.2) ++ E₀) q).run s.1 := by
        intro ω hω
        show (fun p ↦ (p.1, (p.2, s.2))) <$>
            (permWith (X'.chain.chains (X'.row ω) ys (X'.data.revealed s.2) ++ E₀) q).run s.1 = _
        rw [← hc, ← hrev, Chain.chains_congr _ _ (X'.row ω) (X.row ω₀) ys ys fun i hi ↦
          ⟨(hR.rows H H' s.2 h i hi ω₀ hω₀ ω hω).symm, rfl⟩]
      rw [sum_common H μ _ _ _ eX, sum_common H' μ _ _ _ eX']
      exact tsum_congr fun u ↦ by rw [ih u.1 H H' (u.2, s.2) h]
    · -- a data call: the fibres of its output
      have e : ∀ (Y : Setup S Ω DS DQ DA Row Dg N L) ω, (hybImpl Y E₀ ω ys (.inr d)).run s =
          pure ((Y.data.step ω s.2 d).1, (s.1, (Y.data.step ω s.2 d).2)) := fun _ _ ↦ rfl
      simp_rw [e, tsum_prEvent_pure_mul]
      set A := H.image (fun ω ↦ X.data.step ω s.2 d) ∪ H'.image (fun ω ↦ X'.data.step ω s.2 d)
      have hfib : ∀ (Y : Setup S Ω DS DQ DA Row Dg N L) (H₁ : Finset Ω),
          (∀ ω ∈ H₁, Y.data.step ω s.2 d ∈ A) →
          ∑ ω ∈ H₁, μ ω * ∑' z, Pr{let y ← (simulateQ (hybImpl Y E₀ ω ys)
              (k (Y.data.step ω s.2 d).1)).run (s.1, (Y.data.step ω s.2 d).2)}[y = z] * f z =
            ∑ a ∈ A, ∑ ω ∈ H₁.filter (fun ω ↦ Y.data.step ω s.2 d = a), μ ω * ∑' z,
              Pr{let y ← (simulateQ (hybImpl Y E₀ ω ys) (k a.1)).run (s.1, a.2)}[y = z] * f z := by
        intro Y H₁ hmaps
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun ω hω ↦ ?_
        rw [(Finset.mem_filter.1 hω).2]
      rw [hfib X H fun ω hω ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hω),
        hfib X' H' fun ω hω ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hω)]
      exact Finset.sum_congr rfl fun a _ ↦ ih a.1 _ _ (s.1, a.2) (hR.step H H' s.2 h d a)

include hc hrev hR in
/-- **Two hybrids with matching histories are equal**: every observation has the same expectation. -/
theorem hybExp_tsum_eq [Fintype Ω] (samp : ProbComp Ω) (hμ : ∀ ω, μ ω = Pr{let w ← samp}[w = ω]) (d₀ : DS)
    (h₀ : R Finset.univ Finset.univ d₀) {α : Type} (G : (Fin N → Dg) → OracleComp (GSpec S DQ DA) α)
    (g : α → ℝ≥0∞) :
    ∑' a, Pr{let y ← hybExp X G E₀ d₀ samp}[y = a] * g a =
      ∑' a, Pr{let y ← hybExp X' G E₀ d₀ samp}[y = a] * g a := by
  unfold hybExp hybRun
  simp_rw [tsum_prEvent_bind_mul, StateT.run'_eq, tsum_prEvent_map_mul, tsum_fintype, ← hμ]
  rw [sum_sum_swap μ, sum_sum_swap μ]
  refine Finset.sum_congr rfl fun ys _ ↦ ?_
  rw [← hc]
  exact congrArg _ (sum_run_eq X X' hc hrev hR E₀ ys _ (fun z ↦ g z.1) _ _ ([], d₀) h₀)

end Generic

/-! ## The frozen table game -/

section Frozen

variable {L : Layout} {Γ : TGame L} {p : Fin L.dv → E} (P : Γ.PrefixView p)

namespace TGame

/-- The frozen oracle of a prefix view: frozen at its bad steps (the same term as `PrefixView.Γf`). -/
abbrev frz : TGame L := Γ.freeze fun _ ↦ P.bad

open Classical in
theorem frz_step_none_bad (t : Table L.n) (ds : Γ.DS) (d : Γ.DQ) (h : P.bad ds d) :
    (frz P).step p t (ds, none) d = ((Γ.step p 0 ds d).1, ((Γ.step p 0 ds d).2, some ds)) := by
  show (if P.bad ds d then _ else _) = _
  simp only [h, ↓reduceIte]

open Classical in
theorem frz_step_none_good (t : Table L.n) (ds : Γ.DS) (d : Γ.DQ) (h : ¬ P.bad ds d) :
    (frz P).step p t (ds, none) d = ((Γ.step p t ds d).1, ((Γ.step p t ds d).2, none)) := by
  show (if P.bad ds d then _ else _) = _
  simp only [h, ↓reduceIte]

theorem frz_step_some (t : Table L.n) (ds df : Γ.DS) (d : Γ.DQ) :
    (frz P).step p t (ds, some df) d = ((Γ.step p 0 ds d).1, ((Γ.step p 0 ds d).2, some df)) := rfl

theorem frz_revealed (s : Γ.DS × Option Γ.DS) :
    (frz P).revealed p s = Γ.revealed p (s.2.getD s.1) := by
  rcases s with ⟨ds, _ | df⟩ <;> rfl

/-- **The prefix congruence of the frozen oracle.** -/
theorem frz_cong (t t' : Table L.n) (s : Γ.DS × Option Γ.DS) (d : Γ.DQ)
    (h : P.κ (((frz P).step p t s d).2.2.getD ((frz P).step p t s d).2.1) t' =
      P.κ (((frz P).step p t s d).2.2.getD ((frz P).step p t s d).2.1) t) :
    P.κ (s.2.getD s.1) t' = P.κ (s.2.getD s.1) t ∧ (frz P).step p t' s d = (frz P).step p t s d := by
  rcases s with ⟨ds, _ | df⟩
  · by_cases hb : P.bad ds d
    · rw [frz_step_none_bad P t ds d hb] at h
      rw [frz_step_none_bad P t ds d hb, frz_step_none_bad P t' ds d hb]
      exact ⟨h, rfl⟩
    · rw [frz_step_none_good P t ds d hb] at h
      obtain ⟨h1, h2⟩ := P.cong t t' ds d h
      rw [frz_step_none_good P t ds d hb, frz_step_none_good P t' ds d hb, h2]
      exact ⟨h1, rfl⟩
  · rw [frz_step_some] at h
    exact ⟨h, rfl⟩

/-- **Good states stay good** in the frozen oracle. -/
theorem frz_good (t : Table L.n) (s : Γ.DS × Option Γ.DS) (d : Γ.DQ) (h : P.good (s.2.getD s.1)) :
    P.good (((frz P).step p t s d).2.2.getD ((frz P).step p t s d).2.1) := by
  rcases s with ⟨ds, _ | df⟩
  · by_cases hb : P.bad ds d
    · rw [frz_step_none_bad P t ds d hb]
      exact h
    · rw [frz_step_none_good P t ds d hb]
      exact P.good_step t ds d h hb
  · rw [frz_step_some]
    exact h

/-- **The frozen oracle's answers show the rows it reveals.** -/
theorem frz_rows (t t' : Table L.n) (s : Γ.DS × Option Γ.DS) (d : Γ.DQ)
    (he : (frz P).step p t' s d = (frz P).step p t s d) (i : Fin (nLeaves L))
    (hi : i ∈ Γ.revealed p (((frz P).step p t s d).2.2.getD ((frz P).step p t s d).2.1))
    (hni : i ∉ Γ.revealed p (s.2.getD s.1)) :
    leaf t' i.val = leaf t i.val := by
  rcases s with ⟨ds, _ | df⟩
  · by_cases hb : P.bad ds d
    · rw [frz_step_none_bad P t ds d hb] at hi
      exact absurd hi hni
    · rw [frz_step_none_good P t ds d hb] at hi
      rw [frz_step_none_good P t ds d hb, frz_step_none_good P t' ds d hb] at he
      have he' : Γ.step p t' ds d = Γ.step p t ds d := by
        have h1 := congrArg Prod.fst he
        have h2 := congrArg (fun x ↦ x.2.1) he
        simp only at h1 h2
        exact Prod.ext h1 h2
      exact P.rows t t' ds d he' i hi hni
  · rw [frz_step_some] at hi
    exact absurd hi hni

variable (D D' : Fin L.dataDim → K)

/-- **The coupling relation of the frozen game**: both sets empty, or both the classes (at the state's class) of
one set of class values, the state good, and the revealed rows equal across them. -/
def frzRel (H H' : Finset (Fin L.maskDim → K)) (s : Γ.DS × Option Γ.DS) : Prop :=
  (H = ∅ ∧ H' = ∅) ∨
    (P.good (s.2.getD s.1) ∧
      (∃ Sv : Set P.V, (∀ r, r ∈ H ↔ P.κ (s.2.getD s.1) (L.table D r) ∈ Sv) ∧
        (∀ r, r ∈ H' ↔ P.κ (s.2.getD s.1) (L.table D' r) ∈ Sv)) ∧
      ∀ i ∈ Γ.revealed p (s.2.getD s.1), ∀ r ∈ H, ∀ r' ∈ H',
        leaf (L.table D r) i.val = leaf (L.table D' r') i.val)

omit P in
theorem unif_const [SampleableType (Fin L.maskDim → K)] (ω ω' : Fin L.maskDim → K) :
    Pr{let w ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[w = ω] =
      Pr{let w ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[w = ω'] := by
  classical
  rw [SampleableType.prEvent_uniformSample, SampleableType.prEvent_uniformSample, Finset.filter_eq',
    Finset.filter_eq']
  simp

/-- **The frozen game's histories match** for data with Lemma 2's shifts. -/
theorem frz_traceRel [SampleableType (Fin L.maskDim → K)] (hs : P.Shifts D D') :
    TraceRel ((frz P).toGame.setup D p) ((frz P).toGame.setup D' p)
      (fun ω ↦ Pr{let w ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[w = ω]) (frzRel P D D') where
  mass := by
    intro H H' s h
    rcases h with ⟨rfl, rfl⟩ | ⟨hg, ⟨Sv, hS, hS'⟩, -⟩
    · rfl
    obtain ⟨ρ, hρ⟩ := hs (s.2.getD s.1) hg
    refine Finset.sum_nbij' (· + ρ) (· - ρ) (fun r hr ↦ ?_) (fun r hr ↦ ?_) (fun r _ ↦ by simp)
      (fun r _ ↦ by simp) (fun r _ ↦ unif_const _ _)
    · rw [hS', hρ]
      exact (hS r).1 hr
    · rw [hS, ← hρ, sub_add_cancel]
      exact (hS' r).1 hr
  rows := by
    intro H H' s h i hi ω hω ω' hω'
    rcases h with ⟨rfl, -⟩ | ⟨-, -, hr⟩
    · simp at hω
    have hi' : i ∈ Γ.revealed p (s.2.getD s.1) := by
      clear hr
      obtain ⟨ds, _ | df⟩ := s <;> exact hi
    show List.ofFn (leaf (L.table D ω) i.val) = List.ofFn (leaf (L.table D' ω') i.val)
    rw [hr i hi' ω hω ω' hω']
  step := by
    classical
    intro H H' s h d a
    by_cases hemp : (H.filter fun ω ↦ ((frz P).toGame.setup D p).data.step ω s d = a) = ∅ ∧
        (H'.filter fun ω ↦ ((frz P).toGame.setup D' p).data.step ω s d = a) = ∅
    · exact Or.inl hemp
    rcases h with ⟨rfl, rfl⟩ | ⟨hg, ⟨Sv, hS, hS'⟩, hr⟩
    · exact Or.inl ⟨by simp, by simp⟩
    -- some table reaches `a`: the new state is good
    have hreach : ∃ t, (frz P).step p t s d = a := by
      by_contra hno
      simp only [not_exists] at hno
      refine hemp ⟨Finset.eq_empty_of_forall_notMem fun r hr ↦ ?_,
        Finset.eq_empty_of_forall_notMem fun r hr ↦ ?_⟩
      · exact hno _ (Finset.mem_filter.1 hr).2
      · exact hno _ (Finset.mem_filter.1 hr).2
    obtain ⟨t₀, ht₀⟩ := hreach
    have hga : P.good (a.2.2.getD a.2.1) := ht₀ ▸ frz_good P t₀ s d hg
    let Sa : Set P.V := {v | ∃ t, P.κ (a.2.2.getD a.2.1) t = v ∧ (frz P).step p t s d = a ∧
      P.κ (s.2.getD s.1) t ∈ Sv}
    have hmem : ∀ (D₁ : Fin L.dataDim → K) (H₁ : Finset (Fin L.maskDim → K)),
        (∀ r, r ∈ H₁ ↔ P.κ (s.2.getD s.1) (L.table D₁ r) ∈ Sv) → ∀ r,
          r ∈ H₁.filter (fun ω ↦ ((frz P).toGame.setup D₁ p).data.step ω s d = a) ↔
            P.κ (a.2.2.getD a.2.1) (L.table D₁ r) ∈ Sa := by
      intro D₁ H₁ hH₁ r
      rw [Finset.mem_filter, hH₁]
      change P.κ (s.2.getD s.1) (L.table D₁ r) ∈ Sv ∧ (frz P).step p (L.table D₁ r) s d = a ↔ _
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨_, rfl, h2, h1⟩
      · rintro ⟨t, htv, hta, htS⟩
        have hc := frz_cong P t (L.table D₁ r) s d (by rw [hta]; exact htv.symm)
        exact ⟨hc.1 ▸ htS, hc.2.trans hta⟩
    refine Or.inr ⟨hga, ⟨Sa, hmem D H hS, hmem D' H' hS'⟩, ?_⟩
    intro i hi r hra r' hra'
    obtain ⟨hrH, hra⟩ := Finset.mem_filter.1 hra
    obtain ⟨hrH', hra'⟩ := Finset.mem_filter.1 hra'
    change (frz P).step p (L.table D r) s d = a at hra
    change (frz P).step p (L.table D' r') s d = a at hra'
    by_cases hold : i ∈ Γ.revealed p (s.2.getD s.1)
    · exact hr i hold r hrH r' hrH'
    · subst hra
      exact (frz_rows P (L.table D r) (L.table D' r') s d hra' i hi hold).symm

theorem frzRel_start : frzRel P D D' Finset.univ Finset.univ (frz P).d₀ := by
  refine Or.inr ⟨P.good₀, ⟨Set.univ, fun _ ↦ by simp, fun _ ↦ by simp⟩, ?_⟩
  intro i hi
  have : i ∈ Γ.revealed p Γ.d₀ := hi
  rw [P.revealed₀] at this
  simp at this

/-- The frozen game's hybrid at data `D`. -/
abbrev frzHyb [SampleableType (Fin L.maskDim → K)] (D₁ : Fin L.dataDim → K) (A : Layout.OpeningDistinguisher) :
    ProbComp Bool :=
  hybExp ((frz P).toGame.setup D₁ p) ((frz P).toGame.G p A) [] (frz P).toGame.d₀ ($ᵗ (Fin L.maskDim → K))

/-- **Lemma 2 on the frozen game's hybrid**: for data with Lemma 2's shifts at every good state, the hybrids of the
frozen table game have the same expectation of every observation. -/
theorem freeze_hyb_tsum_eq [SampleableType (Fin L.maskDim → K)] (hs : P.Shifts D D')
    (A : Layout.OpeningDistinguisher) (g : Bool → ℝ≥0∞) :
    ∑' b, Pr{let y ← frzHyb P D A}[y = b] * g b = ∑' b, Pr{let y ← frzHyb P D' A}[y = b] * g b :=
  hybExp_tsum_eq ((frz P).toGame.setup D p) ((frz P).toGame.setup D' p) rfl rfl (frz_traceRel P D D' hs) []
    ($ᵗ (Fin L.maskDim → K)) (fun _ ↦ rfl) (frz P).toGame.d₀ (frzRel_start P D D') ((frz P).toGame.G p A) g

/-- **Lemma 2 on the frozen game's hybrid** (`Game.Sound.coupled` at `εc = 0`). -/
theorem freeze_hyb_eq [SampleableType (Fin L.maskDim → K)] (hs : P.Shifts D D')
    (A : Layout.OpeningDistinguisher) :
    CloseF (hybExp ((frz P).toGame.setup D p) ((frz P).toGame.G p A) [] (frz P).toGame.d₀
        ($ᵗ (Fin L.maskDim → K)))
      (hybExp ((frz P).toGame.setup D' p) ((frz P).toGame.G p A) [] (frz P).toGame.d₀
        ($ᵗ (Fin L.maskDim → K))) 0 := by
  intro g _
  rw [add_zero]
  exact (freeze_hyb_tsum_eq P D D' hs A g).le

end TGame

end Frozen

end

end V5zCore.PlainZkTable

/-- info: 'V5zCore.PlainZkTable.hybExp_tsum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.hybExp_tsum_eq

/-- info: 'V5zCore.PlainZkTable.TGame.freeze_hyb_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.TGame.freeze_hyb_eq
