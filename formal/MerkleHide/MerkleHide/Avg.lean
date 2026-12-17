-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-H; `docs/ZK_PLAIN_WHIR.md` §3, "(V5)": the first block is uniform given
-- the view).
import MerkleHide.Count

/-!
# The hybrid's costs, averaged over the secret and the answers

The hybrid sees the secret `ω` only through the data oracle, and the answers `ys` only through the digests and the
revealed leaves' chains. So along a run, the secrets and answers consistent with what it has seen form a set
`HΩ ×ˢ HY`: `HΩ` a **history set** of the data oracle (`HistFamily`: kept by refining by an answer, its members
agree on the revealed leaves, and on it the first input of an unrevealed leaf takes each value on at most a `p`
share: the first block is unpredictable given the view, `BlockFree`), `HY` the answers with the digests seen and the
revealed leaves' answers seen. On such a set a call reaches an unrevealed chain with weight at most
`βin = N (p + L/|S|)` (an input: the first one unpredictable, a later one the image of an unseen uniform answer) or
`βout = N (L/|S| + 1/F)` (an output: uniform, the last one in a fibre of `out` of `F` states): `avg_hybCost`.
-/

open OracleComp OracleSpec Common
open scoped ENNReal

namespace MerkleHide

open PcsQuotient.EndToEnd (CloseF)

variable {S Ω DS DQ DA Row Dg : Type} {N L : ℕ}
variable [DecidableEq DA] [DecidableEq DS] [DecidableEq S]

/-- **The history sets of the secret** (weights `μΩ`, unpredictability `p`): sets of secrets with a data oracle
state, kept by refining by a data answer; their members agree on the revealed leaves; and on each, the first input
of an unrevealed leaf takes each value on at most a `p` share of the weight. -/
structure HistFamily (X : Setup S Ω DS DQ DA Row Dg N L) (μΩ : Ω → ℝ≥0∞) (p : ℝ≥0∞) where
  Hist : Finset Ω → DS → Prop
  step : ∀ HΩ ds, Hist HΩ ds → ∀ d, ∀ ω ∈ HΩ,
    Hist (HΩ.filter fun ω' ↦ X.data.step ω' ds d = X.data.step ω ds d) (X.data.step ω ds d).2
  rows : ∀ HΩ ds, Hist HΩ ds → ∀ i ∈ X.data.revealed ds, ∀ ω ∈ HΩ, ∀ ω' ∈ HΩ, X.row ω i = X.row ω' i
  mono : ∀ ω ds d, X.data.revealed ds ⊆ X.data.revealed (X.data.step ω ds d).2
  unpred : ∀ HΩ ds, Hist HΩ ds → ∀ i ∉ X.data.revealed ds, ∀ x : S,
    ∑ ω ∈ HΩ with X.chain.start (X.row ω i) = x, μΩ ω ≤ p * ∑ ω ∈ HΩ, μΩ ω


/-- What a step may leak. -/
abbrev HLeak (S DS DA : Type) (N L : ℕ) := Option (DA × DS × (Fin N → Fin (L + 1) → Option S))

noncomputable instance (S DS DA : Type) (N L : ℕ) : DecidableEq (HLeak S DS DA N L) := Classical.decEq _

/-- **What a step leaks**: a data call its answer, the oracle's new state and the answers of the leaves revealed
then; nothing else. -/
def hybLeak (X : Setup S Ω DS DQ DA Row Dg N L) (θ : Ω × Ys N L S) :
    (GSpec S DQ DA).Domain → PermutationEdges S × DS → HLeak S DS DA N L
  | .inr d, s => some ((X.data.step θ.1 s.2 d).1, (X.data.step θ.1 s.2 d).2, fun i k ↦
      if i ∈ X.data.revealed (X.data.step θ.1 s.2 d).2 then some (θ.2 i k) else none)
  | .inl _, _ => none

variable [Fintype S] [DecidableEq Dg]

/-- **The reachable sets**: a history set times the answers with given digests and given revealed answers. -/
def hybReach (X : Setup S Ω DS DQ DA Row Dg N L) {μΩ : Ω → ℝ≥0∞} {p : ℝ≥0∞} (HF : HistFamily X μΩ p)
    (H : Finset (Ω × Ys N L S)) (s : PermutationEdges S × DS) : Prop :=
  ∃ (HΩ : Finset Ω) (dg : Fin N → Dg) (yr : Ys N L S), HF.Hist HΩ s.2 ∧
    H = HΩ ×ˢ (Finset.univ.filter fun ys : Ys N L S ↦
      X.chain.digests ys = dg ∧ ∀ i ∈ X.data.revealed s.2, ys i = yr i)

omit [DecidableEq DA] [DecidableEq DS] [DecidableEq S] [Fintype S] [DecidableEq Dg] in
theorem Chain.chains_congr (c : Chain S Row Dg L) (R : Finset (Fin N)) (row row' : Fin N → Row)
    (ys ys' : Ys N L S) (h : ∀ i ∈ R, row i = row' i ∧ ys i = ys' i) :
    c.chains row ys R = c.chains row' ys' R := by
  refine List.flatMap_congr fun i hi ↦ ?_
  obtain ⟨h1, h2⟩ := h i (by simpa using (List.mem_filter.1 hi).2)
  rw [h1, h2]

variable [SampleableType S] (X : Setup S Ω DS DQ DA Row Dg N L) (E₀ : PermutationEdges S) {μΩ : Ω → ℝ≥0∞}
  {p : ℝ≥0∞} (HF : HistFamily X μΩ p)

omit [SampleableType S] in
theorem hybReach_congr (H : Finset (Ω × Ys N L S)) {s s' : PermutationEdges S × DS} (h : s'.2 = s.2) :
    hybReach X HF H s' ↔ hybReach X HF H s := by
  unfold hybReach
  rw [h]

/-- **The hybrid's steps depend on the secret and the answers only through their leak**, on a reachable set. -/
theorem hyb_dep (H : Finset (Ω × Ys N L S)) (s : PermutationEdges S × DS) (hR : hybReach X HF H s)
    (t : (GSpec S DQ DA).Domain) (θ : Ω × Ys N L S) (hθ : θ ∈ H) (θ' : Ω × Ys N L S) (hθ' : θ' ∈ H)
    (hl : hybLeak X θ t s = hybLeak X θ' t s) :
    (hybImpl X E₀ θ.1 θ.2 t).run s = (hybImpl X E₀ θ'.1 θ'.2 t).run s := by
  obtain ⟨HΩ, dg, yr, hH, rfl⟩ := hR
  rw [Finset.mem_product, Finset.mem_filter] at hθ hθ'
  rcases t with (n | q) | d
  · rfl
  · have hc : X.chain.chains (X.row θ.1) θ.2 (X.data.revealed s.2) =
        X.chain.chains (X.row θ'.1) θ'.2 (X.data.revealed s.2) :=
      Chain.chains_congr _ _ _ _ _ _ fun i hi ↦
        ⟨HF.rows HΩ s.2 hH i hi θ.1 hθ.1 θ'.1 hθ'.1, by rw [hθ.2.2.2 i hi, hθ'.2.2.2 i hi]⟩
    show (fun p ↦ (p.1, (p.2, s.2))) <$>
        (permWith (X.chain.chains (X.row θ.1) θ.2 (X.data.revealed s.2) ++ E₀) q).run s.1 =
      (fun p ↦ (p.1, (p.2, s.2))) <$>
        (permWith (X.chain.chains (X.row θ'.1) θ'.2 (X.data.revealed s.2) ++ E₀) q).run s.1
    rw [hc]
  · simp only [hybLeak, Option.some.injEq, Prod.mk.injEq] at hl
    have he : X.data.step θ.1 s.2 d = X.data.step θ'.1 s.2 d := Prod.ext hl.1 hl.2.1
    show (pure ((X.data.step θ.1 s.2 d).1, (s.1, (X.data.step θ.1 s.2 d).2)) : ProbComp _) =
      pure ((X.data.step θ'.1 s.2 d).1, (s.1, (X.data.step θ'.1 s.2 d).2))
    rw [he]

omit [SampleableType S] [Fintype S] [DecidableEq Dg] [DecidableEq DA] [DecidableEq DS] [DecidableEq S] in
theorem hybLeak_data_eq_iff (θ θ' : Ω × Ys N L S) (d : DQ) (s : PermutationEdges S × DS) :
    hybLeak X θ' (.inr d) s = hybLeak X θ (.inr d) s ↔
      X.data.step θ'.1 s.2 d = X.data.step θ.1 s.2 d ∧
        ∀ i ∈ X.data.revealed (X.data.step θ.1 s.2 d).2, θ'.2 i = θ.2 i := by
  constructor
  · intro h
    simp only [hybLeak, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨Prod.ext h1 h2, fun i hi ↦ funext fun k ↦ ?_⟩
    have := congrFun (congrFun h3 i) k
    rw [h2] at this
    simpa [hi] using this
  · rintro ⟨hst, hys⟩
    simp only [hybLeak, hst]
    congr
    funext i k
    by_cases hi : i ∈ X.data.revealed (X.data.step θ.1 s.2 d).2
    · simp [hi, hys i hi]
    · simp [hi]

/-- **Refining a reachable set by a step's leak gives a reachable set** at the state the step reaches. -/
theorem hyb_reach (H : Finset (Ω × Ys N L S)) (s : PermutationEdges S × DS) (hR : hybReach X HF H s)
    (t : (GSpec S DQ DA).Domain) (θ : Ω × Ys N L S) (hθ : θ ∈ H)
    (q : (GSpec S DQ DA).Range t × (PermutationEdges S × DS)) (hq : q ∈ support ((hybImpl X E₀ θ.1 θ.2 t).run s)) :
    hybReach X HF (H.filter fun θ' ↦ hybLeak X θ' t s = hybLeak X θ t s) q.2 := by
  rcases t with (n | r) | d
  · rw [show (H.filter fun θ' ↦ hybLeak X θ' (.inl (.inl n)) s = hybLeak X θ (.inl (.inl n)) s) = H from
      Finset.filter_true_of_mem fun _ _ ↦ rfl]
    have e : (hybImpl X E₀ θ.1 θ.2 (.inl (.inl n))).run s =
        (fun u ↦ (u, s)) <$> (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) := rfl
    rw [e, support_map] at hq
    obtain ⟨u, -, rfl⟩ := hq
    exact hR
  · rw [show (H.filter fun θ' ↦ hybLeak X θ' (.inl (.inr r)) s = hybLeak X θ (.inl (.inr r)) s) = H from
      Finset.filter_true_of_mem fun _ _ ↦ rfl]
    have e : (hybImpl X E₀ θ.1 θ.2 (.inl (.inr r))).run s = (fun p ↦ (p.1, (p.2, s.2))) <$>
        (permWith (X.chain.chains (X.row θ.1) θ.2 (X.data.revealed s.2) ++ E₀) r).run s.1 := rfl
    rw [e, support_map] at hq
    obtain ⟨u, -, rfl⟩ := hq
    exact (hybReach_congr X HF H rfl).2 hR
  · have e : (hybImpl X E₀ θ.1 θ.2 (.inr d)).run s =
        pure ((X.data.step θ.1 s.2 d).1, (s.1, (X.data.step θ.1 s.2 d).2)) := rfl
    rw [e, support_pure, Set.mem_singleton_iff] at hq
    subst hq
    obtain ⟨HΩ, dg, yr, hH, rfl⟩ := hR
    obtain ⟨hθΩ, hθY⟩ := Finset.mem_product.1 hθ
    rw [Finset.mem_filter] at hθY
    set st := X.data.step θ.1 s.2 d
    refine ⟨HΩ.filter fun ω' ↦ X.data.step ω' s.2 d = st, dg, θ.2, HF.step HΩ s.2 hH d θ.1 hθΩ, ?_⟩
    ext ⟨ω', ys'⟩
    rw [Finset.mem_filter, hybLeak_data_eq_iff, Finset.mem_product, Finset.mem_product, Finset.mem_filter,
      Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hω', hdg, -⟩, hst, hys⟩
      exact ⟨⟨hω', hst⟩, hdg, hys⟩
    · rintro ⟨⟨hω', hst⟩, hdg, hys⟩
      exact ⟨⟨hω', hdg, fun i hi ↦ by rw [hys i (HF.mono θ.1 s.2 d hi), hθY.2.2 i hi]⟩, hst, hys⟩

end MerkleHide
