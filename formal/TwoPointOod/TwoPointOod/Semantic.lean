/-
Part of this repository. MIT OR Apache-2.0; see AGENTS.md.

The polynomial experiment and its transfer to the flag machine of `TwoPointOod.Core`.

* `SFrame`/`SWorld`: a registered namespace holds a frozen finite set `S` of distinct candidate
  functions, each affine in every coordinate (multilinear), and the two partial evaluation points
  (`cache false`, `cache true`). There are no kill sets or dead flags in this state: deadness is
  computed from the polynomials and the cache.
* `SZero`, `SExposure`, `SRun`: registration (only of an unregistered label), identity steps
  (cache hits, unrelated work, abandonment), uniform fresh coordinate answers shared by all pairs,
  finite mixtures, and padding.
* `absFrame`/`absW`: a frozen enumeration of the envelope and its two-element index subsets maps
  every semantic state to a flag-machine state. `SExposure.toExp` derives the kill sets from the
  polynomials and proves their cardinality bound from the single-coordinate kill lemma.
* `SRun.transfer`: every semantic run is a flag-machine run with the same payoff and the same
  expected charge.
* `semantic_T1*`, `semantic_T2_birth`, `semantic_T3`: T1, T2, T3 for the polynomial experiment,
  with `B = Nat.choose L 2`. At completion the bounded doubly-zero event is ambiguity
  (`SFrame.doublyZero_iff_ambiguous_of_complete`).

New here; Mathlib only.
-/
import TwoPointOod.Core
import Mathlib.Data.Finset.Powerset

set_option linter.unusedSectionVars false

namespace TwoPointOod
noncomputable section
open scoped BigOperators Classical

/-! ## Generalized flag-machine bounds
The flag-level statements fix the leaf payoff to be exactly an indicator. The
variants below only require the payoff to be bounded by that indicator, which is
what a transfer from a finer (semantic) state needs. They are proved from the same
lemmas and specialise to the flag-level statements. -/

section General
variable {F R P : Type*} {N B : ℕ} [Fintype R] [DecidableEq R]
  [Fintype F] [Nonempty F] [DecidableEq F]
variable (arity : R → ℕ)

theorem T1_predictable_le {term : World F R P N B → ℝ → Prop}
    (hterm : ∀ s v, term s v → v ≤ indicator (globalBad s)) {Q : ℕ} {a c : ℝ}
    (h : Run arity term (fun _ x => x.charge) (emptyWorld : World F R P N B) Q a c) :
    a ≤ min 1 c := by
  apply le_min (h.unit (fun s v hv => (hterm s v hv).trans (indicator_le_one _)))
  have hb := h.bound W (fun s v hv => (hterm s v hv).trans (global_indicator_W s))
    (fun z => le_of_eq (zero_W arity z)) (fun x => fresh_W x)
  simpa [W, phiAt, emptyWorld] using hb

theorem T1_le {term : World F R P N B → ℝ → Prop}
    (hterm : ∀ s v, term s v → v ≤ indicator (globalBad s)) {Q : ℕ} {a c : ℝ}
    (h : Run arity term (fun _ x => x.charge) (emptyWorld : World F R P N B) Q a c) :
    a ≤ min 1 ((Q : ℝ) * B * N / (Fintype.card F : ℝ)^2) := by
  have hc := h.cost_cap ((B : ℝ) * (N / (Fintype.card F : ℝ)^2)) (by positivity)
    (fun x => x.charge_cap)
  have h1 := T1_predictable_le arity hterm h
  apply le_min ((le_min_iff.mp h1).1)
  calc
    a ≤ c := (le_min_iff.mp h1).2
    _ ≤ _ := hc
    _ = _ := by ring

theorem root_bound_le (r : R) {term : World F R P N B → ℝ → Prop}
    (hterm : ∀ s v, term s v → v ≤ indicator (rootBad s r))
    {w : World F R P N B} {Q : ℕ} {a c : ℝ}
    (h : Run arity term (fun _ _ => 0) w Q a c) : a ≤ min 1 (V r w) := by
  have hc := h.cost_cap 0 le_rfl (fun _ => le_rfl)
  apply le_min (h.unit (fun s v hv => (hterm s v hv).trans (indicator_le_one _)))
  have hb := h.bound (V r) (fun s v hv => (hterm s v hv).trans (root_indicator_V r s))
    (fun z => zero_V arity r z) (fun x => by simpa using fresh_V r x)
  simp at hc
  linarith

/-- T3 with an arbitrary leaf payoff that is a probability bounded by the
completion supermartingale of some (leaf-chosen) root. -/
theorem T3_le {vt : World F R P N B → ℝ → Prop}
    (hvt : ∀ s v, vt s v → v ≤ 1 ∧ ∃ r, v ≤ V r s) {Q : ℕ} {a c : ℝ}
    (h : Run arity vt (fun _ x => x.charge) (emptyWorld : World F R P N B) Q a c) :
    a ≤ min 1 ((B : ℝ) * ((N : ℝ)*Q + (N : ℝ)^2) / (Fintype.card F : ℝ)^2) := by
  let C := reserveCost (F := F) (N := N) (B := B)
  have hleaf : ∀ (s : World F R P N B) (v : ℝ), vt s v → v ≤ W s + C := by
    intro s v hv
    obtain ⟨r, hr⟩ := (hvt s v hv).2
    exact hr.trans (V_le_W_reserve s r)
  have hw := h.bound (fun s => W s + C) hleaf
    (fun z => by rw [zero_W arity z])
    (fun x => by
      rw [avg_add, avg_const]
      linarith [fresh_W x])
  have hc := h.cost_cap ((B : ℝ) * (N / (Fintype.card F : ℝ)^2)) (by positivity)
    (fun x => x.charge_cap)
  apply le_min (h.unit (fun s v hv => (hvt s v hv).1))
  have hW0 : W (emptyWorld : World F R P N B) = 0 := by simp [W, phiAt, emptyWorld]
  rw [hW0, zero_add] at hw
  calc
    a ≤ C + c := hw
    _ ≤ C + (Q : ℝ)*((B : ℝ)*(N/(Fintype.card F : ℝ)^2)) := by linarith
    _ = _ := by unfold C reserveCost; ring

end General

/-! ## Polynomial experiment state -/

theorem coordinateAffine_sub {F I : Type*} [Field F] [DecidableEq I]
    {g h : (I → F) → F} (hg : CoordinateAffine g) (hh : CoordinateAffine h) :
    CoordinateAffine (fun z => g z - h z) := by
  intro z j x
  show g (Function.update z j x) - h (Function.update z j x) =
    (g (Function.update z j 0) - h (Function.update z j 0)) +
      x * ((g (Function.update z j 1) - h (Function.update z j 1)) -
        (g (Function.update z j 0) - h (Function.update z j 0)))
  rw [hg z j x, hh z j x]
  ring

/-- One registered namespace of the experiment. `S` is the frozen envelope
of distinct candidate functions (a `Finset`, so distinct as functions), each
affine in every coordinate. `cache k` is the partial assignment of point `k`.
The arity `n` and the envelope `S` never change after registration. -/
structure SFrame (F : Type*) [Field F] (N L : ℕ) where
  n : ℕ
  npos : 1 ≤ n
  ncap : n ≤ N
  S : Finset ((Fin n → F) → F)
  Scap : S.card ≤ L
  affine : ∀ g ∈ S, CoordinateAffine g
  cache : Bool → Fin n → Option F

abbrev SWorld (F R : Type*) [Field F] (N L : ℕ) := R → Option (SFrame F N L)

/-- Members of an index set agree on every completion of the cache `c`. -/
def PairDeadC {F : Type*} {n : ℕ} (cand : ℕ → (Fin n → F) → F) (p : Finset ℕ)
    (c : Fin n → Option F) : Prop :=
  ∀ z, Consistent c z → ∀ i ∈ p, ∀ j ∈ p, cand i z = cand j z

/-- For a two-element index set, agreement is zero-restriction of the
difference of the two candidates. -/
theorem pairDeadC_pair_iff {F : Type*} [Field F] {n : ℕ} (cand : ℕ → (Fin n → F) → F)
    {i j : ℕ} (c : Fin n → Option F) :
    PairDeadC cand {i, j} c ↔ ZeroRestricted (fun z => cand i z - cand j z) c := by
  constructor
  · intro h z hz
    have hij := h z hz i (by simp) j (by simp)
    show cand i z - cand j z = 0
    rw [hij, sub_self]
  · intro h z hz a ha b hb
    have hij : cand i z = cand j z := sub_eq_zero.mp (h z hz)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hij]

/-- Number of unexposed coordinates of a partial assignment. -/
def countNone {F : Type*} {n : ℕ} (c : Fin n → Option F) : ℕ :=
  (Finset.univ.filter fun j => c j = none).card

theorem countNone_le {F : Type*} {n : ℕ} (c : Fin n → Option F) : countNone c ≤ n := by
  unfold countNone
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem countNone_none {F : Type*} (n : ℕ) : countNone (fun _ : Fin n => (none : Option F)) = n := by
  simp [countNone]

theorem countNone_pos {F : Type*} {n : ℕ} {c : Fin n → Option F} {j : Fin n} (hf : c j = none) :
    1 ≤ countNone c := by
  unfold countNone
  exact Finset.card_pos.mpr ⟨j, by simp [hf]⟩

theorem countNone_update {F : Type*} {n : ℕ} {c : Fin n → Option F} {j : Fin n}
    (hf : c j = none) (a : F) : countNone (Function.update c j (some a)) = countNone c - 1 := by
  unfold countNone
  have hmem : j ∈ Finset.univ.filter (fun i => c i = none) := by simp [hf]
  rw [← Finset.card_erase_of_mem hmem]
  congr 1
  ext i
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

namespace SFrame
variable {F : Type*} [Field F] {N L : ℕ}

/-- Registration state: empty caches at both points. -/
def birth (n : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) (S : Finset ((Fin n → F) → F))
    (hS : S.card ≤ L) (haff : ∀ g ∈ S, CoordinateAffine g) : SFrame F N L :=
  ⟨n, hn, hN, S, hS, haff, fun _ _ => none⟩

/-- Insert the uniformly sampled answer `a` at coordinate `j` of point `k`. -/
def answer (f : SFrame F N L) (k : Bool) (j : Fin f.n) (a : F) : SFrame F N L :=
  { f with cache := Function.update f.cache k (Function.update (f.cache k) j (some a)) }

/-- Frozen enumeration of the envelope (fixed by `S`, hence fixed forever). -/
def cand (f : SFrame F N L) (i : ℕ) : (Fin f.n → F) → F :=
  if h : i < f.S.card then (f.S.equivFin.symm ⟨i, h⟩).1 else 0

/-- Frozen enumeration of unordered candidate pairs: two-element index sets. -/
def pairsOf (f : SFrame F N L) : Finset (Finset ℕ) :=
  (Finset.range f.S.card).powersetCard 2

/-- A pair is zero-restricted ("dead") at point `k`: its members agree on
every completion of the current partial assignment. -/
def PairDead (f : SFrame F N L) (p : Finset ℕ) (k : Bool) : Prop :=
  PairDeadC f.cand p (f.cache k)

/-- Number of unexposed coordinates of point `k`. -/
def remainingOf (f : SFrame F N L) (k : Bool) : ℕ := countNone (f.cache k)

/-- Doubly-zero witness: one pair of distinct envelope members is
zero-restricted at both points. -/
def DoublyZero (f : SFrame F N L) : Prop :=
  ∃ g ∈ f.S, ∃ h ∈ f.S, g ≠ h ∧ ∀ k, ZeroRestricted (fun z => g z - h z) (f.cache k)

/-- Ambiguity of a completed namespace. -/
def Ambiguous (f : SFrame F N L) : Prop :=
  ∃ z : Bool → Fin f.n → F, (∀ k j, f.cache k j = some (z k j)) ∧
    ∃ g ∈ f.S, ∃ h ∈ f.S, g ≠ h ∧ g (z false) = h (z false) ∧ g (z true) = h (z true)

@[simp] theorem answer_n (f : SFrame F N L) (k : Bool) (j : Fin f.n) (a : F) :
    (f.answer k j a).n = f.n := rfl

@[simp] theorem answer_S (f : SFrame F N L) (k : Bool) (j : Fin f.n) (a : F) :
    (f.answer k j a).S = f.S := rfl

theorem answer_cache_self (f : SFrame F N L) (k : Bool) (j : Fin f.n) (a : F) :
    (f.answer k j a).cache k = Function.update (f.cache k) j (some a) := by
  simp [answer]

theorem answer_cache_ne (f : SFrame F N L) {k t : Bool} (htk : t ≠ k) (j : Fin f.n)
    (a : F) : (f.answer k j a).cache t = f.cache t := by
  simp [answer, Function.update_of_ne htk]

theorem cand_answer (f : SFrame F N L) (k : Bool) (j : Fin f.n) (a : F) :
    (f.answer k j a).cand = f.cand := rfl

theorem pairsOf_answer (f : SFrame F N L) (k : Bool) (j : Fin f.n) (a : F) :
    (f.answer k j a).pairsOf = f.pairsOf := rfl

theorem cand_mem (f : SFrame F N L) {i : ℕ} (hi : i < f.S.card) : f.cand i ∈ f.S := by
  simp [cand, hi]

theorem cand_inj (f : SFrame F N L) {i j : ℕ} (hi : i < f.S.card) (hj : j < f.S.card)
    (h : f.cand i = f.cand j) : i = j := by
  simp only [cand, hi, hj, dite_eq_left] at h
  have := f.S.equivFin.symm.injective (Subtype.ext h)
  simpa using this

theorem cand_surj (f : SFrame F N L) {g} (hg : g ∈ f.S) :
    ∃ i, ∃ _ : i < f.S.card, f.cand i = g := by
  refine ⟨(f.S.equivFin ⟨g, hg⟩).1, (f.S.equivFin ⟨g, hg⟩).2, ?_⟩
  simp [cand]

theorem card_pairsOf (f : SFrame F N L) : f.pairsOf.card = Nat.choose f.S.card 2 := by
  simp [pairsOf, Finset.card_powersetCard]

theorem pairsOf_card_le (f : SFrame F N L) : f.pairsOf.card ≤ Nat.choose L 2 := by
  rw [card_pairsOf]; exact Nat.choose_le_choose 2 f.Scap

theorem mem_pairsOf {f : SFrame F N L} {p : Finset ℕ} :
    p ∈ f.pairsOf ↔ ∃ i j, i ≠ j ∧ i < f.S.card ∧ j < f.S.card ∧ p = {i, j} := by
  constructor
  · intro hp
    simp only [pairsOf, Finset.mem_powersetCard] at hp
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hp.2
    refine ⟨i, j, hij, ?_, ?_, rfl⟩
    · exact Finset.mem_range.mp (hp.1 (by simp))
    · exact Finset.mem_range.mp (hp.1 (by simp))
  · rintro ⟨i, j, hij, hi, hj, rfl⟩
    simp only [pairsOf, Finset.mem_powersetCard]
    refine ⟨?_, Finset.card_pair hij⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simpa using ‹_›

/-- For a two-element index set, pair deadness is exactly zero-restriction of
the difference of the two enumerated candidates. -/
theorem pairDead_pair_iff (f : SFrame F N L) {i j : ℕ} (k : Bool) :
    f.PairDead {i, j} k ↔ ZeroRestricted (fun z => f.cand i z - f.cand j z) (f.cache k) :=
  pairDeadC_pair_iff f.cand (f.cache k)

theorem pairDead_answer_self (f : SFrame F N L) (k : Bool) (j : Fin f.n) (a : F)
    (p : Finset ℕ) :
    (f.answer k j a).PairDead p k ↔ PairDeadC f.cand p (Function.update (f.cache k) j (some a)) := by
  show PairDeadC f.cand p ((f.answer k j a).cache k) ↔ _
  rw [answer_cache_self]

theorem pairDead_answer_ne (f : SFrame F N L) {k t : Bool} (htk : t ≠ k) (j : Fin f.n) (a : F)
    (p : Finset ℕ) : (f.answer k j a).PairDead p t ↔ f.PairDead p t := by
  show PairDeadC f.cand p ((f.answer k j a).cache t) ↔ PairDeadC f.cand p (f.cache t)
  rw [answer_cache_ne f htk]

/-- Zero-restriction persists when a fresh coordinate is filled. -/
theorem pairDead_answer {f : SFrame F N L} {p : Finset ℕ} {k : Bool} {j : Fin f.n}
    (hf : f.cache k j = none) (a : F) (t : Bool) (hd : f.PairDead p t) :
    (f.answer k j a).PairDead p t := by
  by_cases htk : t = k
  · subst htk
    rw [pairDead_answer_self]
    intro z hz
    apply hd z
    intro i b hi
    have hij : i ≠ j := by rintro rfl; rw [hf] at hi; cases hi
    apply hz i b
    rw [Function.update_of_ne hij]
    exact hi
  · exact (pairDead_answer_ne f htk j a p).mpr hd

theorem cand_affine (f : SFrame F N L) {i : ℕ} (hi : i < f.S.card) :
    CoordinateAffine (f.cand i) := f.affine _ (f.cand_mem hi)

theorem cand_sub_ne_zero (f : SFrame F N L) {i j : ℕ} (hij : i ≠ j) (hi : i < f.S.card)
    (hj : j < f.S.card) : (fun z => f.cand i z - f.cand j z) ≠ 0 := by
  intro h
  apply hij
  apply f.cand_inj hi hj
  funext z
  exact sub_eq_zero.mp (congrFun h z)

theorem remainingOf_le (f : SFrame F N L) (k : Bool) : f.remainingOf k ≤ f.n :=
  countNone_le _

theorem remainingOf_pos (f : SFrame F N L) {k : Bool} {j : Fin f.n}
    (hf : f.cache k j = none) : 1 ≤ f.remainingOf k := countNone_pos hf

theorem remainingOf_answer (f : SFrame F N L) {k : Bool} {j : Fin f.n}
    (hf : f.cache k j = none) (a : F) (t : Bool) :
    (f.answer k j a).remainingOf t = if t = k then f.remainingOf t - 1 else f.remainingOf t := by
  by_cases htk : t = k
  · subst htk
    rw [ite_eq_left rfl]
    unfold remainingOf
    rw [answer_cache_self]
    exact countNone_update hf a
  · rw [ite_eq_right htk]
    unfold remainingOf
    exact congrArg countNone (answer_cache_ne f htk j a)

/-- At completion the doubly-zero event is exactly ambiguity: both points fully exposed, two
distinct envelope members whose difference is zero-restricted at both points are two members
that agree at both points, and conversely. -/
theorem doublyZero_iff_ambiguous_of_complete (f : SFrame F N L) (z : Bool → Fin f.n → F)
    (hz : ∀ k j, f.cache k j = some (z k j)) : f.DoublyZero ↔ f.Ambiguous := by
  constructor
  · rintro ⟨g, hg, h, hh, hne, hzr⟩
    refine ⟨z, hz, g, hg, h, hh, hne, ?_, ?_⟩
    · exact sub_eq_zero.mp
        ((complete_iff (h := fun x => g x - h x) (z false) (hz false)).mp (hzr false))
    · exact sub_eq_zero.mp
        ((complete_iff (h := fun x => g x - h x) (z true) (hz true)).mp (hzr true))
  · rintro ⟨z', hz', g, hg, h, hh, hne, e0, e1⟩
    refine ⟨g, hg, h, hh, hne, fun k => ?_⟩
    apply (complete_iff (h := fun x => g x - h x) (z' k) (hz' k)).mpr
    cases k
    · exact sub_eq_zero.mpr e0
    · exact sub_eq_zero.mpr e1

end SFrame

/-! ## Abstraction to the flag machine -/

section Abstraction
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {N L : ℕ}

namespace SFrame

def absCache (f : SFrame F N L) : Bool → ℕ → Option F :=
  fun k j => if h : j < f.n then f.cache k ⟨j, h⟩ else none

/-- The flag-machine image. Flags of index sets outside the frozen pair
enumeration are always `false`. -/
def absFrame (f : SFrame F N L) : Frame F (Finset ℕ) N (Nat.choose L 2) where
  n := f.n
  npos := f.npos
  ncap := f.ncap
  pairs := f.pairsOf
  paircap := f.pairsOf_card_le
  cache := f.absCache
  remaining := f.remainingOf
  remaining_cap := f.remainingOf_le
  dead := fun p k => decide (p ∈ f.pairsOf ∧ f.PairDead p k)

/-- The cache/counter invariant `Frame.Counts` holds for every semantic state:
the flag-machine counter is the number of unexposed coordinates. -/
theorem absFrame_counts (f : SFrame F N L) : (absFrame f).Counts := by
  intro k
  show countNone (f.cache k) =
    ((Finset.range f.n).filter (fun j => f.absCache k j = none)).card
  unfold countNone
  apply Finset.card_bij (fun (j : Fin f.n) _ => j.val)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp [absCache, j.isLt, hj]
  · intro i _ j _ h
    exact Fin.ext h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    refine ⟨⟨b, hb.1⟩, ?_, rfl⟩
    simpa [absCache, hb.1] using hb.2

/-- Kill sets derived from the polynomials, chosen before the answer. -/
def killsOf (f : SFrame F N L) (k : Bool) (j : Fin f.n) (p : Finset ℕ) : Finset F :=
  if p ∈ f.pairsOf ∧ ¬ f.PairDead p k then
    Finset.univ.filter fun a => (f.answer k j a).PairDead p k
  else ∅

theorem killsOf_card (f : SFrame F N L) (k : Bool) (j : Fin f.n) :
    ∀ p ∈ (absFrame f).pairs, (f.killsOf k j p).card ≤ 1 := by
  intro p hp
  unfold killsOf
  split_ifs with h
  · obtain ⟨hp, hlive⟩ := h
    obtain ⟨i, i', hii', hi, hi', rfl⟩ := mem_pairsOf.mp hp
    have hlive' : ¬ ZeroRestricted (fun z => f.cand i z - f.cand i' z) (f.cache k) := by
      rwa [← pairDead_pair_iff]
    have hcard := semantic_kill_card (coordinateAffine_sub (f.cand_affine hi) (f.cand_affine hi'))
      hlive' j
    have heq : (Finset.univ.filter fun a => (f.answer k j a).PairDead {i, i'} k) =
        Finset.univ.filter fun a =>
          ZeroRestricted (fun z => f.cand i z - f.cand i' z) (Function.update (f.cache k) j (some a)) := by
      apply Finset.filter_congr
      intro a _
      rw [pairDead_answer_self, pairDeadC_pair_iff]
    rw [heq]
    exact hcard
  · simp

/-- Structural equality of flag-machine frames from their data fields. -/
theorem _root_.TwoPointOod.Frame.ext_data {P : Type*} {B : ℕ} {f g : Frame F P N B}
    (hn : f.n = g.n) (hp : f.pairs = g.pairs) (hc : f.cache = g.cache)
    (hr : f.remaining = g.remaining) (hd : f.dead = g.dead) : f = g := by
  cases f; cases g
  simp only at hn hp hc hr hd
  subst hn hp hc hr hd
  rfl

/-- One semantic answer is one flag-machine `record` step with the
polynomial-derived kill sets. -/
theorem absFrame_answer (f : SFrame F N L) {k : Bool} {j : Fin f.n}
    (hf : f.cache k j = none) (a : F) :
    absFrame (f.answer k j a) = (absFrame f).record k j.val (f.killsOf k j) a := by
  apply Frame.ext_data
  · rfl
  · rfl
  · funext t i
    show (if h : i < f.n then (f.answer k j a).cache t ⟨i, h⟩ else none) =
      (if t = k ∧ i = j.val then some a else (if h : i < f.n then f.cache t ⟨i, h⟩ else none))
    by_cases hi : i < f.n
    · rw [dite_eq_left hi, dite_eq_left hi]
      by_cases hti : t = k ∧ i = j.val
      · obtain ⟨rfl, rfl⟩ := hti
        rw [ite_eq_left ⟨rfl, rfl⟩, answer_cache_self]
        simp
      · rw [ite_eq_right hti]
        by_cases htk : t = k
        · subst htk
          have hij : (⟨i, hi⟩ : Fin f.n) ≠ j := by
            intro h; apply hti; exact ⟨rfl, by rw [← h]⟩
          rw [answer_cache_self]
          exact Function.update_of_ne hij _ _
        · rw [answer_cache_ne f htk]
          rfl
    · have hij : ¬ (t = k ∧ i = j.val) := by
        rintro ⟨-, rfl⟩; exact hi j.isLt
      rw [dite_eq_right hi, dite_eq_right hi, ite_eq_right hij]
  · funext t
    simp only [absFrame, Frame.record]
    exact remainingOf_answer f hf a t
  · funext p t
    simp only [absFrame, Frame.record, pairsOf_answer]
    by_cases htk : t = k
    · subst htk
      rw [ite_eq_left rfl]
      by_cases hp : p ∈ f.pairsOf
      · by_cases hd : f.PairDead p t
        · have hd' := pairDead_answer hf a t hd
          simp [hp, hd, hd']
        · simp [hp, hd, killsOf]
      · simp [hp, killsOf]
    · rw [ite_eq_right htk]
      congr 2
      exact propext (pairDead_answer_ne f htk j a p)

theorem absFrame_birth (n : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) (S : Finset ((Fin n → F) → F))
    (hS : S.card ≤ L) (haff : ∀ g ∈ S, CoordinateAffine g) :
    absFrame (birth n hn hN S hS haff) =
      Frame.birth n hn hN (birth n hn hN S hS haff).pairsOf
        (birth n hn hN S hS haff).pairsOf_card_le := by
  apply Frame.ext_data
  · rfl
  · rfl
  · funext k j
    simp [absFrame, absCache, Frame.birth, birth]
  · funext k
    exact countNone_none n
  · funext p k
    simp only [absFrame, Frame.birth, decide_eq_false_iff_not, not_and]
    intro hp hd
    obtain ⟨i, i', hii', hi, hi', rfl⟩ := mem_pairsOf.mp hp
    rw [pairDead_pair_iff] at hd
    exact empty_live ((birth n hn hN S hS haff).cand_sub_ne_zero hii' hi hi') hd

/-- The polynomial doubly-zero event is exactly the flag-machine one. -/
theorem doublyZero_iff (f : SFrame F N L) : f.DoublyZero ↔ (absFrame f).DoubleDead := by
  constructor
  · rintro ⟨g, hg, h, hh, hgh, hz⟩
    obtain ⟨i, hi, rfl⟩ := f.cand_surj hg
    obtain ⟨i', hi', rfl⟩ := f.cand_surj hh
    have hii' : i ≠ i' := by rintro rfl; exact hgh rfl
    have hp : ({i, i'} : Finset ℕ) ∈ f.pairsOf := mem_pairsOf.mpr ⟨i, i', hii', hi, hi', rfl⟩
    refine ⟨{i, i'}, hp, ?_, ?_⟩ <;>
      simp only [absFrame, decide_eq_true_eq] <;>
      exact ⟨hp, (pairDead_pair_iff f _).mpr (hz _)⟩
  · rintro ⟨p, hp, h0, h1⟩
    obtain ⟨i, i', hii', hi, hi', rfl⟩ := mem_pairsOf.mp hp
    simp only [absFrame, decide_eq_true_eq] at h0 h1
    refine ⟨f.cand i, f.cand_mem hi, f.cand i', f.cand_mem hi', ?_, ?_⟩
    · intro h; exact hii' (f.cand_inj hi hi' h)
    · intro k
      cases k
      · exact (pairDead_pair_iff f _).mp h0.2
      · exact (pairDead_pair_iff f _).mp h1.2

/-- Ambiguity implies the doubly-zero event (at completion they are equal:
`doublyZero_iff_ambiguous_of_complete`). -/
theorem ambiguous_doublyZero (f : SFrame F N L) (h : f.Ambiguous) : f.DoublyZero := by
  obtain ⟨z, hz, g, hg, h', hh, hne, e0, e1⟩ := h
  refine ⟨g, hg, h', hh, hne, fun k => ?_⟩
  apply (complete_iff (z k) (hz k)).mpr
  cases k
  · simp [e0]
  · simp [e1]

end SFrame

/-! ## Semantic worlds, transitions and runs -/

variable {R : Type*} [Fintype R] [DecidableEq R]

def sput (s : SWorld F R N L) (r : R) (f : SFrame F N L) : SWorld F R N L :=
  fun t => if t = r then some f else s t

def sEmpty : SWorld F R N L := fun _ => none

def absW (s : SWorld F R N L) : World F R (Finset ℕ) N (Nat.choose L 2) :=
  fun r => (s r).map SFrame.absFrame

theorem absW_sput (s : SWorld F R N L) (r : R) (f : SFrame F N L) :
    absW (sput s r f) = put (absW s) r (SFrame.absFrame f) := by
  funext t
  by_cases ht : t = r <;> simp [absW, sput, put, ht]

theorem absW_sEmpty : absW (sEmpty : SWorld F R N L) = emptyWorld := by
  funext t; simp [absW, sEmpty, emptyWorld]

variable (arity : R → ℕ)

/-- Zero-charge semantic steps: identity (cache hit, unrelated query,
abandonment, verifier bookkeeping) and nonanticipating registration of a
previously unregistered namespace with its frozen envelope. -/
inductive SZero : SWorld F R N L → SWorld F R N L → Prop
  | stay (s : SWorld F R N L) : SZero s s
  | register (s : SWorld F R N L) (r : R) (hn : 1 ≤ arity r) (hN : arity r ≤ N)
      (S : Finset ((Fin (arity r) → F) → F)) (hS : S.card ≤ L)
      (haff : ∀ g ∈ S, CoordinateAffine g) (hf : s r = none) :
      SZero s (sput s r (SFrame.birth (arity r) hn hN S hS haff))

/-- A fresh coordinate key `(r,k,j)` of a registered namespace. -/
structure SExposure (s : SWorld F R N L) where
  r : R
  f : SFrame F N L
  present : s r = some f
  k : Bool
  j : Fin f.n
  fresh : f.cache k j = none

namespace SExposure
variable {s : SWorld F R N L}

def next (x : SExposure s) (a : F) : SWorld F R N L := sput s x.r (x.f.answer x.k x.j a)

/-- The predictable charge `C(|S_r|,2) n_r / q^2`. -/
def charge (x : SExposure s) : ℝ :=
  (Nat.choose x.f.S.card 2 : ℝ) * (x.f.n / (Fintype.card F : ℝ)^2)

/-- The flag-machine exposure induced by a semantic exposure. -/
def toExp (x : SExposure s) : Exposure (absW s) where
  r := x.r
  f := SFrame.absFrame x.f
  present := by simp [absW, x.present]
  k := x.k
  j := x.j.val
  inRange := x.j.isLt
  fresh := by simp [SFrame.absFrame, SFrame.absCache, x.fresh]
  remaining_pos := SFrame.remainingOf_pos x.f x.fresh
  kills := x.f.killsOf x.k x.j
  killBound := SFrame.killsOf_card x.f x.k x.j

theorem toExp_next (x : SExposure s) (a : F) : x.toExp.next a = absW (x.next a) := by
  simp only [Exposure.next, toExp, next, absW_sput]
  rw [SFrame.absFrame_answer x.f x.fresh a]

theorem toExp_charge (x : SExposure s) : x.toExp.charge = x.charge := by
  simp only [Exposure.charge, toExp, charge, SFrame.absFrame, SFrame.card_pairsOf]

end SExposure

theorem SZero.toZero {s s' : SWorld F R N L} (z : SZero arity s s') :
    Zero arity (absW s) (absW s') := by
  cases z with
  | stay => exact Zero.stay _
  | register r hn hN S hS haff hf =>
    rw [absW_sput, SFrame.absFrame_birth]
    exact Zero.register _ r hn hN _ _ (by simp [absW, hf])

/-- Finite adaptive semantic experiment, mirroring `Run`. -/
inductive SRun (terminal : SWorld F R N L → ℝ → Prop)
    (cost : ∀ s : SWorld F R N L, SExposure s → ℝ) :
    SWorld F R N L → ℕ → ℝ → ℝ → Prop
  | leaf {s a} (h : terminal s a) : SRun terminal cost s 0 a 0
  | pad {s Q a c} (h : SRun terminal cost s Q a c) : SRun terminal cost s (Q+1) a c
  | zero {s s' Q a c} (z : SZero arity s s') (h : SRun terminal cost s' Q a c) :
      SRun terminal cost s Q a c
  | split {s Q a b c d p} (hp : 0 ≤ p) (hp' : p ≤ 1)
      (l : SRun terminal cost s Q a c) (r : SRun terminal cost s Q b d) :
      SRun terminal cost s Q (mix p a b) (mix p c d)
  | fresh {s Q} (x : SExposure s) (a c : F → ℝ)
      (branches : ∀ t, SRun terminal cost (x.next t) Q (a t) (c t)) :
      SRun terminal cost s (Q+1) (avg a) (cost s x + avg c)

/-- Every semantic run is a flag-machine run with the same payoff and cost. -/
theorem SRun.transfer {sterm : SWorld F R N L → ℝ → Prop}
    {aterm : World F R (Finset ℕ) N (Nat.choose L 2) → ℝ → Prop}
    (hterm : ∀ s v, sterm s v → aterm (absW s) v)
    {scost : ∀ s : SWorld F R N L, SExposure s → ℝ}
    {acost : ∀ w : World F R (Finset ℕ) N (Nat.choose L 2), Exposure w → ℝ}
    (hcost : ∀ s (x : SExposure s), scost s x = acost (absW s) x.toExp)
    {s : SWorld F R N L} {Q : ℕ} {a c : ℝ}
    (h : SRun arity sterm scost s Q a c) : Run arity aterm acost (absW s) Q a c := by
  induction h with
  | leaf h => exact Run.leaf (hterm _ _ h)
  | pad _ ih => exact Run.pad ih
  | zero z _ ih => exact Run.zero (z.toZero arity) ih
  | split hp hp' _ _ ih₁ ih₂ => exact Run.split hp hp' ih₁ ih₂
  | @fresh s Q x a c _ ih =>
    rw [hcost s x]
    exact Run.fresh x.toExp a c (fun t => by rw [x.toExp_next t]; exact ih t)

/-! ## Semantic events -/

def sRootBad (s : SWorld F R N L) (r : R) : Prop := ∃ f, s r = some f ∧ f.DoublyZero
def sGlobalBad (s : SWorld F R N L) : Prop := ∃ r, sRootBad s r
def sRootAmbiguous (s : SWorld F R N L) (r : R) : Prop := ∃ f, s r = some f ∧ f.Ambiguous
def sAmbiguous (s : SWorld F R N L) : Prop := ∃ r, sRootAmbiguous s r

theorem sRootBad_iff (s : SWorld F R N L) (r : R) : sRootBad s r ↔ rootBad (absW s) r := by
  constructor
  · rintro ⟨f, hf, hd⟩
    exact ⟨_, by simp [absW, hf], (SFrame.doublyZero_iff f).mp hd⟩
  · rintro ⟨f', hf', hd⟩
    cases hs : s r with
    | none => simp [absW, hs] at hf'
    | some f =>
      simp only [absW, hs, Option.map_some, Option.some.injEq] at hf'
      subst hf'
      exact ⟨f, hs, (SFrame.doublyZero_iff f).mpr hd⟩

theorem sGlobalBad_iff (s : SWorld F R N L) : sGlobalBad s ↔ globalBad (absW s) := by
  simp only [sGlobalBad, globalBad]
  exact exists_congr fun r => sRootBad_iff s r

theorem sRootAmbiguous_bad {s : SWorld F R N L} {r : R} (h : sRootAmbiguous s r) :
    sRootBad s r := by
  obtain ⟨f, hf, ha⟩ := h
  exact ⟨f, hf, f.ambiguous_doublyZero ha⟩

theorem sAmbiguous_bad {s : SWorld F R N L} (h : sAmbiguous s) : sGlobalBad s := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r, sRootAmbiguous_bad hr⟩

theorem indicator_mono {p p' : Prop} (h : p → p') : indicator p ≤ indicator p' := by
  unfold indicator
  by_cases hp : p
  · simp [hp, h hp]
  · by_cases hp' : p' <;> simp [hp, hp']

theorem indicator_congr {p p' : Prop} (h : p ↔ p') : indicator p = indicator p' := by
  unfold indicator; by_cases hp : p <;> simp [hp, h.mp]; simp_all

/-! ## Persistence and frozen-envelope invariants -/

/-- Registered namespaces are never reset or modified by zero-charge steps. -/
theorem SZero.frozen {s s' : SWorld F R N L} (z : SZero arity s s') {r : R}
    {f : SFrame F N L} (hf : s r = some f) : s' r = some f := by
  cases z with
  | stay => exact hf
  | register t hn hN S hS haff hnone =>
    have hrt : r ≠ t := by rintro rfl; rw [hnone] at hf; cases hf
    simp [sput, hrt, hf]

/-- A fresh answer changes only the queried namespace, and only by filling the
queried key; arity and envelope are untouched (`answer_n`, `answer_S`). -/
theorem SExposure.frozen {s : SWorld F R N L} (x : SExposure s) (a : F) {r : R}
    {f : SFrame F N L} (hf : s r = some f) :
    (x.next a) r = some (if r = x.r then x.f.answer x.k x.j a else f) := by
  by_cases hr : r = x.r
  · simp [SExposure.next, sput, hr]
  · simp [SExposure.next, sput, hr, hf]

/-- Exposed coordinates are never overwritten (persistent cache). -/
theorem SFrame.answer_cache_mono (f : SFrame F N L) {k : Bool} {j : Fin f.n}
    (hf : f.cache k j = none) (a : F) {t : Bool} {i : Fin f.n} {b : F}
    (hb : f.cache t i = some b) : (f.answer k j a).cache t i = some b := by
  by_cases htk : t = k
  · subst htk
    have hij : i ≠ j := by rintro rfl; rw [hf] at hb; cases hb
    rw [SFrame.answer_cache_self, Function.update_of_ne hij, hb]
  · rw [SFrame.answer_cache_ne f htk, hb]

/-- A doubly-zero pair is absorbing along every semantic step. -/
theorem SZero.bad_persists {s s' : SWorld F R N L} (z : SZero arity s s') {r : R}
    (h : sRootBad s r) : sRootBad s' r := by
  obtain ⟨f, hf, hd⟩ := h
  exact ⟨f, z.frozen arity hf, hd⟩

theorem SExposure.bad_persists {s : SWorld F R N L} (x : SExposure s) (a : F) {r : R}
    (h : sRootBad s r) : sRootBad (x.next a) r := by
  rw [sRootBad_iff] at h ⊢
  rw [← x.toExp_next a]
  obtain ⟨f, hf, hd⟩ := h
  by_cases hr : r = x.toExp.r
  · subst hr
    rw [x.toExp.present] at hf
    cases hf
    refine ⟨x.toExp.f.record x.toExp.k x.toExp.j x.toExp.kills a, by simp [Exposure.next, put], ?_⟩
    exact Frame.doubleDead_persists _ hd _ _ _ _
  · exact ⟨f, by simp [Exposure.next, put, hr, hf], hd⟩

/-- A cached key cannot be re-exposed: every semantic exposure is fresh, and
afterwards the key holds the sampled answer. -/
theorem SExposure.next_cache {s : SWorld F R N L} (x : SExposure s) (a : F) :
    (x.next a) x.r = some (x.f.answer x.k x.j a) ∧
      (x.f.answer x.k x.j a).cache x.k x.j = some a := by
  refine ⟨by simp [SExposure.next, sput], ?_⟩
  rw [SFrame.answer_cache_self]; simp

/-- Coordinate `i` of point `k` in namespace `r` is cached with value `b`. -/
def sCached (s : SWorld F R N L) (r : R) (k : Bool) (i : ℕ) (b : F) : Prop :=
  ∃ f, s r = some f ∧ f.absCache k i = some b

/-- Cache hits are stable across registrations: a repeat returns the stored value. -/
theorem SZero.cached_persists {s s' : SWorld F R N L} (z : SZero arity s s') {r : R} {k : Bool}
    {i : ℕ} {b : F} (h : sCached s r k i b) : sCached s' r k i b := by
  obtain ⟨f, hf, hc⟩ := h
  exact ⟨f, z.frozen arity hf, hc⟩

/-- Cache hits are stable across fresh answers (in the same or any other
namespace): no transition re-samples or overwrites a cached coordinate. -/
theorem SExposure.cached_persists {s : SWorld F R N L} (x : SExposure s) (a : F) {r : R}
    {k : Bool} {i : ℕ} {b : F} (h : sCached s r k i b) : sCached (x.next a) r k i b := by
  obtain ⟨f, hf, hc⟩ := h
  by_cases hr : r = x.r
  · subst hr
    rw [x.present] at hf
    cases hf
    refine ⟨x.f.answer x.k x.j a, (x.next_cache a).1, ?_⟩
    unfold SFrame.absCache at hc ⊢
    by_cases hi : i < x.f.n
    · rw [dite_eq_left hi] at hc
      exact (dite_eq_left hi).trans (x.f.answer_cache_mono x.fresh a hc)
    · rw [dite_eq_right hi] at hc; cases hc
  · exact ⟨f, by rw [x.frozen a hf, ite_eq_right hr], hc⟩

/-- Fresh exposures never target a cached coordinate (the `fresh` field), so a
cache hit is never re-randomized and never charged as a fresh query. -/
theorem SExposure.not_cached {s : SWorld F R N L} (x : SExposure s) (b : F) :
    ¬ sCached s x.r x.k x.j.val b := by
  rintro ⟨f, hf, hc⟩
  rw [x.present] at hf
  cases hf
  unfold SFrame.absCache at hc
  rw [dite_eq_left x.j.isLt] at hc
  rw [x.fresh] at hc
  cases hc

/-- Registration can never reset or replace an existing namespace: every `SZero`
step preserves an existing frame verbatim. -/
theorem SZero.no_reset {s s' : SWorld F R N L} (z : SZero arity s s') {r : R}
    {f : SFrame F N L} (hf : s r = some f) : s' r = some f := z.frozen arity hf

/-! ## T1, T2, T3 for the polynomial experiment -/

def sRootTerminal (r : R) (s : SWorld F R N L) (a : ℝ) : Prop := a = indicator (sRootBad s r)
def sGlobalTerminal (s : SWorld F R N L) (a : ℝ) : Prop := a = indicator (sGlobalBad s)
def sAmbiguityTerminal (s : SWorld F R N L) (a : ℝ) : Prop := a = indicator (sAmbiguous s)
def sRootAmbiguityTerminal (r : R) (s : SWorld F R N L) (a : ℝ) : Prop :=
  a = indicator (sRootAmbiguous s r)

/-- T1 (predictable form): the probability that any namespace ever acquires a
doubly-zero pair (in particular, any completed namespace is ambiguous) is at
most the expected sum of the charges `C(|S_r|,2) n_r / q^2` over fresh
coordinate exposures. -/
theorem semantic_T1_predictable {term : SWorld F R N L → ℝ → Prop}
    (hterm : ∀ s v, term s v → v ≤ indicator (sGlobalBad s)) {Q : ℕ} {a c : ℝ}
    (h : SRun arity term (fun _ x => x.charge) (sEmpty : SWorld F R N L) Q a c) :
    a ≤ min 1 c := by
  have h' := h.transfer arity (aterm := fun w v => v ≤ indicator (globalBad w))
    (fun s v hv => (hterm s v hv).trans (le_of_eq (indicator_congr (sGlobalBad_iff s))))
    (acost := fun _ x => x.charge) (fun s x => (x.toExp_charge).symm)
  rw [absW_sEmpty] at h'
  exact T1_predictable_le arity (fun _ _ hv => hv) h'

/-- T1: with `Q` a pathwise cap on fresh coordinate exposures (adversary and
verifier together), `Pr ≤ min(1, Q·C(L,2)·N/q^2)`. -/
theorem semantic_T1 {term : SWorld F R N L → ℝ → Prop}
    (hterm : ∀ s v, term s v → v ≤ indicator (sGlobalBad s)) {Q : ℕ} {a c : ℝ}
    (h : SRun arity term (fun _ x => x.charge) (sEmpty : SWorld F R N L) Q a c) :
    a ≤ min 1 ((Q : ℝ) * (Nat.choose L 2) * N / (Fintype.card F : ℝ)^2) := by
  have h' := h.transfer arity (aterm := fun w v => v ≤ indicator (globalBad w))
    (fun s v hv => (hterm s v hv).trans (le_of_eq (indicator_congr (sGlobalBad_iff s))))
    (acost := fun _ x => x.charge) (fun s x => (x.toExp_charge).symm)
  rw [absW_sEmpty] at h'
  exact T1_le arity (fun _ _ hv => hv) h'

/-- T1 for the ambiguity event of completed namespaces. -/
theorem semantic_T1_ambiguity {Q : ℕ} {a c : ℝ}
    (h : SRun arity sAmbiguityTerminal (fun _ x => x.charge) (sEmpty : SWorld F R N L) Q a c) :
    a ≤ min 1 ((Q : ℝ) * (Nat.choose L 2) * N / (Fintype.card F : ℝ)^2) :=
  semantic_T1 arity (fun s v hv => by rw [hv]; exact indicator_mono sAmbiguous_bad) h

/-- Per-root bound from any state, through the product supermartingale. -/
theorem semantic_root_bound (r : R) {term : SWorld F R N L → ℝ → Prop}
    (hterm : ∀ s v, term s v → v ≤ indicator (sRootBad s r))
    {s : SWorld F R N L} {Q : ℕ} {a c : ℝ}
    (h : SRun arity term (fun _ _ => 0) s Q a c) : a ≤ min 1 (V r (absW s)) := by
  have h' := h.transfer arity (aterm := fun w v => v ≤ indicator (rootBad w r))
    (fun s v hv => (hterm s v hv).trans (le_of_eq (indicator_congr (sRootBad_iff s r))))
    (acost := fun _ _ => 0) (fun _ _ => rfl)
  exact root_bound_le arity r (fun _ _ hv => hv) h'

/-- T2 at birth: conditional on the history immediately after registration
(before the first exposure of `r`), the probability that `r` ever acquires a
doubly-zero pair is at most `C(|S_r|,2)·n_r^2/q^2`. -/
theorem semantic_T2_birth (r : R) {term : SWorld F R N L → ℝ → Prop}
    (hterm : ∀ s v, term s v → v ≤ indicator (sRootBad s r))
    {s : SWorld F R N L} {Q : ℕ} {a c : ℝ}
    (hn : 1 ≤ arity r) (hN : arity r ≤ N) (S : Finset ((Fin (arity r) → F) → F))
    (hS : S.card ≤ L) (haff : ∀ g ∈ S, CoordinateAffine g)
    (hb : s r = some (SFrame.birth (arity r) hn hN S hS haff))
    (h : SRun arity term (fun _ _ => 0) s Q a c) :
    a ≤ min 1 ((Nat.choose S.card 2 : ℝ) * ((arity r : ℝ)/(Fintype.card F : ℝ))^2) := by
  have h1 := semantic_root_bound arity r hterm h
  have hV : V r (absW s) = (Nat.choose S.card 2 : ℝ) * ((arity r : ℝ)/(Fintype.card F : ℝ))^2 := by
    simp only [V, absW, hb, Option.map_some]
    rw [SFrame.absFrame_birth, Frame.psi_birth, SFrame.card_pairsOf]
    rfl
  rwa [hV] at h1

/-- Verifier completion terminal: per adversary leaf, a selected root `r` and a
finite verifier continuation (same persistent cache, arbitrary schedule,
registration if fresh) whose payoff is bounded by `r`'s doubly-zero event. -/
def sVerifierTerminal (s : SWorld F R N L) (v : ℝ) : Prop :=
  ∃ (r : R) (term : SWorld F R N L → ℝ → Prop) (Q : ℕ) (c : ℝ),
    (∀ s' v', term s' v' → v' ≤ indicator (sRootBad s' r)) ∧
    SRun arity term (fun _ _ => 0) s Q v c

/-- T3: adversary exposes at most `Q` fresh coordinates (pathwise), then the
verifier completes a selected root. `Pr ≤ min(1, C(L,2)(N·Q + N^2)/q^2)`. -/
theorem semantic_T3 {Q : ℕ} {a c : ℝ}
    (h : SRun arity (sVerifierTerminal arity) (fun _ x => x.charge)
      (sEmpty : SWorld F R N L) Q a c) :
    a ≤ min 1 ((Nat.choose L 2 : ℝ) * ((N : ℝ)*Q + (N : ℝ)^2) / (Fintype.card F : ℝ)^2) := by
  have h' := h.transfer arity
    (aterm := fun w v => v ≤ 1 ∧ ∃ r, v ≤ V r w)
    (fun s v hv => by
      obtain ⟨r, term, Q', c', hterm, hr⟩ := hv
      have hb := semantic_root_bound arity r hterm hr
      exact ⟨(le_min_iff.mp hb).1, r, (le_min_iff.mp hb).2⟩)
    (acost := fun _ x => x.charge) (fun s x => (x.toExp_charge).symm)
  rw [absW_sEmpty] at h'
  exact T3_le arity (fun _ _ hv => hv) h'

end Abstraction


/-! ## Axiom checks -/

/-- info: 'TwoPointOod.SFrame.killsOf_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.SFrame.killsOf_card

/-- info: 'TwoPointOod.SFrame.absFrame_answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.SFrame.absFrame_answer

/-- info: 'TwoPointOod.SFrame.absFrame_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.SFrame.absFrame_counts

/-- info: 'TwoPointOod.SFrame.doublyZero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.SFrame.doublyZero_iff

/-- info: 'TwoPointOod.SFrame.doublyZero_iff_ambiguous_of_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.SFrame.doublyZero_iff_ambiguous_of_complete

/-- info: 'TwoPointOod.SRun.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.SRun.transfer

/-- info: 'TwoPointOod.SZero.no_reset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.SZero.no_reset

/-- info: 'TwoPointOod.SExposure.cached_persists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.SExposure.cached_persists

/-- info: 'TwoPointOod.SExposure.not_cached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.SExposure.not_cached

/-- info: 'TwoPointOod.SExposure.bad_persists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.SExposure.bad_persists

/-- info: 'TwoPointOod.semantic_T1_predictable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.semantic_T1_predictable

/-- info: 'TwoPointOod.semantic_T1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.semantic_T1

/-- info: 'TwoPointOod.semantic_T1_ambiguity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.semantic_T1_ambiguity

/-- info: 'TwoPointOod.semantic_root_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.semantic_root_bound

/-- info: 'TwoPointOod.semantic_T2_birth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.semantic_T2_birth

/-- info: 'TwoPointOod.semantic_T3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.semantic_T3

end
end TwoPointOod
