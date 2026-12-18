/-
Part of this repository. MIT OR Apache-2.0; see AGENTS.md.

Two-point out-of-domain separation, the core. The single-coordinate kill lemma for a function
affine in each coordinate; the fractional potential Φ and the product potential Ψ of one candidate
pair and their drift under one fresh coordinate; the labeled flag machine of a finite adaptive
experiment (persistent namespaces, frozen pair envelopes, one shared coordinate cache); its finite
evaluation derivations `Run` (uniform fresh answers, finite mixtures, zero-cost steps, padding);
and the flag-level bounds T1, T2, T3. `coupling_union` composes a separate, symbolic
extraction-failure term. The polynomial experiment and its transfer to this machine are
`TwoPointOod.Semantic`. New here; Mathlib only.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option linter.unusedSectionVars false

namespace TwoPointOod

open scoped BigOperators Classical
noncomputable section

/-! ## Field-generic restriction lemma
The index type enumerates the residual coefficient positions (or the Boolean
assignments of the remaining variables). `a + x*b` is the affine slice of a
multilinear restriction in the coordinate being sampled. -/

def Kills {F I : Type*} [Field F] (a b : I → F) (x : F) : Prop :=
  ∀ i, a i + x * b i = 0

theorem kill_unique {F I : Type*} [Field F] {a b : I → F}
    (hlive : ¬ (a = 0 ∧ b = 0)) {x y : F}
    (hx : Kills a b x) (hy : Kills a b y) : x = y := by
  by_contra hxy
  have hb : b = 0 := by
    funext i
    have he : (x - y) * b i = 0 := by
      calc
        (x - y) * b i = (a i + x * b i) - (a i + y * b i) := by ring
        _ = 0 := by rw [hx i, hy i, sub_self]
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hxy)
  have ha : a = 0 := by
    funext i
    simpa [hb] using hx i
  exact hlive ⟨ha, hb⟩

/-- At most one uniform field element can kill a nonzero affine slice. -/
theorem kill_card_le_one {F I : Type*} [Field F] [Fintype F]
    (a b : I → F) (hlive : ¬ (a = 0 ∧ b = 0)) :
    (Finset.univ.filter fun x : F => Kills a b x).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  exact kill_unique hlive (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2

/-! ### Semantic restriction adapter: affine functions on a finite coordinate set.
A multilinear polynomial function satisfies `CoordinateAffine`. The following
proof uses this property explicitly, instead of importing a particular PCS
polynomial representation. -/

def Consistent {F I : Type*} (c : I → Option F) (z : I → F) : Prop :=
  ∀ i a, c i = some a → z i = a

def ZeroRestricted {F I : Type*} [Field F] (h : (I → F) → F)
    (c : I → Option F) : Prop := ∀ z, Consistent c z → h z = 0

def CoordinateAffine {F I : Type*} [Field F] [DecidableEq I]
    (h : (I → F) → F) : Prop := ∀ z j x,
  h (Function.update z j x) = h (Function.update z j 0) +
    x * (h (Function.update z j 1) - h (Function.update z j 0))

theorem consistent_update {F I : Type*} [DecidableEq I] {c : I → Option F}
    {z : I → F} (hc : Consistent c z) (j : I) (x : F) :
    Consistent (Function.update c j (some x)) (Function.update z j x) := by
  intro i a hi
  by_cases hij : i = j
  · subst i
    simpa using hi
  · rw [Function.update_of_ne hij] at hi ⊢
    exact hc i a hi

theorem restriction_persists {F I : Type*} [Field F] [DecidableEq I]
    {c : I → Option F} {h : (I → F) → F} (hd : ZeroRestricted h c)
    (j : I) (hf : c j = none) (x : F) :
    ZeroRestricted h (Function.update c j (some x)) := by
  intro z hz
  apply hd z
  intro i a hi
  by_cases hij : i = j
  · subst i; rw [hf] at hi; contradiction
  · apply hz i a
    simpa [Function.update_of_ne hij] using hi

theorem empty_live {F I : Type*} [Field F] {h : (I → F) → F} (hne : h ≠ 0) :
    ¬ ZeroRestricted h (fun _ => none) := by
  intro hd
  apply hne
  funext z
  apply hd z
  intro i a hi
  contradiction

theorem complete_iff {F I : Type*} [Field F] {c : I → Option F}
    {h : (I → F) → F} (z : I → F) (hc : ∀ i, c i = some (z i)) :
    ZeroRestricted h c ↔ h z = 0 := by
  constructor
  · intro hd
    apply hd z
    intro i a hi
    exact Option.some.inj ((hc i).symm.trans hi)
  · intro hz w hw
    have he : w = z := funext fun i => hw i (z i) (hc i)
    simpa [he] using hz

/-- A live multilinear restriction has at most one killing assignment at
an arbitrary chosen coordinate. The residual index type is all completions
of the old cache; no ordering of exposed coordinates is used. -/
theorem semantic_kill_unique {F I : Type*} [Field F] [DecidableEq I]
    {h : (I → F) → F} (ha : CoordinateAffine h) {c : I → Option F}
    (hlive : ¬ ZeroRestricted h c) (j : I) {x y : F}
    (hx : ZeroRestricted h (Function.update c j (some x)))
    (hy : ZeroRestricted h (Function.update c j (some y))) : x = y := by
  let A : {z : I → F // Consistent c z} → F := fun z => h (Function.update z.1 j 0)
  let B : {z : I → F // Consistent c z} → F := fun z =>
    h (Function.update z.1 j 1) - h (Function.update z.1 j 0)
  have hAB : ¬ (A = 0 ∧ B = 0) := by
    rintro ⟨hA,hB⟩
    apply hlive
    intro z hz
    have hA0 := congrFun hA ⟨z,hz⟩
    have hB0 := congrFun hB ⟨z,hz⟩
    have he := ha z j (z j)
    rw [Function.update_eq_self] at he
    change h (Function.update z j 0) = 0 at hA0
    change h (Function.update z j 1) - h (Function.update z j 0) = 0 at hB0
    rw [hB0, hA0, mul_zero, add_zero] at he
    exact he
  apply kill_unique hAB
  · intro z
    have he := hx _ (consistent_update z.2 j x)
    rw [ha z.1 j x] at he
    exact he
  · intro z
    have he := hy _ (consistent_update z.2 j y)
    rw [ha z.1 j y] at he
    exact he

theorem semantic_kill_card {F I : Type*} [Field F] [Fintype F] [DecidableEq I]
    {h : (I → F) → F} (ha : CoordinateAffine h) {c : I → Option F}
    (hlive : ¬ ZeroRestricted h c) (j : I) :
    (Finset.univ.filter fun a : F => ZeroRestricted h (Function.update c j (some a))).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  exact semantic_kill_unique ha hlive j (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2

/-! ## Local potential arithmetic. No assumption m ≤ q. -/

def mix (p x y : ℝ) : ℝ := p * x + (1 - p) * y

def u (q : ℝ) (d : Bool) (m : ℝ) : ℝ := if d then 1 else m / q

def phi (q : ℝ) (d e : Bool) (m l : ℝ) : ℝ :=
  if d then (if e then 1 else l / q) else (if e then m / q else 0)

def psi (q : ℝ) (d e : Bool) (m l : ℝ) : ℝ := u q d m * u q e l

theorem mix_mono {p a b c d : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h₁ : a ≤ c) (h₂ : b ≤ d) : mix p a b ≤ mix p c d := by
  unfold mix
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ hp)
    (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hp'))

theorem mix_self (p x : ℝ) : mix p x x = x := by unfold mix; ring

theorem mix_add (p a b c d : ℝ) :
    mix p (a + b) (c + d) = mix p a c + mix p b d := by unfold mix; ring

theorem phi_nonneg {q m l : ℝ} (hq : 0 ≤ q) (hm : 0 ≤ m) (hl : 0 ≤ l)
    (d e : Bool) : 0 ≤ phi q d e m l := by
  cases d <;> cases e <;> simp [phi, div_nonneg, hq, hm, hl]

theorem u_nonneg {q m : ℝ} (hq : 0 ≤ q) (hm : 0 ≤ m) (d : Bool) :
    0 ≤ u q d m := by cases d <;> simp [u, div_nonneg, hq, hm]

theorem psi_nonneg {q m l : ℝ} (hq : 0 ≤ q) (hm : 0 ≤ m) (hl : 0 ≤ l)
    (d e : Bool) : 0 ≤ psi q d e m l :=
  mul_nonneg (u_nonneg hq hm d) (u_nonneg hq hl e)

theorem phi_swap (q m l : ℝ) (d e : Bool) :
    phi q d e m l = phi q e d l m := by cases d <;> cases e <;> rfl

theorem psi_swap (q m l : ℝ) (d e : Bool) :
    psi q d e m l = psi q e d l m := by unfold psi; ring

theorem psi_decomposition (q m l : ℝ) (d e : Bool) :
    psi q d e m l = phi q d e m l + (if d || e then 0 else (m / q) * (l / q)) := by
  cases d <;> cases e <;> simp [psi, phi, u]

theorem birth_phi (q n : ℝ) : phi q false false n n = 0 := rfl

theorem birth_psi (q n : ℝ) : psi q false false n n = (n / q)^2 := by
  simp [psi, u, pow_two]

theorem double_dead (q m l : ℝ) :
    phi q true true m l = 1 ∧ psi q true true m l = 1 := by simp [phi, psi, u]

/-- Expected live-factor after one fresh coordinate. `m-1` is the exact
remaining count; `p` is the probability of becoming zero-restricted. -/
theorem live_factor_drift {q p m : ℝ} (hq : 0 < q) (hp : 0 ≤ p)
    (hpq : p ≤ 1 / q) (hm : 1 ≤ m) :
    mix p 1 ((m - 1) / q) ≤ m / q := by
  have hrem : 0 ≤ (m - 1) / q := div_nonneg (sub_nonneg.mpr hm) hq.le
  calc
    mix p 1 ((m - 1) / q) = p + (m - 1) / q - p * ((m - 1) / q) := by
      unfold mix; ring
    _ ≤ p + (m - 1) / q := sub_le_self _ (mul_nonneg hp hrem)
    _ ≤ 1 / q + (m - 1) / q := by linarith
    _ = m / q := by ring

theorem phi_drift_left {q p m l N : ℝ} (hq : 0 < q) (hp : 0 ≤ p)
    (hpq : p ≤ 1 / q) (hm : 1 ≤ m) (hl : 0 ≤ l) (hlN : l ≤ N)
    (d e : Bool) :
    mix p (phi q true e (m-1) l) (phi q d e (m-1) l) ≤
      phi q d e m l + N / q^2 := by
  have hN : 0 ≤ N / q^2 := div_nonneg (hl.trans hlN) (sq_nonneg q)
  cases d
  · cases e
    · simp only [phi, Bool.false_eq_true, ite_false, ite_true, mix, mul_zero, add_zero, zero_add]
      calc
        p * (l / q) ≤ (1 / q) * (l / q) :=
          mul_le_mul_of_nonneg_right hpq (div_nonneg hl hq.le)
        _ = l / q^2 := by ring
        _ ≤ N / q^2 := div_le_div_of_nonneg_right hlN (sq_nonneg q)
    · simpa [phi] using (live_factor_drift hq hp hpq hm).trans (le_add_of_nonneg_right hN)
  · cases e <;> simp only [phi, Bool.false_eq_true, ite_true, ite_false, mix_self] <;>
      exact le_add_of_nonneg_right hN

theorem psi_drift_left {q p m l : ℝ} (hq : 0 < q) (hp : 0 ≤ p)
    (hpq : p ≤ 1 / q) (hm : 1 ≤ m) (hl : 0 ≤ l) (d e : Bool) :
    mix p (psi q true e (m-1) l) (psi q d e (m-1) l) ≤ psi q d e m l := by
  cases d
  · calc
      mix p (psi q true e (m-1) l) (psi q false e (m-1) l) =
          mix p 1 ((m-1)/q) * u q e l := by cases e <;> simp [mix, psi, u]; ring
      _ ≤ (m/q) * u q e l :=
          mul_le_mul_of_nonneg_right (live_factor_drift hq hp hpq hm) (u_nonneg hq.le hl e)
      _ = psi q false e m l := rfl
  · simp [psi, u, mix_self]

theorem phi_drift_right {q p m l N : ℝ} (hq : 0 < q) (hp : 0 ≤ p)
    (hpq : p ≤ 1 / q) (hl : 1 ≤ l) (hm : 0 ≤ m) (hmN : m ≤ N)
    (d e : Bool) :
    mix p (phi q d true m (l-1)) (phi q d e m (l-1)) ≤ phi q d e m l + N / q^2 := by
  rw [phi_swap q m (l-1) d true, phi_swap q m (l-1) d e, phi_swap q m l d e]
  exact phi_drift_left hq hp hpq hl hm hmN e d

theorem psi_drift_right {q p m l : ℝ} (hq : 0 < q) (hp : 0 ≤ p)
    (hpq : p ≤ 1 / q) (hl : 1 ≤ l) (hm : 0 ≤ m) (d e : Bool) :
    mix p (psi q d true m (l-1)) (psi q d e m (l-1)) ≤ psi q d e m l := by
  rw [psi_swap q m (l-1) d true, psi_swap q m (l-1) d e, psi_swap q m l d e]
  exact psi_drift_left hq hp hpq hl hm e d

theorem completion_reserve {q m l N : ℝ} (hq : 0 < q)
    (hm : 0 ≤ m) (hl : 0 ≤ l) (hmN : m ≤ N) (hlN : l ≤ N) (d e : Bool) :
    psi q d e m l ≤ phi q d e m l + (N / q)^2 := by
  rw [psi_decomposition]
  have h1 : 0 ≤ (N / q)^2 := sq_nonneg _
  have h2 : (m / q) * (l / q) ≤ (N / q)^2 := by
    rw [pow_two]
    exact mul_le_mul (div_le_div_of_nonneg_right hmN hq.le) (div_le_div_of_nonneg_right hlN hq.le)
      (div_nonneg hl hq.le) (div_nonneg (hm.trans hmN) hq.le)
  cases d <;> cases e <;> simp only [Bool.or_false, Bool.true_or, Bool.false_or, Bool.false_eq_true,
    ite_false, ite_true] <;> linarith

/-! ## Uniform finite expectations: no pairwise independence premise. -/

def avg {F : Type*} [Fintype F] (f : F → ℝ) : ℝ :=
  (∑ a, f a) / (Fintype.card F : ℝ)

theorem avg_mono {F : Type*} [Fintype F] {f g : F → ℝ} (h : ∀ a, f a ≤ g a) :
    avg f ≤ avg g := by
  unfold avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (Nat.cast_nonneg _)

theorem avg_const {F : Type*} [Fintype F] [Nonempty F] (c : ℝ) :
    avg (fun _ : F => c) = c := by
  have hq : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [avg, nsmul_eq_mul, hq]

theorem avg_add {F : Type*} [Fintype F] (f g : F → ℝ) :
    avg (fun a => f a + g a) = avg f + avg g := by
  simp [avg, Finset.sum_add_distrib, add_div]

theorem avg_over_pairs {F I : Type*} [Fintype F] (P : Finset I) (f : I → F → ℝ) :
    avg (fun a => ∑ i ∈ P, f i a) = ∑ i ∈ P, avg (f i) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [avg]
  | @insert i P hi ih =>
    simp only [Finset.sum_insert hi]
    rw [avg_add, ih]

theorem avg_binary {F : Type*} [Fintype F] [Nonempty F] [DecidableEq F]
    (K : Finset F) (x y : ℝ) :
    avg (fun a => if a ∈ K then x else y) =
      mix ((K.card : ℝ) / Fintype.card F) x y := by
  have hq : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h : (fun a : F => if a ∈ K then x else y) =
      fun a => (if a ∈ K then x - y else 0) + y := by
    funext a
    split_ifs <;> ring
  rw [h, avg_add, avg_const]
  have hs : (∑ a : F, if a ∈ K then x-y else 0) = (K.card : ℝ) * (x-y) := by
    rw [← Finset.sum_filter]
    simp [nsmul_eq_mul, mul_sub]
  rw [avg, hs, mix]
  ring

theorem kill_probability {F I : Type*} [Field F] [Fintype F]
    (a b : I → F) (hlive : ¬ (a = 0 ∧ b = 0)) :
    ((Finset.univ.filter fun x : F => Kills a b x).card : ℝ) / Fintype.card F ≤
      1 / (Fintype.card F : ℝ) := by
  classical
  exact div_le_div_of_nonneg_right (by exact_mod_cast kill_card_le_one a b hlive)
    (Nat.cast_nonneg _)

end
end TwoPointOod

namespace TwoPointOod
noncomputable section
open scoped BigOperators Classical

/-! ## Labeled flag machine (finite bounded experiment)
`R` ranges over the finitely many distinct namespace labels in a finite tree.
`P` identifies unordered candidate pairs, including their immutable semantics.
A registered frame keeps its pair envelope, cache and counters permanently.
The `kills` sets are computed before sampling; all pairs see the SAME answer.
The adapter from polynomial restrictions to this machine is `TwoPointOod.Semantic`.
-/

structure Frame (F P : Type*) (N B : ℕ) where
  n : ℕ
  npos : 1 ≤ n
  ncap : n ≤ N
  pairs : Finset P
  paircap : pairs.card ≤ B
  cache : Bool → ℕ → Option F
  remaining : Bool → ℕ
  remaining_cap : ∀ k, remaining k ≤ n
  dead : P → Bool → Bool

namespace Frame
variable {F P : Type*} {N B : ℕ}

def birth (n : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) (S : Finset P) (hS : S.card ≤ B) :
    Frame F P N B where
  n := n
  npos := hn
  ncap := hN
  pairs := S
  paircap := hS
  cache := fun _ _ => none
  remaining := fun _ => n
  remaining_cap := fun _ => le_rfl
  dead := fun _ _ => false

def record [DecidableEq F] (s : Frame F P N B) (k : Bool) (j : ℕ)
    (kills : P → Finset F) (a : F) : Frame F P N B :=
  { s with
    cache := fun t i => if t = k ∧ i = j then some a else s.cache t i
    remaining := fun t => if t = k then s.remaining t - 1 else s.remaining t
    remaining_cap := by
      intro t
      split_ifs
      · exact (Nat.sub_le _ _).trans (s.remaining_cap t)
      · exact s.remaining_cap t
    dead := fun i t => if t = k then s.dead i t || decide (a ∈ kills i) else s.dead i t }

/-- Cache/counter correspondence for the intended reachable states. -/
def Counts (s : Frame F P N B) : Prop :=
  ∀ k, s.remaining k = ((Finset.range s.n).filter (fun j => s.cache k j = none)).card

theorem birth_counts (n : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) (S : Finset P) (hS : S.card ≤ B) :
    (birth (F := F) n hn hN S hS).Counts := by
  intro k
  simp [birth]

theorem record_counts [DecidableEq F] (s : Frame F P N B) (hs : s.Counts)
    (k : Bool) (j : ℕ) (hj : j < s.n) (hf : s.cache k j = none)
    (kills : P → Finset F) (a : F) : (s.record k j kills a).Counts := by
  intro t
  by_cases htk : t = k
  · subst t
    have hjmem : j ∈ (Finset.range s.n).filter (fun i => s.cache k i = none) := by
      simp [hj, hf]
    have heq : (Finset.range s.n).filter (fun i => (s.record k j kills a).cache k i = none) =
        ((Finset.range s.n).filter (fun i => s.cache k i = none)).erase j := by
      ext i
      by_cases hij : i = j <;> simp [record, hij, Finset.mem_filter, Finset.mem_erase]
    have hrem : (s.record k j kills a).remaining k = s.remaining k - 1 := by simp [record]
    show (s.record k j kills a).remaining k =
      ((Finset.range s.n).filter (fun i => (s.record k j kills a).cache k i = none)).card
    rw [hrem, hs k, heq, Finset.card_erase_of_mem hjmem]
  · simpa [record, htk] using hs t

def pairPhi (q : ℝ) (s : Frame F P N B) (i : P) : ℝ :=
  phi q (s.dead i false) (s.dead i true) (s.remaining false) (s.remaining true)

def pairPsi (q : ℝ) (s : Frame F P N B) (i : P) : ℝ :=
  psi q (s.dead i false) (s.dead i true) (s.remaining false) (s.remaining true)

def totalPhi (q : ℝ) (s : Frame F P N B) : ℝ := ∑ i ∈ s.pairs, s.pairPhi q i

def totalPsi (q : ℝ) (s : Frame F P N B) : ℝ := ∑ i ∈ s.pairs, s.pairPsi q i

theorem phi_birth (q : ℝ) (n : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) (S : Finset P)
    (hS : S.card ≤ B) : (birth (F := F) n hn hN S hS).totalPhi q = 0 := by
  simp [birth, totalPhi, pairPhi, phi]

theorem psi_birth (q : ℝ) (n : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) (S : Finset P)
    (hS : S.card ≤ B) : (birth (F := F) n hn hN S hS).totalPsi q =
      (S.card : ℝ) * (n / q)^2 := by
  simp [birth, totalPsi, pairPsi, psi, u, nsmul_eq_mul, pow_two]

theorem totalPhi_nonneg (q : ℝ) (hq : 0 ≤ q) (s : Frame F P N B) : 0 ≤ s.totalPhi q := by
  apply Finset.sum_nonneg
  intro i _
  exact phi_nonneg hq (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ _

theorem totalPsi_nonneg (q : ℝ) (hq : 0 ≤ q) (s : Frame F P N B) : 0 ≤ s.totalPsi q := by
  apply Finset.sum_nonneg
  intro i _
  exact psi_nonneg hq (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ _

theorem reserve (q : ℝ) (hq : 0 < q) (s : Frame F P N B) :
    s.totalPsi q ≤ s.totalPhi q + B * ((N : ℝ)/q)^2 := by
  calc
    s.totalPsi q ≤ ∑ i ∈ s.pairs, (s.pairPhi q i + ((N : ℝ)/q)^2) := by
      apply Finset.sum_le_sum
      intro i _
      apply completion_reserve hq (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      · exact_mod_cast (s.remaining_cap false).trans s.ncap
      · exact_mod_cast (s.remaining_cap true).trans s.ncap
    _ = s.totalPhi q + (s.pairs.card : ℝ) * ((N : ℝ)/q)^2 := by
      simp [totalPhi, Finset.sum_add_distrib, nsmul_eq_mul]
    _ ≤ s.totalPhi q + B * ((N : ℝ)/q)^2 := by
      have hc : (s.pairs.card : ℝ) ≤ B := by exact_mod_cast s.paircap
      have h2 := mul_le_mul_of_nonneg_right hc (sq_nonneg ((N : ℝ)/q))
      linarith

/-- The semantic target at the flag layer: the SAME pair dead at both points. -/
def DoubleDead (s : Frame F P N B) : Prop :=
  ∃ i ∈ s.pairs, s.dead i false = true ∧ s.dead i true = true

theorem doubleDead_phi (q : ℝ) (hq : 0 ≤ q) (s : Frame F P N B)
    (h : s.DoubleDead) : 1 ≤ s.totalPhi q := by
  classical
  obtain ⟨i, hi, h0, h1⟩ := h
  have he : s.pairPhi q i = 1 := by simp [pairPhi, phi, h0, h1]
  rw [← he]
  refine Finset.single_le_sum ?_ hi
  exact fun j _ => phi_nonneg hq (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ _

theorem doubleDead_psi (q : ℝ) (hq : 0 ≤ q) (s : Frame F P N B)
    (h : s.DoubleDead) : 1 ≤ s.totalPsi q := by
  classical
  obtain ⟨i, hi, h0, h1⟩ := h
  have he : s.pairPsi q i = 1 := by simp [pairPsi, psi, u, h0, h1]
  rw [← he]
  refine Finset.single_le_sum ?_ hi
  exact fun j _ => psi_nonneg hq (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ _

theorem doubleDead_persists [DecidableEq F] (s : Frame F P N B) (h : s.DoubleDead)
    (k : Bool) (j : ℕ) (K : P → Finset F) (a : F) : (s.record k j K a).DoubleDead := by
  obtain ⟨i, hi, h0, h1⟩ := h
  refine ⟨i, hi, ?_, ?_⟩ <;> cases k <;> simp [record, h0, h1]

variable [Fintype F] [Nonempty F] [DecidableEq F]

/-- Uniform fresh answer, one common field element for all pairs. -/
theorem pair_drift (s : Frame F P N B) (k : Bool) (j : ℕ) (K : P → Finset F)
    (i : P) (hK : (K i).card ≤ 1) (hm : 1 ≤ s.remaining k) :
    let q : ℝ := Fintype.card F
    avg (fun a => (s.record k j K a).pairPhi q i) ≤ s.pairPhi q i + s.n/q^2 ∧
    avg (fun a => (s.record k j K a).pairPsi q i) ≤ s.pairPsi q i := by
  dsimp only
  let q : ℝ := Fintype.card F
  let p : ℝ := (K i).card / q
  have hq : 0 < q := by
    show (0 : ℝ) < (Fintype.card F : ℝ); exact_mod_cast Fintype.card_pos (α := F)
  have hp : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) hq.le
  have hpq : p ≤ 1/q := div_le_div_of_nonneg_right (by exact_mod_cast hK) hq.le
  have hm' : (1 : ℝ) ≤ s.remaining k := by exact_mod_cast hm
  have hs : ((s.remaining k - 1 : ℕ) : ℝ) = (s.remaining k : ℝ) - 1 := by
    rw [Nat.cast_sub hm]; norm_num
  cases k
  · have h1 : (fun a => (s.record false j K a).pairPhi q i) = fun a =>
        if a ∈ K i then phi q true (s.dead i true) ((s.remaining false : ℝ)-1) (s.remaining true)
        else phi q (s.dead i false) (s.dead i true) ((s.remaining false : ℝ)-1) (s.remaining true) := by
      funext a; by_cases ha : a ∈ K i <;> simp [record, pairPhi, ha, hs]
    have h2 : (fun a => (s.record false j K a).pairPsi q i) = fun a =>
        if a ∈ K i then psi q true (s.dead i true) ((s.remaining false : ℝ)-1) (s.remaining true)
        else psi q (s.dead i false) (s.dead i true) ((s.remaining false : ℝ)-1) (s.remaining true) := by
      funext a; by_cases ha : a ∈ K i <;> simp [record, pairPsi, ha, hs]
    change avg (fun a => (s.record false j K a).pairPhi q i) ≤ _ ∧
      avg (fun a => (s.record false j K a).pairPsi q i) ≤ _
    rw [h1, h2, avg_binary, avg_binary]
    exact ⟨phi_drift_left hq hp hpq hm' (Nat.cast_nonneg _)
      (by exact_mod_cast s.remaining_cap true) _ _, psi_drift_left hq hp hpq hm' (Nat.cast_nonneg _) _ _⟩
  · have h1 : (fun a => (s.record true j K a).pairPhi q i) = fun a =>
        if a ∈ K i then phi q (s.dead i false) true (s.remaining false) ((s.remaining true : ℝ)-1)
        else phi q (s.dead i false) (s.dead i true) (s.remaining false) ((s.remaining true : ℝ)-1) := by
      funext a; by_cases ha : a ∈ K i <;> simp [record, pairPhi, ha, hs]
    have h2 : (fun a => (s.record true j K a).pairPsi q i) = fun a =>
        if a ∈ K i then psi q (s.dead i false) true (s.remaining false) ((s.remaining true : ℝ)-1)
        else psi q (s.dead i false) (s.dead i true) (s.remaining false) ((s.remaining true : ℝ)-1) := by
      funext a; by_cases ha : a ∈ K i <;> simp [record, pairPsi, ha, hs]
    change avg (fun a => (s.record true j K a).pairPhi q i) ≤ _ ∧
      avg (fun a => (s.record true j K a).pairPsi q i) ≤ _
    rw [h1, h2, avg_binary, avg_binary]
    exact ⟨phi_drift_right hq hp hpq hm' (Nat.cast_nonneg _)
      (by exact_mod_cast s.remaining_cap false) _ _, psi_drift_right hq hp hpq hm' (Nat.cast_nonneg _) _ _⟩

theorem root_drift (s : Frame F P N B) (k : Bool) (j : ℕ) (K : P → Finset F)
    (hK : ∀ i ∈ s.pairs, (K i).card ≤ 1) (hm : 1 ≤ s.remaining k) :
    let q : ℝ := Fintype.card F
    avg (fun a => (s.record k j K a).totalPhi q) ≤ s.totalPhi q + s.pairs.card * (s.n/q^2) ∧
    avg (fun a => (s.record k j K a).totalPsi q) ≤ s.totalPsi q := by
  dsimp only
  constructor
  · change avg (fun a => ∑ i ∈ s.pairs, (s.record k j K a).pairPhi _ i) ≤ _
    rw [avg_over_pairs]
    calc
      _ ≤ ∑ i ∈ s.pairs, (s.pairPhi (Fintype.card F) i + s.n/(Fintype.card F : ℝ)^2) :=
        Finset.sum_le_sum fun i hi => (pair_drift s k j K i (hK i hi) hm).1
      _ = _ := by simp [totalPhi, Finset.sum_add_distrib, nsmul_eq_mul]
  · change avg (fun a => ∑ i ∈ s.pairs, (s.record k j K a).pairPsi _ i) ≤ _
    rw [avg_over_pairs]
    exact Finset.sum_le_sum fun i hi => (pair_drift s k j K i (hK i hi) hm).2

end Frame

section Worlds
variable {F R P : Type*} {N B : ℕ} [Fintype R] [DecidableEq R]
  [Fintype F] [Nonempty F] [DecidableEq F]

abbrev World (F R P : Type*) (N B : ℕ) := R → Option (Frame F P N B)

variable (arity : R → ℕ)

def put (w : World F R P N B) (r : R) (f : Frame F P N B) : World F R P N B :=
  fun t => if t = r then some f else w t

def phiAt (w : World F R P N B) (r : R) : ℝ :=
  match w r with | none => 0 | some f => f.totalPhi (Fintype.card F)

def W (w : World F R P N B) : ℝ := ∑ r, phiAt w r

def reserveCost : ℝ := (B : ℝ) * ((N : ℝ)/(Fintype.card F : ℝ))^2

def V (r : R) (w : World F R P N B) : ℝ :=
  match w r with
  | none => reserveCost (F := F) (N := N) (B := B)
  | some f => f.totalPsi (Fintype.card F)

/-- Zero-charge transitions. Cache hits, unrelated queries and abandonment
are `stay`; an existing root cannot be registered again. The tree may branch
on any previously known data, including the cached answer. -/
inductive Zero : World F R P N B → World F R P N B → Prop
  | stay (w : World F R P N B) : Zero w w
  | register (w : World F R P N B) (r : R) (hn : 1 ≤ arity r) (hN : arity r ≤ N)
      (S : Finset P) (hS : S.card ≤ B) (hf : w r = none) :
      Zero w (put w r (Frame.birth (arity r) hn hN S hS))

/-- A single fresh coordinate key. The envelope is not part of that key.
All fields here are chosen at a pre-answer node. `kills` may depend on the
whole previous transcript, but not on the answer `a` of this exposure. -/
structure Exposure (w : World F R P N B) where
  r : R
  f : Frame F P N B
  present : w r = some f
  k : Bool
  j : ℕ
  inRange : j < f.n
  fresh : f.cache k j = none
  remaining_pos : 1 ≤ f.remaining k
  kills : P → Finset F
  killBound : ∀ i ∈ f.pairs, (kills i).card ≤ 1

namespace Exposure
variable {w : World F R P N B}
def next (x : Exposure w) (a : F) : World F R P N B :=
  put w x.r (x.f.record x.k x.j x.kills a)
def charge (x : Exposure w) : ℝ := (x.f.pairs.card : ℝ) * (x.f.n / (Fintype.card F : ℝ)^2)

theorem charge_cap (x : Exposure w) : x.charge ≤ (B : ℝ) * (N / (Fintype.card F : ℝ)^2) := by
  apply mul_le_mul
  · exact_mod_cast x.f.paircap
  · exact div_le_div_of_nonneg_right (by exact_mod_cast x.f.ncap) (sq_nonneg _)
  · positivity
  · positivity

end Exposure

theorem zero_W {w w' : World F R P N B} (z : Zero arity w w') : W w' = W w := by
  cases z with
  | stay => rfl
  | register r hn hN S hS hf =>
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : t = r
    · subst t; simp [phiAt, put, hf, Frame.phi_birth]
    · simp [phiAt, put, ht]

theorem fresh_W {w : World F R P N B} (x : Exposure w) :
    avg (fun a => W (x.next a)) ≤ W w + x.charge := by
  classical
  change avg (fun a => ∑ t : R, phiAt (x.next a) t) ≤ _
  rw [avg_over_pairs Finset.univ]
  calc
    _ ≤ ∑ t : R, (phiAt w t + if t = x.r then x.charge else 0) := by
      apply Finset.sum_le_sum
      intro t _
      by_cases ht : t = x.r
      · subst t
        simpa [phiAt, Exposure.next, put, x.present, Exposure.charge] using
          (Frame.root_drift x.f x.k x.j x.kills x.killBound x.remaining_pos).1
      · simp [Exposure.next, put, phiAt, ht, avg_const]
    _ = _ := by simp [W, Finset.sum_add_distrib]

theorem birth_reserve (f : Frame F P N B) (h : f.totalPhi (Fintype.card F) = 0) :
    f.totalPsi (Fintype.card F) ≤ reserveCost (F := F) (N := N) (B := B) := by
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
  simpa [h, reserveCost] using Frame.reserve (Fintype.card F) hq f

theorem zero_V (r : R) {w w' : World F R P N B} (z : Zero arity w w') : V r w' ≤ V r w := by
  cases z with
  | stay => exact le_rfl
  | register t hn hN S hS hf =>
    by_cases ht : r = t
    · subst t
      simpa [V, put, hf] using birth_reserve (Frame.birth (F := F) (arity r) hn hN S hS)
        (Frame.phi_birth (F := F) (Fintype.card F) (arity r) hn hN S hS)
    · simp [V, put, ht]

theorem fresh_V (r : R) {w : World F R P N B} (x : Exposure w) :
    avg (fun a => V r (x.next a)) ≤ V r w := by
  by_cases hr : r = x.r
  · subst r
    simpa [V, Exposure.next, put, x.present] using
      (Frame.root_drift x.f x.k x.j x.kills x.killBound x.remaining_pos).2
  · simp [V, Exposure.next, put, hr, avg_const]

theorem phiAt_nonneg (w : World F R P N B) (r : R) : 0 ≤ phiAt w r := by
  unfold phiAt
  cases w r with
  | none => simp
  | some f => exact Frame.totalPhi_nonneg _ (Nat.cast_nonneg _) f

theorem W_nonneg (w : World F R P N B) : 0 ≤ W w :=
  Finset.sum_nonneg fun r _ => phiAt_nonneg w r

theorem V_le_W_reserve (w : World F R P N B) (r : R) :
    V r w ≤ W w + reserveCost (F := F) (N := N) (B := B) := by
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
  have hW : phiAt w r ≤ W w := Finset.single_le_sum (fun t _ => phiAt_nonneg w t) (Finset.mem_univ r)
  cases he : w r with
  | none =>
    have h0 := W_nonneg w
    rw [V, he]
    linarith
  | some f =>
    have h := Frame.reserve (Fintype.card F) hq f
    have hp : f.totalPhi (Fintype.card F) ≤ W w := by simpa [phiAt, he] using hW
    rw [V, he]
    unfold reserveCost
    linarith

def rootBad (w : World F R P N B) (r : R) : Prop :=
  ∃ f, w r = some f ∧ f.DoubleDead

def globalBad (w : World F R P N B) : Prop := ∃ r, rootBad w r

def indicator (p : Prop) : ℝ := if p then 1 else 0

theorem indicator_le_one (p : Prop) : indicator p ≤ 1 := by
  classical
  unfold indicator; split_ifs <;> norm_num

theorem root_indicator_V (r : R) (w : World F R P N B) : indicator (rootBad w r) ≤ V r w := by
  classical
  by_cases h : rootBad w r
  · obtain ⟨f, hf, hd⟩ := h
    have he : rootBad w r := ⟨f,hf,hd⟩
    simpa [indicator, he, V, hf] using Frame.doubleDead_psi (Fintype.card F) (Nat.cast_nonneg _) f hd
  · simp only [indicator, ite_eq_right h]
    cases he : w r with
    | none => simp [V, he, reserveCost]; positivity
    | some f => simpa [V, he] using Frame.totalPsi_nonneg (Fintype.card F) (Nat.cast_nonneg _) f

theorem global_indicator_W (w : World F R P N B) : indicator (globalBad w) ≤ W w := by
  classical
  by_cases h : globalBad w
  · obtain ⟨r,f,hf,hd⟩ := h
    have he : globalBad w := ⟨r,f,hf,hd⟩
    have hw : phiAt w r ≤ W w := Finset.single_le_sum (fun t _ => phiAt_nonneg w t) (Finset.mem_univ r)
    simpa [indicator, he] using (Frame.doubleDead_phi (Fintype.card F) (Nat.cast_nonneg _) f hd).trans
      (by simpa [phiAt, hf] using hw)
  · simpa [indicator, h] using W_nonneg w

/-! ## Finite adaptive evaluation derivation
A tree is represented by its inductive evaluation judgment. Each leaf carries
its payoff; fresh nodes branch uniformly over F, and private coins/side
information may use binary probability mixtures. A bound Q is a pathwise
fresh-exposure cap; padding permits branches that finish early. All branches
see the identical persistent pre-state. The cost index is expected cumulative
predictable charge, not a pathwise deterministic count.
-/

inductive Run (terminal : World F R P N B → ℝ → Prop)
    (cost : ∀ w : World F R P N B, Exposure w → ℝ) :
    World F R P N B → ℕ → ℝ → ℝ → Prop
  | leaf {w a} (h : terminal w a) : Run terminal cost w 0 a 0
  | pad {w Q a c} (h : Run terminal cost w Q a c) : Run terminal cost w (Q+1) a c
  | zero {w w' Q a c} (z : Zero arity w w') (h : Run terminal cost w' Q a c) :
      Run terminal cost w Q a c
  | split {w Q a b c d p} (hp : 0 ≤ p) (hp' : p ≤ 1)
      (l : Run terminal cost w Q a c) (r : Run terminal cost w Q b d) :
      Run terminal cost w Q (mix p a b) (mix p c d)
  | fresh {w Q} (x : Exposure w) (a c : F → ℝ)
      (branches : ∀ t, Run terminal cost (x.next t) Q (a t) (c t)) :
      Run terminal cost w (Q+1) (avg a) (cost w x + avg c)

namespace Run
variable {arity} {terminal : World F R P N B → ℝ → Prop}
  {cost : ∀ w : World F R P N B, Exposure w → ℝ}
  {w : World F R P N B} {Q : ℕ} {a c : ℝ}

theorem bound (h : Run arity terminal cost w Q a c) (pot : World F R P N B → ℝ)
    (hleaf : ∀ s v, terminal s v → v ≤ pot s)
    (hzero : ∀ {s t}, Zero arity s t → pot t ≤ pot s)
    (hfresh : ∀ {s} (x : Exposure s), avg (fun u => pot (x.next u)) ≤ pot s + cost s x) :
    a ≤ pot w + c := by
  induction h with
  | leaf h => simpa using hleaf _ _ h
  | pad _ ih => exact ih
  | zero z _ ih => linarith [hzero z]
  | split hp hp' _ _ ih₁ ih₂ =>
    exact (mix_mono hp hp' ih₁ ih₂).trans_eq (by unfold mix; ring)
  | fresh x a c _ ih =>
    calc
      avg a ≤ avg (fun u => pot (x.next u) + c u) := avg_mono ih
      _ = avg (fun u => pot (x.next u)) + avg c := avg_add _ _
      _ ≤ _ := by linarith [hfresh x]

theorem cost_cap (h : Run arity terminal cost w Q a c) (δ : ℝ) (hδ : 0 ≤ δ)
    (hc : ∀ {s} (x : Exposure s), cost s x ≤ δ) : c ≤ Q * δ := by
  induction h with
  | leaf => simp
  | pad _ ih => push_cast; linarith
  | zero _ _ ih => exact ih
  | split hp hp' _ _ ih₁ ih₂ => simpa [mix_self] using mix_mono hp hp' ih₁ ih₂
  | fresh x a c _ ih =>
    have he := avg_mono ih
    rw [avg_const] at he
    push_cast
    linarith [hc x]

theorem unit (h : Run arity terminal cost w Q a c)
    (hleaf : ∀ s v, terminal s v → v ≤ 1) : a ≤ 1 := by
  induction h with
  | leaf h => exact hleaf _ _ h
  | pad _ ih => exact ih
  | zero _ _ ih => exact ih
  | split hp hp' _ _ ih₁ ih₂ => simpa [mix_self] using mix_mono hp hp' ih₁ ih₂
  | fresh _ _ _ _ ih => simpa [avg_const] using avg_mono ih

end Run

/-! ## T1, T2, T3 at the flag-machine layer -/

def emptyWorld : World F R P N B := fun _ => none

def globalTerminal (w : World F R P N B) (a : ℝ) : Prop := a = indicator (globalBad w)
def rootTerminal (r : R) (w : World F R P N B) (a : ℝ) : Prop := a = indicator (rootBad w r)

theorem T1_predictable {Q : ℕ} {a c : ℝ}
    (h : Run arity globalTerminal (fun {_} x => x.charge) (emptyWorld : World F R P N B) Q a c) :
    a ≤ min 1 c := by
  apply le_min (h.unit (by intro s v hv; rw [globalTerminal] at hv; rw [hv]; exact indicator_le_one _))
  have hb := h.bound W (by intro s v hv; rw [globalTerminal] at hv; rw [hv]; exact global_indicator_W s)
    (fun z => le_of_eq (zero_W arity z)) (fun x => fresh_W x)
  simpa [W, phiAt, emptyWorld] using hb

theorem T1 {Q : ℕ} {a c : ℝ}
    (h : Run arity globalTerminal (fun {_} x => x.charge) (emptyWorld : World F R P N B) Q a c) :
    a ≤ min 1 ((Q : ℝ) * B * N / (Fintype.card F : ℝ)^2) := by
  have hc := h.cost_cap ((B : ℝ) * (N / (Fintype.card F : ℝ)^2)) (by positivity)
    (fun x => x.charge_cap)
  have h1 := T1_predictable arity h
  apply le_min ((le_min_iff.mp h1).1)
  calc
    a ≤ c := (le_min_iff.mp h1).2
    _ ≤ _ := hc
    _ = _ := by ring

theorem root_bound (r : R) {w : World F R P N B} {Q : ℕ} {a c : ℝ}
    (h : Run arity (rootTerminal r) (fun {_} _ => 0) w Q a c) : a ≤ min 1 (V r w) := by
  have hc := h.cost_cap 0 le_rfl (fun _ => le_rfl)
  apply le_min (h.unit (by intro s v hv; rw [rootTerminal] at hv; rw [hv]; exact indicator_le_one _))
  have hb := h.bound (V r) (by intro s v hv; rw [rootTerminal] at hv; rw [hv]; exact root_indicator_V r s)
    (fun z => zero_V arity r z) (fun x => by simpa using fresh_V r x)
  simp at hc
  linarith

theorem T2_birth (r : R) {w : World F R P N B} {Q : ℕ} {a c : ℝ}
    (S : Finset P) (hn : 1 ≤ arity r) (hN : arity r ≤ N) (hS : S.card ≤ B)
    (hb : w r = some (Frame.birth (arity r) hn hN S hS))
    (h : Run arity (rootTerminal r) (fun {_} _ => 0) w Q a c) :
    a ≤ min 1 ((S.card : ℝ) * ((arity r : ℝ)/(Fintype.card F : ℝ))^2) := by
  simpa [V, hb, Frame.psi_birth] using root_bound arity r h

/-- The output root and the verifier continuation may be chosen per leaf,
not merely as a function of the unordered cache. No bound on verifier query
count is needed beyond a finite continuation for the selected root. -/
def verifierTerminal (w : World F R P N B) (a : ℝ) : Prop :=
  ∃ r Q c, Run arity (rootTerminal r) (fun {_} _ => 0) w Q a c

theorem T3 {Q : ℕ} {a c : ℝ}
    (h : Run arity (verifierTerminal arity) (fun {_} x => x.charge)
      (emptyWorld : World F R P N B) Q a c) :
    a ≤ min 1 ((B : ℝ) * ((N : ℝ)*Q + (N : ℝ)^2) / (Fintype.card F : ℝ)^2) := by
  let C := reserveCost (F := F) (N := N) (B := B)
  have hunit : ∀ (s : World F R P N B) (v : ℝ), verifierTerminal arity s v → v ≤ 1 := by
    intro s v hv
    obtain ⟨r,Q',c',hv⟩ := hv
    exact (le_min_iff.mp (root_bound arity r hv)).1
  have hleaf : ∀ (s : World F R P N B) (v : ℝ), verifierTerminal arity s v → v ≤ W s + C := by
    intro s v hv
    obtain ⟨r,Q',c',hv⟩ := hv
    exact (le_min_iff.mp (root_bound arity r hv)).2.trans (V_le_W_reserve s r)
  have hw := h.bound (fun s => W s + C) hleaf
    (fun z => by rw [zero_W arity z])
    (fun x => by
      rw [avg_add, avg_const]
      linarith [fresh_W x])
  have hc := h.cost_cap ((B : ℝ) * (N / (Fintype.card F : ℝ)^2)) (by positivity)
    (fun x => x.charge_cap)
  apply le_min (h.unit hunit)
  have hW0 : W (emptyWorld : World F R P N B) = 0 := by simp [W, phiAt, emptyWorld]
  rw [hW0, zero_add] at hw
  calc
    a ≤ C+c := hw
    _ ≤ C+(Q : ℝ)*((B : ℝ)*(N/(Fintype.card F : ℝ)^2)) := by linarith
    _ = _ := by unfold C reserveCost; ring

end Worlds

/-! ## Unconditional correspondence and error composition
This is a separate finite weighted-space lemma, not a claim that draft
version 1 has a stable extractor. -/

theorem coupling_union {Ω : Type*} [Fintype Ω] (weight : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ weight ω) (realBad shadowBad failure : Ω → Prop)
    (incl : ∀ ω, realBad ω → shadowBad ω ∨ failure ω) (b ε : ℝ)
    (hs : (∑ ω, weight ω * indicator (shadowBad ω)) ≤ b)
    (hf : (∑ ω, weight ω * indicator (failure ω)) ≤ ε) :
    (∑ ω, weight ω * indicator (realBad ω)) ≤ b+ε := by
  classical
  have hp : ∀ ω, indicator (realBad ω) ≤ indicator (shadowBad ω)+indicator (failure ω) := by
    intro ω
    by_cases hr : realBad ω
    · rcases incl ω hr with h | h <;> simp [indicator, hr, h] <;> split_ifs <;> norm_num
    · simp [indicator, hr]; split_ifs <;> norm_num
  calc
    _ ≤ ∑ ω, weight ω * (indicator (shadowBad ω)+indicator (failure ω)) :=
      Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hp ω) (hw ω)
    _ = (∑ ω, weight ω * indicator (shadowBad ω)) + (∑ ω, weight ω * indicator (failure ω)) := by
      simp [mul_add, Finset.sum_add_distrib]
    _ ≤ _ := add_le_add hs hf


/-! ## Axiom checks -/

/-- info: 'TwoPointOod.kill_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.kill_unique

/-- info: 'TwoPointOod.kill_card_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.kill_card_le_one

/-- info: 'TwoPointOod.semantic_kill_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.semantic_kill_unique

/-- info: 'TwoPointOod.semantic_kill_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.semantic_kill_card

/-- info: 'TwoPointOod.restriction_persists' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.restriction_persists

/-- info: 'TwoPointOod.complete_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.complete_iff

/-- info: 'TwoPointOod.phi_drift_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.phi_drift_left

/-- info: 'TwoPointOod.psi_drift_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.psi_drift_left

/-- info: 'TwoPointOod.completion_reserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.completion_reserve

/-- info: 'TwoPointOod.Frame.record_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.Frame.record_counts

/-- info: 'TwoPointOod.Frame.root_drift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.Frame.root_drift

/-- info: 'TwoPointOod.fresh_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.fresh_W

/-- info: 'TwoPointOod.fresh_V' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.fresh_V

/-- info: 'TwoPointOod.V_le_W_reserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.V_le_W_reserve

/-- info: 'TwoPointOod.Run.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.Run.bound

/-- info: 'TwoPointOod.Run.cost_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.Run.cost_cap

/-- info: 'TwoPointOod.T1_predictable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.T1_predictable

/-- info: 'TwoPointOod.T1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.T1

/-- info: 'TwoPointOod.T2_birth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.T2_birth

/-- info: 'TwoPointOod.T3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.T3

/-- info: 'TwoPointOod.coupling_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.coupling_union

end
end TwoPointOod
