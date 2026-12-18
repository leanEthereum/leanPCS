/-
Part of this repository. MIT OR Apache-2.0; see AGENTS.md.

The statements are not vacuous, and their premises are load-bearing. Field-generic (`q = |F|`).
Setting: namespaces `Bool` (A = `false`, B = `true`), arity 1, `N = 1`, `L = 2`, envelope `{0, x}`
for every root, so `C(L,2) = 1`.

* CE1 (adaptive selection with abandonment, `Q = 3`): expose A's point 0; if the answer is 0,
  expose A's point 1; otherwise abandon A (it keeps its partial cache) and spend two queries
  completing B. Exact ambiguity probability `1/q^2 + (1 - 1/q)/q^2`: `7/64` at `q = 4`, above the
  invalid per-root shortcut `6/64` and below T1's `3/16`.
* CE4 (verifier completion, `Q_A = 0`): the adversary makes no query and selects A; the verifier
  registers A and completes both points. Exact value `1/q^2`, T3's reserve, while a bound in `Q_A`
  alone would give 0. From A's birth state the same completion attains T2's bound (`T2_attained`).
* CE2 (an envelope `{0, x - z₀}` chosen after seeing point 0's coordinate `z₀`) and CE3 (both
  points read one coordinate): ambiguity `1/q`. For `q ≥ 2` no run of the model with zero adversary
  queries has that value (`CE2_not_a_run`, `CE3_not_a_run`): nonanticipating registration and
  distinct point labels are premises the bounds need, not decoration.
* `revisit_run`: abandoning a namespace, working on another, a cache hit, then returning, is a run.

New here; Mathlib only.
-/
import TwoPointOod.Tables
import Mathlib.Tactic.FieldSimp

set_option linter.unusedSectionVars false

namespace TwoPointOod
noncomputable section
open scoped BigOperators Classical

namespace CE
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ### Run-building helpers (existential cost index) -/
section Helpers
variable {R : Type*} [Fintype R] [DecidableEq R] {N L : ℕ} {arity : R → ℕ}
  {term : SWorld F R N L → ℝ → Prop} {cost : ∀ s : SWorld F R N L, SExposure s → ℝ}

theorem ex_fresh {s : SWorld F R N L} {Q : ℕ} (x : SExposure s) (a : F → ℝ)
    (h : ∀ t, ∃ c, SRun arity term cost (x.next t) Q (a t) c) :
    ∃ c, SRun arity term cost s (Q+1) (avg a) c := by
  choose c hc using h
  exact ⟨_, SRun.fresh x a c hc⟩

theorem ex_zero {s s' : SWorld F R N L} {Q : ℕ} {a : ℝ} (z : SZero arity s s')
    (h : ∃ c, SRun arity term cost s' Q a c) : ∃ c, SRun arity term cost s Q a c := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, SRun.zero z hc⟩

theorem ex_pad {s : SWorld F R N L} {Q : ℕ} {a : ℝ}
    (h : ∃ c, SRun arity term cost s Q a c) : ∃ c, SRun arity term cost s (Q+1) a c := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, SRun.pad hc⟩

end Helpers

/-! ### The one-variable envelope `{0, x}` -/

def proj : (Fin 1 → F) → F := fun z => z 0

def S0 : Finset ((Fin 1 → F) → F) := {0, proj}

theorem proj_ne_zero : (proj : (Fin 1 → F) → F) ≠ 0 := by
  intro h
  have := congrFun h (fun _ => 1)
  simp [proj] at this

theorem mem_S0 {g : (Fin 1 → F) → F} : g ∈ (S0 : Finset ((Fin 1 → F) → F)) ↔ g = 0 ∨ g = proj := by
  simp [S0]

theorem S0_card : (S0 : Finset ((Fin 1 → F) → F)).card = 2 := by
  unfold S0
  exact Finset.card_pair (Ne.symm proj_ne_zero)

theorem S0_affine : ∀ g ∈ (S0 : Finset ((Fin 1 → F) → F)), CoordinateAffine g := by
  intro g hg
  simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl
  · intro z j x; simp
  · intro z j x
    have hj : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    subst hj
    simp [proj]

/-- Two-point cache of a one-variable namespace: `x` at point 0, `y` at point 1. -/
def cc (x y : Option F) : Bool → Fin 1 → Option F := fun k _ => if k then y else x

abbrev mk1 (c : Bool → Fin 1 → Option F) : SFrame F 1 2 :=
  ⟨1, le_rfl, le_rfl, S0, S0_card.le, S0_affine, c⟩

def ceArity : Bool → ℕ := fun _ => 1

def j0 (c : Bool → Fin 1 → Option F) : Fin (mk1 c).n := ⟨0, Nat.one_pos⟩

theorem fin1_eq {n : ℕ} (hn : n = 1) (i j : Fin n) : i = j := by
  subst hn; exact Fin.ext (by have := i.isLt; have := j.isLt; omega)

theorem update_fin1 {α : Type*} (g : Fin 1 → α) (j : Fin 1) (v : α) :
    Function.update g j v = fun _ => v := by
  funext i
  rw [fin1_eq rfl i j]
  simp

theorem mk1_answer_false (x y : Option F) (j : Fin (mk1 (cc x y)).n) (a : F) :
    (mk1 (cc x y)).answer false j a = mk1 (cc (some a) y) := by
  simp only [SFrame.answer, mk1]
  congr 1
  funext k
  cases k
  · rw [Function.update_self, update_fin1]; rfl
  · rw [Function.update_of_ne (by decide)]; rfl

theorem mk1_answer_true (x y : Option F) (j : Fin (mk1 (cc x y)).n) (a : F) :
    (mk1 (cc x y)).answer true j a = mk1 (cc x (some a)) := by
  simp only [SFrame.answer, mk1]
  congr 1
  funext k
  cases k
  · rw [Function.update_of_ne (by decide)]; rfl
  · rw [Function.update_self, update_fin1]; rfl

theorem birth_eq :
    SFrame.birth (N := 1) (L := 2) 1 le_rfl le_rfl (S0 : Finset ((Fin 1 → F) → F))
      S0_card.le S0_affine = mk1 (cc none none) := by
  simp only [SFrame.birth, mk1]
  congr 1
  funext k i
  cases k <;> rfl

theorem mk1_ambiguous_iff (x y : Option F) :
    (mk1 (cc x y)).Ambiguous ↔ x = some 0 ∧ y = some 0 := by
  constructor
  · rintro ⟨z, hz, g, hg, h, hh, hne, e0, e1⟩
    have hx : x = some (z false 0) := by simpa [mk1, cc] using hz false 0
    have hy : y = some (z true 0) := by simpa [mk1, cc] using hz true 0
    rcases (mem_S0.mp hg) with rfl | rfl <;> rcases (mem_S0.mp hh) with rfl | rfl
    · exact absurd rfl hne
    · simp only [proj, Pi.zero_apply] at e0 e1
      exact ⟨hx.trans (by rw [← e0]), hy.trans (by rw [← e1])⟩
    · simp only [proj, Pi.zero_apply] at e0 e1
      exact ⟨hx.trans (by rw [e0]), hy.trans (by rw [e1])⟩
    · exact absurd rfl hne
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun _ _ => 0, fun k j => by cases k <;> rfl, 0, ?_, proj, ?_, ?_, ?_, ?_⟩
    · exact mem_S0.mpr (Or.inl rfl)
    · exact mem_S0.mpr (Or.inr rfl)
    · exact Ne.symm proj_ne_zero
    · simp [proj]
    · simp [proj]

theorem sAmbiguous_bool (s : SWorld F Bool 1 2) :
    sAmbiguous s ↔ (∃ f, s false = some f ∧ f.Ambiguous) ∨ (∃ f, s true = some f ∧ f.Ambiguous) := by
  simp [sAmbiguous, sRootAmbiguous, Bool.exists_bool]

theorem regAt (s : SWorld F Bool 1 2) (r : Bool) (hf : s r = none) :
    SZero ceArity s (sput s r (mk1 (cc none none))) := by
  have h := SZero.register (arity := ceArity) s r le_rfl le_rfl
    (S0 : Finset ((Fin 1 → F) → F)) S0_card.le S0_affine hf
  convert h using 2
  exact birth_eq.symm

/-! ### CE1 -/

abbrev W0 : SWorld F Bool 1 2 := sEmpty
def wA : SWorld F Bool 1 2 := sput W0 false (mk1 (cc none none))

def xA0 : SExposure (wA (F := F)) :=
  ⟨false, mk1 (cc none none), by simp [wA, sput], false, j0 _, rfl⟩

theorem xA0_next (a : F) : (xA0 (F := F)).next a = sput wA false (mk1 (cc (some a) none)) := by
  show sput wA false ((mk1 (cc none none)).answer false (j0 _) a) = _
  rw [mk1_answer_false]

def xA1 (a : F) : SExposure ((xA0 (F := F)).next a) :=
  ⟨false, mk1 (cc (some a) none), by rw [xA0_next]; simp [sput], true, j0 _, rfl⟩

theorem xA1_next (a b : F) :
    (xA1 a).next b = sput ((xA0 (F := F)).next a) false (mk1 (cc (some a) (some b))) := by
  show sput _ false ((mk1 (cc (some a) none)).answer true (j0 _) b) = _
  rw [mk1_answer_true]

def wB (a : F) : SWorld F Bool 1 2 := sput ((xA0 (F := F)).next a) true (mk1 (cc none none))

def xB0 (a : F) : SExposure (wB a) :=
  ⟨true, mk1 (cc none none), by simp [wB, sput], false, j0 _, rfl⟩

theorem xB0_next (a b : F) : (xB0 a).next b = sput (wB a) true (mk1 (cc (some b) none)) := by
  show sput _ true ((mk1 (cc none none)).answer false (j0 _) b) = _
  rw [mk1_answer_false]

def xB1 (a b : F) : SExposure ((xB0 a).next b) :=
  ⟨true, mk1 (cc (some b) none), by rw [xB0_next]; simp [sput], true, j0 _, rfl⟩

theorem xB1_next (a b c : F) :
    (xB1 a b).next c = sput ((xB0 a).next b) true (mk1 (cc (some b) (some c))) := by
  show sput _ true ((mk1 (cc (some b) none)).answer true (j0 _) c) = _
  rw [mk1_answer_true]

/-- Value of the CE1 strategy: payoff 1 exactly on ambiguity of a
completed namespace. -/
def ce1Value : ℝ :=
  avg (fun a : F => if a = 0 then avg (fun b => indicator (sAmbiguous ((xA1 a).next b)))
    else avg (fun b => avg (fun c => indicator (sAmbiguous ((xB1 a b).next c)))))

theorem CE1_run : ∃ c, SRun ceArity sAmbiguityTerminal (fun _ x => x.charge)
    (sEmpty : SWorld F Bool 1 2) 3 (ce1Value (F := F)) c := by
  refine ex_zero (regAt W0 false rfl) ?_
  refine ex_fresh xA0 _ ?_
  intro a
  by_cases ha : a = 0
  · rw [ite_eq_left ha]
    refine ex_pad ?_
    refine ex_fresh (xA1 a) _ ?_
    intro b
    exact ⟨0, SRun.leaf rfl⟩
  · rw [ite_eq_right ha]
    have hz : SZero ceArity ((xA0 (F := F)).next a) (wB a) :=
      regAt _ true (by rw [xA0_next]; simp [sput, wA, W0, sEmpty])
    refine ex_zero hz ?_
    refine ex_fresh (xB0 a) _ ?_
    intro b
    refine ex_fresh (xB1 a b) _ ?_
    intro c
    exact ⟨0, SRun.leaf rfl⟩

theorem avg_indicator_eq_zero :
    avg (fun b : F => indicator (b = 0)) = 1 / (Fintype.card F : ℝ) := by
  have h : (fun b : F => indicator (b = 0)) = fun b => if b ∈ ({0} : Finset F) then 1 else 0 := by
    funext b; by_cases hb : b = 0 <;> simp [indicator, hb]
  rw [h, avg_binary, mix]
  simp

theorem CE1_value :
    (ce1Value (F := F)) = 1 / (Fintype.card F : ℝ)^2 +
      (1 - 1 / (Fintype.card F : ℝ)) * (1 / (Fintype.card F : ℝ)^2) := by
  set q : ℝ := (Fintype.card F : ℝ) with hq
  have hq0 : q ≠ 0 := by rw [hq]; exact_mod_cast Fintype.card_ne_zero
  have hAA : ∀ a b : F, a = 0 →
      indicator (sAmbiguous ((xA1 a).next b)) = indicator (b = 0) := by
    intro a b ha
    apply indicator_congr
    rw [xA1_next, xA0_next, sAmbiguous_bool]
    simp [sput, wA, W0, sEmpty, mk1_ambiguous_iff, ha]
  have hAB : ∀ a b c : F, a ≠ 0 →
      indicator (sAmbiguous ((xB1 a b).next c)) = if b = 0 then indicator (c = 0) else 0 := by
    intro a b c ha
    by_cases hb : b = 0
    · rw [ite_eq_left hb]
      apply indicator_congr
      rw [xB1_next, xB0_next, wB, xA0_next, sAmbiguous_bool]
      simp [sput, mk1_ambiguous_iff, ha, hb]
    · rw [ite_eq_right hb]
      have : ¬ sAmbiguous ((xB1 a b).next c) := by
        rw [xB1_next, xB0_next, wB, xA0_next, sAmbiguous_bool]
        simp [sput, mk1_ambiguous_iff, ha, hb]
      simp [indicator, this]
  have hinner : ∀ a : F, a ≠ 0 →
      avg (fun b => avg (fun c => indicator (sAmbiguous ((xB1 a b).next c)))) = 1 / q^2 := by
    intro a ha
    have h1 : (fun b => avg (fun c => indicator (sAmbiguous ((xB1 a b).next c)))) =
        fun b => if b ∈ ({0} : Finset F) then 1 / q else 0 := by
      funext b
      simp only [hAB a b _ ha]
      by_cases hb : b = 0
      · simp only [hb, ite_true, Finset.mem_singleton]
        exact avg_indicator_eq_zero
      · simp only [hb, ite_false, Finset.mem_singleton]
        exact avg_const 0
    rw [h1, avg_binary, mix]
    simp only [Finset.card_singleton, Nat.cast_one, ← hq]
    field_simp
    ring
  have houter : (fun a : F => if a = 0 then avg (fun b => indicator (sAmbiguous ((xA1 a).next b)))
      else avg (fun b => avg (fun c => indicator (sAmbiguous ((xB1 a b).next c))))) =
      fun a => if a ∈ ({0} : Finset F) then 1 / q else 1 / q^2 := by
    funext a
    by_cases ha : a = 0
    · subst ha
      rw [ite_eq_left rfl, ite_eq_left (Finset.mem_singleton_self 0)]
      rw [show (fun b => indicator (sAmbiguous ((xA1 (0 : F)).next b))) =
        fun b => indicator (b = 0) from funext fun b => hAA 0 b rfl]
      exact avg_indicator_eq_zero
    · rw [ite_eq_right ha, ite_eq_right (by simpa using ha)]
      exact hinner a ha
  unfold ce1Value
  rw [houter, avg_binary, mix]
  simp only [Finset.card_singleton, Nat.cast_one, ← hq]
  field_simp

/-- CE1 is covered by T1: `Q = 3`, `C(L,2) = 1`, `N = 1`. -/
theorem CE1_T1 : (ce1Value (F := F)) ≤ min 1 (3 / (Fintype.card F : ℝ)^2) := by
  obtain ⟨c, h⟩ := CE1_run (F := F)
  have := semantic_T1_ambiguity ceArity h
  simpa using this

/-- The invalid per-root shortcut `(Q/(2n))·C(L,2)·n^2/q^2 = 3/(2q^2)` fails for
every field with more than two elements. -/
theorem CE1_beats_naive (hq : 2 < Fintype.card F) :
    3 / (2 * (Fintype.card F : ℝ)^2) < ce1Value (F := F) := by
  rw [CE1_value]
  have hq' : (2 : ℝ) < Fintype.card F := by exact_mod_cast hq
  have hpos : (0 : ℝ) < Fintype.card F := by linarith
  rw [div_lt_iff₀ (by positivity)]
  field_simp
  nlinarith

/-- At `q = 4`: actual `7/64`, naive `6/64`, T1 `3/16`. -/
theorem CE1_q4 (hq : Fintype.card F = 4) :
    (ce1Value (F := F)) = 7/64 ∧ (6 : ℝ)/64 < ce1Value (F := F) ∧ (ce1Value (F := F)) ≤ 3/16 := by
  have hv := CE1_value (F := F)
  rw [hq] at hv
  norm_num at hv
  refine ⟨hv, by rw [hv]; norm_num, by rw [hv]; norm_num⟩

/-! ### CE4 -/

def xV1 : SExposure (wA (F := F)) :=
  ⟨false, mk1 (cc none none), by simp [wA, sput], true, j0 _, rfl⟩

theorem xV1_next (b : F) : (xV1 (F := F)).next b = sput wA false (mk1 (cc none (some b))) := by
  show sput wA false ((mk1 (cc none none)).answer true (j0 _) b) = _
  rw [mk1_answer_true]

def xV0 (b : F) : SExposure ((xV1 (F := F)).next b) :=
  ⟨false, mk1 (cc none (some b)), by rw [xV1_next]; simp [sput], false, j0 _, rfl⟩

theorem xV0_next (b c : F) :
    (xV0 b).next c = sput ((xV1 (F := F)).next b) false (mk1 (cc (some c) (some b))) := by
  show sput _ false ((mk1 (cc none (some b))).answer false (j0 _) c) = _
  rw [mk1_answer_false]

/-- Verifier continuation value for the selected (unqueried) root A. -/
def ce4Value : ℝ :=
  avg (fun b : F => avg (fun c => indicator (sRootAmbiguous ((xV0 b).next c) false)))

theorem CE4_continuation : ∃ c, SRun ceArity (sRootAmbiguityTerminal false) (fun _ _ => 0)
    (sEmpty : SWorld F Bool 1 2) 2 (ce4Value (F := F)) c := by
  refine ex_zero (regAt W0 false rfl) ?_
  refine ex_fresh xV1 _ ?_
  intro b
  refine ex_fresh (xV0 b) _ ?_
  intro c
  exact ⟨0, SRun.leaf rfl⟩

/-- The adversary makes zero queries; the leaf is the verifier completion. -/
theorem CE4_run : ∃ c, SRun ceArity (sVerifierTerminal ceArity) (fun _ x => x.charge)
    (sEmpty : SWorld F Bool 1 2) 0 (ce4Value (F := F)) c := by
  obtain ⟨c, hc⟩ := CE4_continuation (F := F)
  refine ⟨0, SRun.leaf ⟨false, sRootAmbiguityTerminal false, 2, c, ?_, hc⟩⟩
  intro s v hv
  rw [hv]
  exact indicator_mono sRootAmbiguous_bad

theorem CE4_value : (ce4Value (F := F)) = 1 / (Fintype.card F : ℝ)^2 := by
  set q : ℝ := (Fintype.card F : ℝ) with hq
  have hleaf : ∀ b c : F, indicator (sRootAmbiguous ((xV0 b).next c) false) =
      if b = 0 then indicator (c = 0) else 0 := by
    intro b c
    by_cases hb : b = 0
    · rw [ite_eq_left hb]
      apply indicator_congr
      rw [xV0_next, xV1_next]
      simp [sRootAmbiguous, sput, mk1_ambiguous_iff, hb]
    · rw [ite_eq_right hb]
      have : ¬ sRootAmbiguous ((xV0 b).next c) false := by
        rw [xV0_next, xV1_next]
        simp [sRootAmbiguous, sput, mk1_ambiguous_iff, hb]
      simp [indicator, this]
  have h1 : (fun b : F => avg (fun c => indicator (sRootAmbiguous ((xV0 b).next c) false))) =
      fun b => if b ∈ ({0} : Finset F) then 1 / q else 0 := by
    funext b
    simp only [hleaf b]
    by_cases hb : b = 0
    · simp only [hb, ite_true, Finset.mem_singleton]
      exact avg_indicator_eq_zero
    · simp only [hb, ite_false, Finset.mem_singleton]
      exact avg_const 0
  unfold ce4Value
  rw [h1, avg_binary, mix]
  have hq0 : q ≠ 0 := by rw [hq]; exact_mod_cast Fintype.card_ne_zero
  simp only [Finset.card_singleton, Nat.cast_one, ← hq]
  field_simp
  ring

/-- T3 with `Q_A = 0` gives exactly the completion reserve `C(L,2)N^2/q^2 = 1/q^2`,
which CE4 attains; the `Q_A`-only expression `Q_A·C(L,2)·N/q^2 = 0` is violated. -/
theorem CE4_T3_tight :
    (ce4Value (F := F)) ≤ min 1 (1 / (Fintype.card F : ℝ)^2) ∧
      (ce4Value (F := F)) = 1 / (Fintype.card F : ℝ)^2 ∧
      (0 : ℝ) * 1 * 1 / (Fintype.card F : ℝ)^2 < ce4Value (F := F) := by
  obtain ⟨c, h⟩ := CE4_run (F := F)
  have h3 := semantic_T3 ceArity h
  have hv := CE4_value (F := F)
  have hpos : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  refine ⟨by simpa using h3, hv, ?_⟩
  rw [hv]
  simp only [zero_mul, zero_div]
  positivity

/-! ### T2 is attained from the birth state -/

theorem CE4_from_birth : ∃ c, SRun ceArity (sRootAmbiguityTerminal false) (fun _ _ => 0)
    (wA (F := F)) 2 (ce4Value (F := F)) c := by
  refine ex_fresh xV1 _ ?_
  intro b
  refine ex_fresh (xV0 b) _ ?_
  intro c
  exact ⟨0, SRun.leaf rfl⟩

theorem wA_birth :
    (wA (F := F)) false = some (SFrame.birth (ceArity false) le_rfl le_rfl
      (S0 : Finset ((Fin (ceArity false) → F) → F)) S0_card.le S0_affine) := by
  have hw : (wA (F := F)) false = some (mk1 (cc none none)) := by simp [wA, sput]
  rw [hw]
  exact congrArg some birth_eq.symm

/-- From A's birth state, the verifier completion of CE4 has exactly T2's bound
`C(|S|,2)·(n/q)^2 = 1/q^2`: T2 is tight. -/
theorem T2_attained :
    (ce4Value (F := F)) ≤
        min 1 ((Nat.choose (S0 : Finset ((Fin 1 → F) → F)).card 2 : ℝ) *
          ((ceArity false : ℝ) / (Fintype.card F : ℝ)) ^ 2) ∧
      (ce4Value (F := F)) =
        (Nat.choose (S0 : Finset ((Fin 1 → F) → F)).card 2 : ℝ) *
          ((ceArity false : ℝ) / (Fintype.card F : ℝ)) ^ 2 := by
  obtain ⟨c, h⟩ := CE4_from_birth (F := F)
  refine ⟨semantic_T2_birth ceArity false (term := sRootAmbiguityTerminal false)
    (fun s v hv => by rw [hv]; exact indicator_mono sRootAmbiguous_bad)
    le_rfl le_rfl (S0 : Finset ((Fin (ceArity false) → F) → F)) S0_card.le S0_affine
    wA_birth h, ?_⟩
  rw [CE4_value, S0_card]
  simp [ceArity]

/-! ### Premises that the bounds need: CE2 and CE3 -/

theorem avg_indicator_eq (z0 : F) :
    avg (fun b : F => indicator (b = z0)) = 1 / (Fintype.card F : ℝ) := by
  have h : (fun b : F => indicator (b = z0)) = fun b => if b ∈ ({z0} : Finset F) then 1 else 0 := by
    funext b; by_cases hb : b = z0 <;> simp [indicator, hb]
  rw [h, avg_binary, mix]
  simp

theorem one_div_sq_lt_one_div {q : ℝ} (hq : 2 ≤ q) : 1 / q ^ 2 < 1 / q := by
  have hq0 : 0 < q := by linarith
  rw [div_lt_div_iff₀ (by positivity) hq0]
  nlinarith

/-- T3 in this setting with zero adversary queries: the reserve `1/q^2`. -/
theorem T3_zero_queries {v c : ℝ}
    (h : SRun ceArity (sVerifierTerminal ceArity) (fun _ x => x.charge)
      (sEmpty : SWorld F Bool 1 2) 0 v c) : v ≤ 1 / (Fintype.card F : ℝ) ^ 2 := by
  have h3 := semantic_T3 ceArity h
  exact (h3.trans (min_le_right _ _)).trans (le_of_eq (by norm_num))

/-- CE2's envelope `{0, x - z₀}`, chosen with knowledge of point 0's coordinate `z₀`. -/
def antEnv (z0 : F) : Finset ((Fin 1 → F) → F) := {0, fun z => z 0 - z0}

/-- Ambiguity of CE2's envelope at the two one-coordinate points `z₀`, `z₁`. -/
def antAmbiguous (z0 z1 : F) : Prop :=
  ∃ g ∈ antEnv z0, ∃ h ∈ antEnv z0, g ≠ h ∧
    g (fun _ => z0) = h (fun _ => z0) ∧ g (fun _ => z1) = h (fun _ => z1)

theorem antAmbiguous_iff (z0 z1 : F) : antAmbiguous z0 z1 ↔ z1 = z0 := by
  constructor
  · rintro ⟨g, hg, h, hh, hne, -, e1⟩
    simp only [antEnv, Finset.mem_insert, Finset.mem_singleton] at hg hh
    rcases hg with rfl | rfl <;> rcases hh with rfl | rfl
    · exact absurd rfl hne
    · simp only [Pi.zero_apply] at e1; exact (sub_eq_zero.mp e1.symm)
    · simp only [Pi.zero_apply] at e1; exact sub_eq_zero.mp e1
    · exact absurd rfl hne
  · rintro rfl
    refine ⟨0, by simp [antEnv], fun z => z 0 - z1, by simp [antEnv], ?_, by simp, by simp⟩
    intro h
    have := congrFun h (fun _ => z1 + 1)
    simp at this

/-- CE2's ambiguity probability over uniform independent `z₀`, `z₁`. -/
def ce2Value : ℝ := avg (fun z0 : F => avg (fun z1 : F => indicator (antAmbiguous z0 z1)))

theorem CE2_value : ce2Value (F := F) = 1 / (Fintype.card F : ℝ) := by
  have h : ∀ z0 : F, avg (fun z1 : F => indicator (antAmbiguous z0 z1)) =
      1 / (Fintype.card F : ℝ) := by
    intro z0
    rw [show (fun z1 : F => indicator (antAmbiguous z0 z1)) = fun z1 => indicator (z1 = z0) from
      funext fun z1 => indicator_congr (antAmbiguous_iff z0 z1)]
    exact avg_indicator_eq z0
  unfold ce2Value
  simp only [h]
  exact avg_const _

/-- No run of the model with zero adversary queries has CE2's value: an envelope chosen after
its own coordinate is outside the model, and the bound does not hold for it. -/
theorem CE2_not_a_run (hq : 2 ≤ Fintype.card F) :
    ¬ ∃ c, SRun ceArity (sVerifierTerminal ceArity) (fun _ x => x.charge)
      (sEmpty : SWorld F Bool 1 2) 0 (ce2Value (F := F)) c := by
  rintro ⟨c, h⟩
  have hb := T3_zero_queries h
  rw [CE2_value] at hb
  have hq' : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast hq
  exact absurd hb (not_le.mpr (one_div_sq_lt_one_div hq'))

/-- CE3: both points read one coordinate `z` (point labels aliased). -/
def ce3Value : ℝ := avg (fun z : F => indicator ((mk1 (cc (some z) (some z))).Ambiguous))

theorem CE3_value : ce3Value (F := F) = 1 / (Fintype.card F : ℝ) := by
  unfold ce3Value
  rw [show (fun z : F => indicator ((mk1 (cc (some z) (some z))).Ambiguous)) =
      fun z => indicator (z = 0) from funext fun z => indicator_congr (by
        rw [mk1_ambiguous_iff]; simp)]
  exact avg_indicator_eq 0

/-- No run of the model with zero adversary queries has CE3's value: two points need two
distinct oracle keys. -/
theorem CE3_not_a_run (hq : 2 ≤ Fintype.card F) :
    ¬ ∃ c, SRun ceArity (sVerifierTerminal ceArity) (fun _ x => x.charge)
      (sEmpty : SWorld F Bool 1 2) 0 (ce3Value (F := F)) c := by
  rintro ⟨c, h⟩
  have hb := T3_zero_queries h
  rw [CE3_value] at hb
  have hq' : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast hq
  exact absurd hb (not_le.mpr (one_div_sq_lt_one_div hq'))

/-! ### Abandon, work elsewhere, hit the cache, return -/

section RevisitHelpers
variable {R : Type*} [DecidableEq R] {N L : ℕ} {arity : R → ℕ}
  {term : SWorld F R N L → ℝ → Prop} {cost : ∀ s : SWorld F R N L, SExposure s → ℝ}

omit [DecidableEq F] in
theorem ex_fresh_v {s : SWorld F R N L} {Q : ℕ} (x : SExposure s)
    (h : ∀ t, ∃ v c, SRun arity term cost (x.next t) Q v c) :
    ∃ v c, SRun arity term cost s (Q + 1) v c := by
  choose v c hc using h
  exact ⟨_, _, SRun.fresh x v c hc⟩

omit [DecidableEq F] in
theorem ex_zero_v {s s' : SWorld F R N L} {Q : ℕ} (z : SZero arity s s')
    (h : ∃ v c, SRun arity term cost s' Q v c) : ∃ v c, SRun arity term cost s Q v c := by
  obtain ⟨v, c, hc⟩ := h
  exact ⟨v, c, SRun.zero z hc⟩

end RevisitHelpers

/-- Register A and expose its point 0; register B and expose its point 0 (A abandoned with its
partial cache); a cache hit; then return to A and expose its point 1. Every leaf pays the global
doubly-zero indicator of its own world. -/
theorem revisit_run :
    ∃ v c, SRun ceArity sGlobalTerminal (fun _ x => x.charge) (sEmpty : SWorld F Bool 1 2) 3 v c := by
  have leaf : ∀ s : SWorld F Bool 1 2,
      ∃ v c, SRun ceArity sGlobalTerminal (fun _ x => x.charge) s 0 v c :=
    fun s => ⟨_, 0, SRun.leaf rfl⟩
  have hz0 : SZero ceArity (sEmpty : SWorld F Bool 1 2) wA := regAt W0 false rfl
  refine ex_zero_v hz0 ?_
  refine ex_fresh_v xA0 fun a => ?_
  have hzB : SZero ceArity ((xA0 (F := F)).next a) (wB a) :=
    regAt _ true (by rw [xA0_next]; simp [sput, wA, W0, sEmpty])
  refine ex_zero_v hzB ?_
  refine ex_fresh_v (xB0 a) fun b => ?_
  refine ex_zero_v (SZero.stay _) ?_
  have hA : ((xB0 a).next b) false = some (mk1 (cc (some a) none)) := by
    rw [xB0_next]; simp [sput, wB, xA0_next]
  exact ex_fresh_v (⟨false, mk1 (cc (some a) none), hA, true, j0 _, rfl⟩ :
    SExposure ((xB0 a).next b)) fun _ => leaf _

end CE


/-! ## Axiom checks -/

/-- info: 'TwoPointOod.CE.CE1_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.CE.CE1_run

/-- info: 'TwoPointOod.CE.CE1_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.CE.CE1_value

/-- info: 'TwoPointOod.CE.CE1_T1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.CE.CE1_T1

/-- info: 'TwoPointOod.CE.CE1_beats_naive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.CE.CE1_beats_naive

/-- info: 'TwoPointOod.CE.CE1_q4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.CE.CE1_q4

/-- info: 'TwoPointOod.CE.CE4_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.CE.CE4_run

/-- info: 'TwoPointOod.CE.CE4_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.CE.CE4_value

/-- info: 'TwoPointOod.CE.CE4_T3_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.CE.CE4_T3_tight

/-- info: 'TwoPointOod.CE.T2_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.CE.T2_attained

/-- info: 'TwoPointOod.CE.CE2_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.CE.CE2_value

/-- info: 'TwoPointOod.CE.CE2_not_a_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.CE.CE2_not_a_run

/-- info: 'TwoPointOod.CE.CE3_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.CE.CE3_value

/-- info: 'TwoPointOod.CE.CE3_not_a_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.CE.CE3_not_a_run

/-- info: 'TwoPointOod.CE.revisit_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TwoPointOod.CE.revisit_run

end
end TwoPointOod
