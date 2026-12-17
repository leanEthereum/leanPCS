-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-F). The probability laws are VCVio's (pinned by leanerVM `mumbai`
-- 6175f1a0, Apache-2.0).
import Mathlib
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.OracleComp.EvalDist.Sum

/-!
# Lemma 2: the coupling of two masked views

`docs/ZK_PLAIN_WHIR.md` §3, Lemma 2, in the adaptive form of `docs/LEAN_V5Z_PLAN.md` §2(d). A mask `r` is uniform on
a finite group `R`; two views `v r` (the real data) and `v' r` (other data) are any functions of it. If, on every
good view `x`, a shift `ρ x` read off the view carries the one onto the other (`v' (r + ρ (v r)) = v r`, and back,
`v (r - ρ (v' r)) = v' r`), then the good views have the same distribution in both worlds.

The shift is read off the view, so `r ↦ r + ρ (v r)` is injective on the good masks (the coupled run reproduces the
view, hence the shift): this is what makes an adaptive claim point harmless.

* `card_eq`: the counting form, for every event `S` of the view.
* `prEvent_eq`, `probOutput_eq`: the same under the uniform mask.
* `card_bad_eq`, `prEvent_bad_eq`: the bad views weigh the same in both worlds.
* `Close`, `close_of_coupling`, `close_bind`: the two views' distributions are within the bad views' weight on
  every `[0, 1]`-valued observation (`Close` is `ZK.PcsFresh`'s `CloseF`, restated so that this library needs only
  VCVio; `Coupling.CloseF` bridges the two), also with side randomness `ω` (the root, the earlier transcript)
  drawn first.
-/

open OracleComp
open scoped ENNReal

namespace V5z.Coupling

section Count

variable {R V : Type} [Fintype R] [AddCommGroup R]

/-- The forward shift maps the good masks of an event into those of the other world, injectively. -/
theorem card_le (v v' : R → V) (ρ : V → R) (good : V → Prop)
    (h : ∀ r, good (v r) → v' (r + ρ (v r)) = v r) (S : V → Prop)
    [DecidablePred fun r => S (v r) ∧ good (v r)] [DecidablePred fun r => S (v' r) ∧ good (v' r)] :
    (Finset.univ.filter fun r => S (v r) ∧ good (v r)).card
      ≤ (Finset.univ.filter fun r => S (v' r) ∧ good (v' r)).card := by
  refine Finset.card_le_card_of_injOn (fun r => r + ρ (v r)) ?_ ?_
  · intro r hr
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hr ⊢
    rw [h r hr.2]
    exact hr
  · intro r₁ hr₁ r₂ hr₂ he
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hr₁ hr₂
    have hv : v r₁ = v r₂ := by
      rw [← h r₁ hr₁.2, ← h r₂ hr₂.2]
      exact congrArg v' he
    simp only [hv] at he
    exact add_right_cancel he

/-- **Lemma 2, counting.** For every event `S` of the view, as many masks give a good view in `S` in both
worlds. -/
theorem card_eq (v v' : R → V) (ρ : V → R) (good : V → Prop)
    (h : ∀ r, good (v r) → v' (r + ρ (v r)) = v r)
    (h' : ∀ r, good (v' r) → v (r - ρ (v' r)) = v' r) (S : V → Prop)
    [DecidablePred fun r => S (v r) ∧ good (v r)] [DecidablePred fun r => S (v' r) ∧ good (v' r)] :
    (Finset.univ.filter fun r => S (v r) ∧ good (v r)).card
      = (Finset.univ.filter fun r => S (v' r) ∧ good (v' r)).card := by
  refine le_antisymm (card_le v v' ρ good h S) ?_
  have h'' : ∀ r, good (v' r) → v (r + (-ρ (v' r))) = v' r := fun r hr ↦ by
    rw [← sub_eq_add_neg]
    exact h' r hr
  exact card_le v' v (fun x ↦ -ρ x) good h'' S

/-- The bad views are as many in both worlds. -/
theorem card_bad_eq (v v' : R → V) (ρ : V → R) (good : V → Prop)
    (h : ∀ r, good (v r) → v' (r + ρ (v r)) = v r)
    (h' : ∀ r, good (v' r) → v (r - ρ (v' r)) = v' r)
    [DecidablePred fun r => good (v r)] [DecidablePred fun r => good (v' r)] :
    (Finset.univ.filter fun r => ¬ good (v r)).card = (Finset.univ.filter fun r => ¬ good (v' r)).card := by
  classical
  have hg := card_eq v v' ρ good h h' (fun _ ↦ True)
  simp only [true_and] at hg
  have e₁ := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun r => good (v r))
  have e₂ := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun r => good (v' r))
  have hg' : (Finset.univ.filter fun r => good (v r)).card
      = (Finset.univ.filter fun r => good (v' r)).card := by
    convert hg using 2
  omega

end Count

section Prob

variable {R V : Type} [Fintype R] [AddCommGroup R] [SampleableType R]

/-- **Lemma 2.** Under a uniform mask, every event of a good view has the same probability in both worlds. -/
theorem prEvent_eq (v v' : R → V) (ρ : V → R) (good : V → Prop)
    (h : ∀ r, good (v r) → v' (r + ρ (v r)) = v r)
    (h' : ∀ r, good (v' r) → v (r - ρ (v' r)) = v' r) (S : V → Prop) :
    Pr{let r ← $ᵗ R}[S (v r) ∧ good (v r)] = Pr{let r ← $ᵗ R}[S (v' r) ∧ good (v' r)] := by
  classical
  rw [SampleableType.prEvent_uniformSample, SampleableType.prEvent_uniformSample,
    card_eq v v' ρ good h h' S]

/-- The bad views have the same probability in both worlds. -/
theorem prEvent_bad_eq (v v' : R → V) (ρ : V → R) (good : V → Prop)
    (h : ∀ r, good (v r) → v' (r + ρ (v r)) = v r)
    (h' : ∀ r, good (v' r) → v (r - ρ (v' r)) = v' r) :
    Pr{let r ← $ᵗ R}[¬ good (v r)] = Pr{let r ← $ᵗ R}[¬ good (v' r)] := by
  classical
  rw [SampleableType.prEvent_uniformSample, SampleableType.prEvent_uniformSample,
    card_bad_eq v v' ρ good h h']

/-- A good view is as likely in both worlds. -/
theorem probOutput_eq (v v' : R → V) (ρ : V → R) (good : V → Prop)
    (h : ∀ r, good (v r) → v' (r + ρ (v r)) = v r)
    (h' : ∀ r, good (v' r) → v (r - ρ (v' r)) = v' r) (x : V) (hx : good x) :
    Pr{let y ← v <$> ($ᵗ R)}[y = x] = Pr{let y ← v' <$> ($ᵗ R)}[y = x] := by
  rw [prEvent_map, prEvent_map]
  have e := prEvent_eq v v' ρ good h h' (· = x)
  have k : ∀ w : R → V, Pr{let r ← $ᵗ R}[w r = x ∧ good (w r)] = Pr{let r ← $ᵗ R}[w r = x] := by
    intro w
    classical
    rw [SampleableType.prEvent_uniformSample, SampleableType.prEvent_uniformSample]
    congr 3
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    rintro rfl
    exact hx
  rw [← k v, ← k v']
  exact e

end Prob

/-! ### Functional closeness -/

/-- **`X` is within `ε` of `Y`** on every `[0, 1]`-valued observation: `ZK.PcsFresh`'s `CloseF`, restated. -/
def Close {γ : Type} (X Y : ProbComp γ) (ε : ℝ≥0∞) : Prop :=
  ∀ h : γ → ℝ≥0∞, (∀ a, h a ≤ 1) →
    ∑' a, Pr{let y ← X}[y = a] * h a ≤ ∑' a, Pr{let y ← Y}[y = a] * h a + ε

namespace Close

variable {γ δ : Type}

theorem tsum_mul_le_one (X : ProbComp γ) (h : γ → ℝ≥0∞) (hh : ∀ a, h a ≤ 1) :
    ∑' a, Pr{let y ← X}[y = a] * h a ≤ 1 :=
  (ENNReal.tsum_le_tsum fun a ↦ mul_le_of_le_one_right' (hh a)).trans (tsum_prEvent_eq_one X).le

theorem mono {X Y : ProbComp γ} {ε ε' : ℝ≥0∞} (h : Close X Y ε) (hε : ε ≤ ε') : Close X Y ε' :=
  fun g hg ↦ (h g hg).trans (by gcongr)

/-- **Dominance off a bad set**: if `X` is at most `Y` on every good outcome, `X` is within its bad outcomes'
weight of `Y`. -/
theorem of_le_on_good {X Y : ProbComp γ} (good : γ → Prop) [DecidablePred good]
    (hle : ∀ a, good a → Pr{let y ← X}[y = a] ≤ Pr{let y ← Y}[y = a]) :
    Close X Y (Pr{let y ← X}[¬ good y]) := fun g hg ↦ by
  rw [prEvent_eq_tsum_ite X (fun y ↦ ¬ good y), ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun a ↦ ?_
  by_cases ha : good a
  · simp only [ha, not_true_eq_false, ite_false, add_zero]
    gcongr
    exact hle a ha
  · simp only [ha, not_false_eq_true, ite_true]
    exact le_add_left (mul_le_of_le_one_right' (hg a))

/-- **A common prefix**, the continuations' distances averaged. -/
theorem bind_left (X : ProbComp γ) {f f' : γ → ProbComp δ} (ε : γ → ℝ≥0∞)
    (h : ∀ a, Close (f a) (f' a) (ε a)) :
    Close (X >>= f) (X >>= f') (∑' a, Pr{let y ← X}[y = a] * ε a) := fun g hg ↦ by
  rw [tsum_prEvent_bind_mul, tsum_prEvent_bind_mul, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun a ↦ ?_
  rw [← mul_add]
  gcongr
  exact h a g hg

end Close

section Close

variable {R V Ω : Type} [Fintype R] [AddCommGroup R] [SampleableType R]

/-- **Lemma 2, as closeness.** The real view is within the bad views' probability of the other world's. -/
theorem close_of_coupling (v v' : R → V) (ρ : V → R) (good : V → Prop)
    (h : ∀ r, good (v r) → v' (r + ρ (v r)) = v r)
    (h' : ∀ r, good (v' r) → v (r - ρ (v' r)) = v' r) :
    Close (v <$> ($ᵗ R)) (v' <$> ($ᵗ R)) (Pr{let r ← $ᵗ R}[¬ good (v r)]) := by
  classical
  have hc := Close.of_le_on_good (X := v <$> ($ᵗ R)) (Y := v' <$> ($ᵗ R)) good
    fun x hx ↦ (probOutput_eq v v' ρ good h h' x hx).le
  rwa [prEvent_map] at hc

/-- **Lemma 2 after side randomness.** The side randomness `ω ← X` (the root, the transcript so far) is drawn
first; the views, the shifts and the good set may depend on it. The distance is the bad views' probability. -/
theorem close_bind (X : ProbComp Ω) (v v' : Ω → R → V) (ρ : Ω → V → R) (good : Ω → V → Prop)
    (h : ∀ ω r, good ω (v ω r) → v' ω (r + ρ ω (v ω r)) = v ω r)
    (h' : ∀ ω r, good ω (v' ω r) → v ω (r - ρ ω (v' ω r)) = v' ω r) :
    Close (X >>= fun ω ↦ v ω <$> ($ᵗ R)) (X >>= fun ω ↦ v' ω <$> ($ᵗ R))
      (Pr{let ω ← X; let r ← $ᵗ R}[¬ good ω (v ω r)]) := by
  refine (Close.bind_left X (fun ω ↦ Pr{let r ← $ᵗ R}[¬ good ω (v ω r)])
    fun ω ↦ close_of_coupling (v ω) (v' ω) (ρ ω) (good ω) (h ω) (h' ω)).mono (le_of_eq ?_)
  exact (prEvent_bind_eq_tsum_prEvent _ _).symm

end Close

end V5z.Coupling
