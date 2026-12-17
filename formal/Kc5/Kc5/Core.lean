-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` WP-J1, WP-J2): `V5zCore.Kc5`'s statements `MergeY3`, `LinearCopyResidues`
-- and `ErrorsZero` proved, from the generic cleared numerators of `Kc5.Numerators` and `Kc5.Pole`.
import Kc5.Pole
import V5zCore.Kc5

/-!
# `V5zCore.Kc5`'s statements, proved

On `V5zCore.Kc5`'s wiring (`Wiring Row`: cells `Row × Fin 4`, terms `Row ⊕ Fin 11`, `Owns`, `PoleAt`, `Peeled`):

* `own W t`: the cells whose edges `t` owns (`mem_own`); `OwnsAt` is `PoleAt` (`ownsAt_iff`); `termDen` is the
  generic denominator `denom ℓ (mu σ (own W) t)` (`termDen_eq`).
* **The cleared forms in `RatFunc K`**: `copyPart · denom ℓ 2 = numA ℓ 2` and `errorsPart · denom ℓ 2 = numB ℓ 2`
  (`copyPart_mul_denom`, `errorsPart_mul_denom`).
* **`mergeY3 : MergeY3 K E`** (WP-J1).
* **`linearCopyResidues : W.LinearCopyResidues ℓ`** (WP-J1, characteristic 2).
* **`errorsZero : W.ErrorsZero ℓ`** (WP-J2): the induction along `Peeled`, each step `err_step`.
* **`p5z_of_rank`**: a rank on the terms under which every term has a pole where every other term with a pole
  ranks lower gives (P5z) (for WP-K2).
* **`card_round1`**, **`card_round1_le`** (WP-J2): under (P5z) and `Y³ ∉ K`, unless the copies hold and every
  error is zero, at most `n + d` values `α ∈ E` off the labels make `A(α) + Y³ B(α)` vanish, at most `2n + d`
  counting the labels; `d` the cells with a double pole (`dCount`), `d ≤ n`.
-/

set_option linter.unusedSectionVars false

open Finset Polynomial

namespace Kc5

open V5zCore.Kc5 (Wiring Cell Term MergeY3 pinCount)

section Bridge

variable {Row : Type*} [Fintype Row] [DecidableEq Row] (W : Wiring Row)

/-- The cells whose edges a term owns: a row its `X` and `Y` cells, a pin its cell. -/
def own : Term Row → Finset (Cell Row)
  | .inl r => {(r, 0), (r, 1)}
  | .inr k => {W.pinCell k}

theorem mem_own (t : Term Row) (c : Cell Row) : c ∈ own W t ↔ W.Owns t c := by
  cases t <;> simp [own, Wiring.Owns]

theorem ownsAt_iff (t : Term Row) (x : Cell Row) : OwnsAt W.σ (own W) t x ↔ W.PoleAt t x := by
  unfold OwnsAt Wiring.PoleAt
  rw [mem_own, mem_own, or_comm]

variable {K : Type*} [Field K]

theorem termDen_eq (ℓ : Cell Row → K) (t : Term Row) : W.termDen ℓ t = denom ℓ (mu W.σ (own W) t) := by
  rw [denom_mu]
  cases t with
  | inl r =>
    have hne : ((r, 0) : Cell Row) ≠ (r, 1) := by simp
    simp only [own, Wiring.termDen, Wiring.edgeDen]
    rw [prod_pair hne]
  | inr k => simp [own, Wiring.termDen, Wiring.edgeDen]

theorem denom_monic {ι : Type*} [Fintype ι] (a : ι → K) (k : ι → ℕ) : (denom a k).Monic :=
  monic_prod_of_monic _ _ fun x _ => (monic_X_add_C (a x)).pow (k x)

theorem algebraMap_ratFunc_injective : Function.Injective (algebraMap K[X] (RatFunc K)) :=
  IsFractionRing.injective K[X] (RatFunc K)

/-- A term over its denominator, times the common denominator, is the term's cofactor. -/
theorem div_mul_denom {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → K) {k m : ι → ℕ}
    (hm : ∀ x, m x ≤ k x) (e : K) :
    algebraMap K[X] (RatFunc K) (C e) / algebraMap K[X] (RatFunc K) (denom a m) *
        algebraMap K[X] (RatFunc K) (denom a k) =
      algebraMap K[X] (RatFunc K) (C e * cof a k m) := by
  have hne : algebraMap K[X] (RatFunc K) (denom a m) ≠ 0 := fun h =>
    (denom_monic a m).ne_zero ((map_eq_zero_iff _ algebraMap_ratFunc_injective).mp h)
  rw [← cof_mul_denom a hm, map_mul, map_mul, mul_comm (algebraMap _ _ (cof a k m)), ← mul_assoc,
    div_mul_cancel₀ _ hne]

theorem errorsPart_mul_denom (ℓ : Cell Row → K) (ε : Term Row → K) :
    W.errorsPart ℓ ε * algebraMap K[X] (RatFunc K) (denom ℓ fun _ => 2) =
      algebraMap K[X] (RatFunc K) (numB ℓ (fun _ => 2) W.σ (own W) ε) := by
  unfold Wiring.errorsPart numB
  rw [sum_mul, map_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [termDen_eq, div_mul_denom ℓ (fun x => mu_le_two W.σ (own W) t x)]

theorem copyPart_mul_denom (ℓ : Cell Row → K) (w : Cell Row → K) :
    W.copyPart ℓ w * algebraMap K[X] (RatFunc K) (denom ℓ fun _ => 2) =
      algebraMap K[X] (RatFunc K) (numA ℓ (fun _ => 2) W.σ w) := by
  unfold Wiring.copyPart numA
  rw [sum_mul, map_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [← denom_single ℓ c, div_mul_denom ℓ (fun x => by unfold single; split_ifs <;> omega)]

theorem errorsPart_eq_zero_iff (ℓ : Cell Row → K) (ε : Term Row → K) :
    W.errorsPart ℓ ε = 0 ↔ numB ℓ (fun _ => 2) W.σ (own W) ε = 0 := by
  have hD : algebraMap K[X] (RatFunc K) (denom ℓ fun _ => 2) ≠ 0 := fun h =>
    (denom_monic ℓ _).ne_zero ((map_eq_zero_iff _ algebraMap_ratFunc_injective).mp h)
  rw [← map_eq_zero_iff _ algebraMap_ratFunc_injective, ← errorsPart_mul_denom, mul_eq_zero,
    or_iff_left hD]

theorem copyPart_eq_zero_iff (ℓ : Cell Row → K) (w : Cell Row → K) :
    W.copyPart ℓ w = 0 ↔ numA ℓ (fun _ => 2) W.σ w = 0 := by
  have hD : algebraMap K[X] (RatFunc K) (denom ℓ fun _ => 2) ≠ 0 := fun h =>
    (denom_monic ℓ _).ne_zero ((map_eq_zero_iff _ algebraMap_ratFunc_injective).mp h)
  rw [← map_eq_zero_iff _ algebraMap_ratFunc_injective, ← copyPart_mul_denom, mul_eq_zero,
    or_iff_left hD]

/-- **The pole theorem's induction**: with `B`'s numerator zero, every peeled term has no error. -/
theorem errors_zero_of_peeled {ℓ : Cell Row → K} (hℓ : Function.Injective ℓ) {ε : Term Row → K}
    (hN : numB ℓ (fun _ => 2) W.σ (own W) ε = 0) {t : Term Row} (ht : W.Peeled t) : ε t = 0 := by
  induction ht with
  | step t x hx _ ih =>
    exact err_step hℓ hN ((ownsAt_iff W t x).mpr hx) fun s hst hsx =>
      ih s ((ownsAt_iff W s x).mp hsx) hst

/-- **`ErrorsZero`** (`V5Z_POLES.md` §3; WP-J2): under (P5z), with distinct labels, `B ≡ 0` forces every
error to zero. -/
theorem errorsZero (ℓ : Cell Row → K) : W.ErrorsZero ℓ := by
  intro hℓ hP ε hB t
  exact errors_zero_of_peeled W hℓ ((errorsPart_eq_zero_iff W ℓ ε).mp hB) (hP t)

/-- **`LinearCopyResidues`** (`V3.md` §2; WP-J1): with distinct labels, in characteristic 2, `A ≡ 0` iff `w` is
constant on `σ`'s cycles. -/
theorem linearCopyResidues [CharP K 2] (ℓ : Cell Row → K) : W.LinearCopyResidues ℓ := by
  intro hℓ w
  rw [copyPart_eq_zero_iff]
  exact linearCopy_residues hℓ W.σ w

/-- A rank on the terms for the peeling: each term has a pole at a cell where every other term with a pole ranks
lower. -/
def PeelRank (r : Term Row → ℕ) : Prop :=
  ∀ t, ∃ x, W.PoleAt t x ∧ ∀ s, W.PoleAt s x → s ≠ t → r s < r t

/-- **A rank gives (P5z)** (the form a structural proof of the deployed wiring can take, WP-K2). -/
theorem p5z_of_rank {r : Term Row → ℕ} (hr : PeelRank W r) : W.P5z := by
  intro t
  induction h : r t using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    obtain ⟨x, hx, hlow⟩ := hr t
    exact Wiring.Peeled.step t x hx fun s hs hst => ih (r s) (h ▸ hlow s hs hst) s rfl

end Bridge

/-- **`MergeY3`** (WP-J1): `1` and `θ ∉ K` are independent over `K`. -/
theorem mergeY3 (K E : Type*) [Field K] [Field E] [Algebra K E] : MergeY3 K E :=
  fun _ hθ _ _ h => merge_Y3 hθ h

section Count

variable {Row : Type*} [Fintype Row] [DecidableEq Row] (W : Wiring Row)
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [CharP K 2]

/-- A term's denominator over `E` at `α`. -/
theorem eval_map_termDen (ℓ : Cell Row → K) (t : Term Row) (α : E) :
    ((W.termDen ℓ t).map (algebraMap K E)).eval α =
      ∏ c ∈ own W t, ((α + algebraMap K E (ℓ c)) * (α + algebraMap K E (ℓ (W.σ c)))) := by
  rw [termDen_eq, denom_mu]
  simp [Polynomial.map_prod, eval_prod]

/-- The errors' part over `E`, term by term over `termDen`. -/
theorem errSum_own (ℓ : Cell Row → K) (ε : Term Row → K) (α : E) :
    errSum (fun x => algebraMap K E (ℓ x)) W.σ (own W) (fun t => algebraMap K E (ε t)) α =
      ∑ t, algebraMap K E (ε t) * (((W.termDen ℓ t).map (algebraMap K E)).eval α)⁻¹ := by
  unfold errSum
  simp only [eval_map_termDen]

/-- **The first challenge's count** (`V5Z_POLES.md` §1; WP-J2): under (P5z), with distinct labels and
`Y³ ∉ K`, unless `w` is constant on `σ`'s cycles and every error is zero, at most `n + d` values `α ∈ E` off the
labels make `A(α) + Y³ B(α)` vanish. -/
theorem card_round1 [Fintype E] [DecidableEq E] {ℓ : Cell Row → K} (hℓ : Function.Injective ℓ) (hP : W.P5z)
    (w : Cell Row → K) (ε : Term Row → K) {Y3 : E} (hY : Y3 ∉ Set.range (algebraMap K E))
    (hbad : ¬ ((∀ c, w (W.σ c) = w c) ∧ ∀ t, ε t = 0)) :
    (univ.filter fun α : E => (∀ x, α + algebraMap K E (ℓ x) ≠ 0) ∧
        copySum (fun x => algebraMap K E (ℓ x)) W.σ (fun x => algebraMap K E (w x)) α +
          Y3 * errSum (fun x => algebraMap K E (ℓ x)) W.σ (own W) (fun t => algebraMap K E (ε t)) α = 0).card ≤
      Fintype.card (Cell Row) + dCount W.σ (own W) :=
  card_round1_generic ℓ W.σ (own W) w ε hY
    (fun hA hB => ⟨(linearCopy_residues hℓ W.σ w).mp hA,
      fun t => errors_zero_of_peeled W hℓ hB (hP t)⟩) hbad

/-- **`(2n + d)/|E|`**: counting the labels too, at most `2n + d` values `α ∈ E` are a label's root or make
`A(α) + Y³ B(α)` vanish. -/
theorem card_round1_le [Fintype E] [DecidableEq E] {ℓ : Cell Row → K} (hℓ : Function.Injective ℓ)
    (hP : W.P5z) (w : Cell Row → K) (ε : Term Row → K) {Y3 : E} (hY : Y3 ∉ Set.range (algebraMap K E))
    (hbad : ¬ ((∀ c, w (W.σ c) = w c) ∧ ∀ t, ε t = 0)) :
    (univ.filter fun α : E => (∃ x, α + algebraMap K E (ℓ x) = 0) ∨
        copySum (fun x => algebraMap K E (ℓ x)) W.σ (fun x => algebraMap K E (w x)) α +
          Y3 * errSum (fun x => algebraMap K E (ℓ x)) W.σ (own W) (fun t => algebraMap K E (ε t)) α = 0).card ≤
      2 * Fintype.card (Cell Row) + dCount W.σ (own W) := by
  have h1 := card_round1 W hℓ hP w ε hY hbad
  have hlab : (univ.filter fun α : E => ∃ x, α + algebraMap K E (ℓ x) = 0) ⊆
      univ.image fun x => -algebraMap K E (ℓ x) := fun α hα => by
    obtain ⟨x, hx⟩ := (mem_filter.mp hα).2
    exact mem_image.mpr ⟨x, mem_univ _, (eq_neg_of_add_eq_zero_left hx).symm⟩
  have h2 : (univ.filter fun α : E => ∃ x, α + algebraMap K E (ℓ x) = 0).card ≤ Fintype.card (Cell Row) :=
    (card_le_card hlab).trans (card_image_le.trans (by simp))
  have hsub : (univ.filter fun α : E => (∃ x, α + algebraMap K E (ℓ x) = 0) ∨
        copySum (fun x => algebraMap K E (ℓ x)) W.σ (fun x => algebraMap K E (w x)) α +
          Y3 * errSum (fun x => algebraMap K E (ℓ x)) W.σ (own W) (fun t => algebraMap K E (ε t)) α = 0) ⊆
      (univ.filter fun α : E => ∃ x, α + algebraMap K E (ℓ x) = 0) ∪
        (univ.filter fun α : E => (∀ x, α + algebraMap K E (ℓ x) ≠ 0) ∧
          copySum (fun x => algebraMap K E (ℓ x)) W.σ (fun x => algebraMap K E (w x)) α +
            Y3 * errSum (fun x => algebraMap K E (ℓ x)) W.σ (own W) (fun t => algebraMap K E (ε t)) α = 0) := by
    intro α hα
    simp only [mem_filter, mem_univ, true_and, mem_union] at hα ⊢
    by_cases hx : ∃ x, α + algebraMap K E (ℓ x) = 0
    · exact Or.inl hx
    · push Not at hx
      exact Or.inr ⟨hx, hα.resolve_left (by push Not; exact hx)⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ Fintype.card (Cell Row) + (Fintype.card (Cell Row) + dCount W.σ (own W)) := Nat.add_le_add h2 h1
    _ = _ := by ring

end Count

end Kc5
