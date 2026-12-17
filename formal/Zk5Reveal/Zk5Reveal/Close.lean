-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-N; `docs/membership/V5Z_HIDING.md` §1, "Hence").
import Zk5Reveal.Table

/-!
# Over all three words: within `Pr[Bad]` of uniform

`V5Z_HIDING.md` §1, "Hence": over uniform `x`-, `c`- and `e`-words, `(X, C, Y, V)` is within `|K|^{11 − N}` of
uniform on `E⁴`. In counts (`revealed5_close`): for every set `A ⊂ E⁴`, with `n` the number of words `(x, c, e)`
whose revealed values fall in `A` and `b = |Bad t|`,

  `n · |E|⁴ ≤ |A| · |K|^{3N} + b · |K|^{2N} · |E|⁴` and `|A| · |K|^{3N} ≤ n · |E|⁴ + b · |K|^{2N} · |E|⁴`,

that is `|Pr[(X, C, Y, V) ∈ A] − |A|/|E|⁴| ≤ b/|K|^N ≤ |K|^{11}/|K|^N` (`card_bad_le`). Each `x ∉ Bad t` puts exactly
`|A| · |K|^{2N}/|E|⁴` words `(c, e)` in `A` (`card_mem_revealed5`); each `x ∈ Bad t` between `0` and `|K|^{2N}`.
-/

set_option linter.unusedSectionVars false

namespace Zk5Reveal

open ZkAlg V5zCore

variable {K E : Type*} [Field K] [Fintype K] [DecidableEq K] [Field E] [Fintype E] [DecidableEq E]
  [Algebra K E] [CubicOver K E] [CharP E 2]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Counting over a product, one coordinate at a time. -/
theorem card_filter_prod {α β : Type*} [Fintype α] [Fintype β] (p : α → β → Prop)
    [∀ a b, Decidable (p a b)] :
    (Finset.univ.filter fun ab : α × β ↦ p ab.1 ab.2).card = ∑ a, (Finset.univ.filter fun b ↦ p a b).card := by
  simp only [Finset.card_filter]
  rw [Fintype.sum_prod_type]

/-- The number of bad `x`-words. -/
noncomputable def badCount (t : ι → K) : ℕ := by
  classical exact (Finset.univ.filter fun x ↦ x ∈ Bad t).card

/-- **Off the bad set, `|A| · |K|^{2N}` = `|E|⁴ ·` the number of `(c, e)` revealing into `A`.** -/
theorem card_mem_revealed5 {s : E} (hs : s ∉ Set.range (algebraMap K E)) {L : K → E → E} {κ : E}
    {t : ι → K} (hL : LagrangeAt L κ s t) (ht : Function.Injective fun i ↦ S (t i))
    (hN : 6 ≤ Fintype.card ι) {x : ι → K} (hx : x ∉ Bad t) (w : E × E × E × E) (A : Finset (E × E × E × E)) :
    (Finset.univ.filter fun ce : (ι → K) × (ι → K) ↦ revealed5 L s t w x ce.1 ce.2 ∈ A).card *
        Fintype.card E ^ 4 = A.card * Fintype.card K ^ (2 * Fintype.card ι) := by
  obtain ⟨k, hk⟩ : ∃ k, (Finset.univ.filter fun ce ↦ lin L s t x ce = 0).card = k := ⟨_, rfl⟩
  have hfib : ∀ r, (Finset.univ.filter fun ce : (ι → K) × (ι → K) ↦
      revealed5 L s t w x ce.1 ce.2 = r).card = k := by
    intro r
    rw [← hk, ← card_fiber_affine (lin L s t x) (lin_surjective hs hL ht hN hx)
      (w.1 + ∑ i, algebraMap K E (x i) * L (t i) s, w.2.1 + ∑ i, algebraMap K E (x i) * L (t i) (s + 1),
        w.2.2.1, w.2.2.2) r]
    congr 1
    exact Finset.filter_congr fun ce _ ↦ by rw [revealed5_eq]
  have htot : Fintype.card K ^ (2 * Fintype.card ι) = Fintype.card E ^ 4 * k := by
    have h := Finset.card_eq_sum_card_fiberwise (f := fun ce : (ι → K) × (ι → K) ↦ revealed5 L s t w x ce.1 ce.2)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _))
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun] at h
    simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod] at h
    rw [two_mul, pow_add, h]
    ring
  have hA : (Finset.univ.filter fun ce : (ι → K) × (ι → K) ↦ revealed5 L s t w x ce.1 ce.2 ∈ A).card =
      A.card * k := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun ce : (ι → K) × (ι → K) ↦ revealed5 L s t w x ce.1 ce.2)
      (s := Finset.univ.filter fun ce : (ι → K) × (ι → K) ↦ revealed5 L s t w x ce.1 ce.2 ∈ A) (t := A)
      (fun ce hce ↦ (Finset.mem_filter.1 hce).2)]
    calc ∑ r ∈ A, _ = ∑ _r ∈ A, k := Finset.sum_congr rfl fun r hr ↦ by
          rw [← hfib r]
          congr 1
          ext ce
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hr, h⟩⟩
      _ = A.card * k := by rw [Finset.sum_const, smul_eq_mul]
  rw [hA, htot]
  ring

/-- **`(X, C, Y, V)` over all three words is within `Pr[Bad]` of uniform**, in counts. -/
theorem revealed5_close {s : E} (hs : s ∉ Set.range (algebraMap K E)) {L : K → E → E} {κ : E}
    {t : ι → K} (hL : LagrangeAt L κ s t) (ht : Function.Injective fun i ↦ S (t i))
    (hN : 6 ≤ Fintype.card ι) (w : E × E × E × E) (A : Finset (E × E × E × E)) :
    let n := (Finset.univ.filter fun xce : (ι → K) × (ι → K) × (ι → K) ↦
      revealed5 L s t w xce.1 xce.2.1 xce.2.2 ∈ A).card
    n * Fintype.card E ^ 4 ≤ A.card * Fintype.card K ^ (3 * Fintype.card ι) +
        badCount t * Fintype.card K ^ (2 * Fintype.card ι) * Fintype.card E ^ 4 ∧
      A.card * Fintype.card K ^ (3 * Fintype.card ι) ≤ n * Fintype.card E ^ 4 +
        badCount t * Fintype.card K ^ (2 * Fintype.card ι) * Fintype.card E ^ 4 := by
  classical
  intro n
  let T : (ι → K) → ℕ := fun x ↦
    (Finset.univ.filter fun ce : (ι → K) × (ι → K) ↦ revealed5 L s t w x ce.1 ce.2 ∈ A).card
  have hn : n = ∑ x, T x := card_filter_prod (fun x (ce : (ι → K) × (ι → K)) ↦
    revealed5 L s t w x ce.1 ce.2 ∈ A)
  have hgood : ∀ x ∉ Bad t, T x * Fintype.card E ^ 4 = A.card * Fintype.card K ^ (2 * Fintype.card ι) := fun x hx ↦ card_mem_revealed5 hs hL ht hN hx w A
  have hTle : ∀ x, T x ≤ Fintype.card K ^ (2 * Fintype.card ι) := by
    intro x
    refine (Finset.card_le_univ _).trans_eq ?_
    rw [Fintype.card_prod, Fintype.card_fun, ← pow_add, two_mul]
  have hAle : A.card ≤ Fintype.card E ^ 4 := by
    refine (Finset.card_le_univ _).trans_eq ?_
    simp only [Fintype.card_prod]; ring
  have hb : badCount t = (Finset.univ.filter fun x ↦ x ∈ Bad t).card := by
    unfold badCount; congr
  have hK3 : Fintype.card K ^ (3 * Fintype.card ι) = Fintype.card (ι → K) * Fintype.card K ^ (2 * Fintype.card ι) := by
    rw [Fintype.card_fun, ← pow_add]; congr 1; ring
  -- split the sum over `x` at the bad set
  have hsplit : ∀ f : (ι → K) → ℕ, ∑ x, f x =
      ∑ x ∈ Finset.univ.filter (fun x ↦ x ∈ Bad t), f x + ∑ x ∈ Finset.univ.filter (fun x ↦ x ∉ Bad t), f x :=
    fun f ↦ (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hgoodsum : ∑ x ∈ Finset.univ.filter (fun x ↦ x ∉ Bad t), T x * Fintype.card E ^ 4 =
      ∑ x ∈ Finset.univ.filter (fun x ↦ x ∉ Bad t), A.card * Fintype.card K ^ (2 * Fintype.card ι) :=
    Finset.sum_congr rfl fun x hx ↦ hgood x (Finset.mem_filter.1 hx).2
  have hbadsum : ∑ x ∈ Finset.univ.filter (fun x ↦ x ∈ Bad t), T x * Fintype.card E ^ 4 ≤ badCount t * Fintype.card K ^ (2 * Fintype.card ι) * Fintype.card E ^ 4 := by
    rw [hb, mul_assoc, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun x _ ↦ Nat.mul_le_mul_right _ (hTle x)
  have hne : (Finset.univ.filter fun x ↦ x ∉ Bad t).card ≤ Fintype.card (ι → K) := Finset.card_le_univ _
  have hcards : (Finset.univ.filter fun x ↦ x ∈ Bad t).card + (Finset.univ.filter fun x ↦ x ∉ Bad t).card =
      Fintype.card (ι → K) := Finset.card_filter_add_card_filter_not _
  have hnE : n * Fintype.card E ^ 4 = ∑ x, T x * Fintype.card E ^ 4 := by rw [hn, Finset.sum_mul]
  constructor
  · rw [hnE, hsplit, hgoodsum, Finset.sum_const, smul_eq_mul, hK3]
    have : (Finset.univ.filter fun x ↦ x ∉ Bad t).card * (A.card * Fintype.card K ^ (2 * Fintype.card ι)) ≤
        A.card * (Fintype.card (ι → K) * Fintype.card K ^ (2 * Fintype.card ι)) := by
      calc _ = A.card * ((Finset.univ.filter fun x ↦ x ∉ Bad t).card * Fintype.card K ^ (2 * Fintype.card ι)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hne)
    omega
  · rw [hnE, hsplit, hgoodsum, Finset.sum_const, smul_eq_mul, hK3, ← hcards, hb]
    have h1 : (Finset.univ.filter fun x ↦ x ∈ Bad t).card * Fintype.card K ^ (2 * Fintype.card ι) * A.card ≤
        (Finset.univ.filter fun x ↦ x ∈ Bad t).card * Fintype.card K ^ (2 * Fintype.card ι) * Fintype.card E ^ 4 := Nat.mul_le_mul_left _ hAle
    have h2 : A.card * (((Finset.univ.filter fun x ↦ x ∈ Bad t).card +
        (Finset.univ.filter fun x ↦ x ∉ Bad t).card) * Fintype.card K ^ (2 * Fintype.card ι)) =
        (Finset.univ.filter fun x ↦ x ∈ Bad t).card * Fintype.card K ^ (2 * Fintype.card ι) * A.card +
          (Finset.univ.filter fun x ↦ x ∉ Bad t).card * (A.card * Fintype.card K ^ (2 * Fintype.card ι)) := by ring
    rw [h2]
    have h3 : 0 ≤ ∑ x ∈ Finset.univ.filter (fun x ↦ x ∈ Bad t), T x * Fintype.card E ^ 4 := Nat.zero_le _
    omega

end Zk5Reveal
