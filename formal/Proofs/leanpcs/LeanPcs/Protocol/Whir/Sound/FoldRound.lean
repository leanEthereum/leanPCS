/-
  LeanPcs.Protocol.Whir.Sound.FoldRound

  The fold-round lemma as a counting bound, from ArkLib's exact line agreement and the
  sumcheck's two roots.
-/

module

public import LeanPcs.Protocol.Whir.Sound.Tuple
public import LeanPcs.Protocol.ToArkLib.Whir.FoldInterleaved
import ToCslib.Data.Fin.Cases
import LeanVM.Protocol.ToArkLib.Whir.Counting
import Mathlib.Algebra.CharP.Two
public import LeanVM.Protocol.Whir.Sound.FoldRound

/-!
# A fold round

Annex B of leanVM's specification, `lem:fold-list` and the proof of
`thm:rbr`, "Fold challenge", and Protocol `fig:protocol`, step 1: a round of a level with running
claim `(Φ, σ)` on a word `Q` of `m + 1` lane variables reads a quadratic `q` with
`q(0) + q(1) = σ` (`QuadOK`, the sumcheck round `sumcheckRoundPoly 3 σ none`), draws `α`, and
continues with the claim `(Φ(α, ·), q(α))` on the fold `foldQ α Q`. Every round of a level is
analysed at the level's one degree `d` and threshold `A`. `QuadOK`, `pullT` and `foldEsc` are
those of `LeanVM.Protocol.Whir.Sound.FoldRound`.

* `card_foldEsc_le_of_pair`: **the fold-round lemma, counting form.** From the invariant
  `TViol κ dom Q Φ σ A d B` and a set of `X` challenges outside which a tuple agreeing with the
  fold on a set `S` of at least `A` columns is the fold of a pair of tuples agreeing with the
  halves of `Q` on all of `S`, at most `2 L + X` challenges `α`, `L` the list of `Q` at `(A, d)`,
  leave the fold escaping the invariant with `pullT B` (`foldEsc`). Outside the `X` challenges, a
  tuple agreeing with the fold on a set `S` is the fold of a tuple of `Q`'s list agreeing with `Q`
  on all of `S`, so it inherits the invariant, and its claim meets the quadratic at two points at
  most (`card_sumcheck_bad_le`).
* `card_foldEsc_le_interleaved`: `X = mca` from exact line agreement over every finite field, at a
  threshold above the degree (`exists_pair_of_lineExact_interleaved`).
-/

namespace LeanPcs.Protocol.Whir.Sound
open LeanVM.Protocol LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Verifier Polynomial Finset

@[expose] public section

variable {n m : ℕ}

/-! ## The round -/

variable (κ : ℕ) (dom : Fin n ↪ E) (Q : (Fin (m + 1) → Bool) → Fin n → E) (Φ : List E → E)
  (σ : E) (A d : ℕ)

open Classical in
/-- **A fold round**: from the invariant at `(A, d)` and `X` challenges outside which a tuple
agreeing with the fold on at least `A` columns is the fold of a pair agreeing with the halves of
`Q` there, every round polynomial with `q(0) + q(1) = σ` leaves at most `2 L + X` escaping
challenges, `L` the list of `Q`. -/
theorem card_foldEsc_le_of_pair {X : ℕ}
    (hpair : ∃ ex : Finset E, ex.card ≤ X ∧ ∀ s ∉ ex, ∀ (P : (Fin m → Bool) → E[X])
      (S : Finset (Fin n)), A ≤ S.card → (∀ u, (P u).degree < (d + 1 : ℕ)) →
      (∀ u, ∀ x ∈ S, (P u).eval (dom x) =
        (1 - s) * Q (Fin.cons false u) x + s * Q (Fin.cons true u) x) →
      ∃ P₀ P₁ : (Fin m → Bool) → E[X], (∀ u, (P₀ u).degree < (d + 1 : ℕ)) ∧
        (∀ u, (P₁ u).degree < (d + 1 : ℕ)) ∧ (∀ u, P u = (1 - C s) * P₀ u + C s * P₁ u) ∧
        ∀ u, ∀ x ∈ S, (P₀ u).eval (dom x) = Q (Fin.cons false u) x ∧
          (P₁ u).eval (dom x) = Q (Fin.cons true u) x)
    (hΦ : IsMultiaffine (m + 1 + κ) Φ) {B : ((Fin (m + 1) → Bool) → E[X]) → Prop}
    (hv : TViol κ dom Q Φ σ A d B) {quad : List E} (hq : QuadOK quad σ) :
    (foldEsc κ dom Q Φ A d B quad).card ≤ 2 * (tlist dom Q A d).card + X := by
  obtain ⟨c₀, c₁, c₂, rfl, hσ⟩ := hq
  obtain ⟨ex, hex, hgood⟩ := hpair
  set L := (tlist dom Q A d).filter B
  have hB₁ : (univ.filter fun α ↦ ∃ T ∈ L, polyEval [c₀, c₁, c₂] α =
      claimSum (fun r ↦ Φ (α :: r)) (foldRows α (msgsT κ T))).card ≤ 2 * (tlist dom Q A d).card := by
    refine (card_filter_exists_le L _ (N := 2) fun T hT ↦ ?_).trans ?_
    · obtain ⟨hT, hb⟩ := mem_filter.mp hT
      obtain ⟨hd, hag⟩ := (mem_tlist _ _ _ _ _).mp hT
      exact card_sumcheck_bad_le Φ hΦ (msgsT κ T) σ c₀ c₁ c₂ hσ (hv T hd hag hb)
    · rw [mul_comm]
      exact Nat.mul_le_mul_left _ (card_filter_le _ _)
  refine (card_le_card fun α hα ↦ ?_).trans ((card_union_le _ _).trans (Nat.add_le_add hB₁ hex))
  rw [mem_union]
  by_cases hαex : α ∈ ex
  · exact Or.inr hαex
  refine Or.inl ?_
  simp only [foldEsc, TViol, mem_filter, mem_univ, true_and, not_forall, not_not] at hα ⊢
  obtain ⟨U, hU, hag, hpull, hc⟩ := hα
  obtain ⟨P₀, P₁, hP₀, hP₁, hUeq, hS⟩ := hgood α hαex U _ hag
    (fun u ↦ by exact_mod_cast degree_lt_of_natDegree_le (hU u))
    (fun u x hx ↦ ((mem_agreeT _ _ _ _).mp hx) u)
  have hd₀ : DegLE d P₀ := fun u ↦ by have := natDegree_le_of_degree_lt (hP₀ u); omega
  have hd₁ : DegLE d P₁ := fun u ↦ by have := natDegree_le_of_degree_lt (hP₁ u); omega
  have hsub : agreeT dom U (foldQ α Q) ⊆ agreeT dom (joinT P₀ P₁) Q := fun x hx ↦ by
    rw [agreeT_joinT, Finset.mem_inter, mem_agreeT, mem_agreeT]
    exact ⟨fun u ↦ (hS u x hx).1, fun u ↦ (hS u x hx).2⟩
  have hd := degLE_joinT hd₀ hd₁
  refine ⟨joinT P₀ P₁, mem_filter.mpr ⟨(mem_tlist _ _ _ _ _).mpr ⟨hd, hag.trans (card_le_card hsub)⟩,
    hpull hag _ hd hsub⟩, ?_⟩
  rw [← tclaim_fold, ← hc]
  exact congrArg _ (funext fun u ↦ hUeq u)

/-- **A fold round by exact line agreement over every finite field**: from the invariant at `(A, d)`
with `A > d`, every round polynomial with `q(0) + q(1) = σ` leaves at most `2 L + mca` escaping
challenges, `L` the list of `Q`, whatever the number of lanes. -/
theorem card_foldEsc_le_interleaved {mca : ℕ} (hdA : d + 1 ≤ A)
    (hline : ∀ (F' : Type) [Field F'] [Finite F'] [DecidableEq F'] (dom' : Fin n ↪ F'),
      ReedSolomon.LineExactAgreementBound dom' (d + 1) A mca)
    (hΦ : IsMultiaffine (m + 1 + κ) Φ) {B : ((Fin (m + 1) → Bool) → E[X]) → Prop}
    (hv : TViol κ dom Q Φ σ A d B) {quad : List E} (hq : QuadOK quad σ) :
    (foldEsc κ dom Q Φ A d B quad).card ≤ 2 * (tlist dom Q A d).card + mca := by
  obtain ⟨ex, hex, hgood⟩ := exists_pair_of_lineExact_interleaved dom hdA hline
    (fun u ↦ Q (Fin.cons false u)) (fun u ↦ Q (Fin.cons true u))
  rw [Nat.floor_natCast] at hex
  exact card_foldEsc_le_of_pair κ dom Q Φ σ A d ⟨ex, hex, hgood⟩ hΦ hv hq

end
end LeanPcs.Protocol.Whir.Sound
