/-
  LeanPcs.Protocol.Whir.Sound.Descent

  A good trace descends to a level-0 list member whose stack is not bad.
-/

module

public import LeanPcs.Protocol.Whir.Sound.Spec

/-!
# The descent of a good trace

`traceGood codes 0 (lvl0Pred μ Bad) tr cs` (`Spec`) says that the final polynomial of the trace
does not satisfy level 0's predicate pulled back through every round and level. Unfolding the
pull-backs gives the descent the agreement-set extractor computes:

* `exists_of_not_predFrom`: within a level, a tuple failing the predicate after its rounds has,
  at each round going back, a tuple agreeing with the unfolded word on all of the agreement set
  with the fold, failing the predicate before it, down to a tuple of the level's lanes of degree
  at most `d` agreeing with the level's oracle on at least the threshold `A`.
* `exists_of_traceGood`: across levels, through the polynomial of each next tuple's message
  (`nextPred`), down to level `i`'s lanes.
* `exists_good_candidate`: at level 0, a list member at level 0's threshold, so its stack is a
  candidate of the committed word, and not bad.

The descent as an algorithm (`descendRounds`, `descendTrace`) decodes each round's tuple from the
agreement set with an `ExactDecoder`: the tuple of degree at most `d` agreeing with the word on a
set of more than `d` columns is unique (`exact_unique`), and erasure decoding finds it.
-/

namespace LeanPcs.Protocol.Whir.Sound

open Spec.Field LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier LeanPcs.Protocol.Whir
  LeanPcs.Protocol.EndToEnd Polynomial Finset

@[expose] public section

/-- **The descent within a level**: a tuple failing the predicate after the rounds `rs` has a
tuple of `m + |rs|` lanes failing the level's predicate, of degree at most `d` and agreeing with
the oracle on at least `A` columns when `rs` is not empty. -/
theorem exists_of_not_predFrom {n : ℕ} (dom : Fin n ↪ E) (d A : ℕ) (O : ℕ → Fin n → E)
    (B : TPred) :
    ∀ (rs : List E) (m : ℕ) (U : (Fin m → Bool) → E[X]), ¬ predFrom dom d A O rs B m U →
      ∃ k, ∃ T : (Fin k → Bool) → E[X], k = m + rs.length ∧ ¬ B k T ∧
        (rs ≠ [] → DegLE d T ∧ A ≤ (agreeT dom T (rowsOf k O)).card) := by
  intro rs
  induction rs using List.reverseRecOn with
  | nil => intro m U h; exact ⟨m, U, rfl, h, fun h' ↦ absurd rfl h'⟩
  | append_singleton rs r ih =>
    intro m U h
    rw [predFrom_concat] at h
    simp only [pullT, not_imp, not_forall] at h
    obtain ⟨hA, T₁, hd₁, hsub, hT₁⟩ := h
    by_cases hne : rs = []
    · subst hne
      refine ⟨m + 1, T₁, by simp, hT₁, fun _ ↦ ⟨hd₁, ?_⟩⟩
      simp only [foldsA_nil] at hA hsub
      exact hA.trans (card_le_card hsub)
    · obtain ⟨k, T, hk, hT, hrest⟩ := ih (m + 1) T₁ hT₁
      exact ⟨k, T, by rw [hk]; simp; omega, hT, fun _ ↦ hrest hne⟩

/-- Within a level: a tuple failing the predicate after the level's rounds descends to one of the
level's lanes failing it before them, close to the oracle when the level folds. -/
private theorem exists_of_not_roundPred (codes : ℕ → LevelCode) (cs : List (ℕ × ℕ × Word))
    {i : ℕ} {B : List (ℕ × ℕ × Word) → TPred} {rounds : List E}
    {U : (Fin 0 → Bool) → E[X]} (hlen : rounds.length = (codes i).ℓ)
    (hbad : ¬ roundPred i (codes i) B rounds cs 0 U) :
    ∃ T : (Fin (codes i).ℓ → Bool) → E[X], ¬ B cs (codes i).ℓ T ∧
      (1 ≤ (codes i).ℓ → DegLE (codes i).deg T ∧
        (codes i).A ≤ (agreeT (codes i).dom T (rowsOf (codes i).ℓ (laneO i cs (codes i).n))).card) := by
  obtain ⟨k, T, hk, hT, hrest⟩ := exists_of_not_predFrom (codes i).dom (codes i).deg
    (codes i).A (laneO i cs (codes i).n) (B cs) rounds 0 U hbad
  rw [hlen, zero_add] at hk
  subst hk
  refine ⟨T, hT, fun h1 ↦ hrest ?_⟩
  intro h0; rw [h0] at hlen; simp at hlen; omega

/-- **The descent across levels**: a good trace from level `i` has a tuple of level `i`'s lanes
failing its predicate, of the level's degree and agreeing with its oracle on at least its
threshold when the level folds at least once. -/
theorem exists_of_traceGood (codes : ℕ → LevelCode) (cs : List (ℕ × ℕ × Word)) :
    ∀ (tr : WhirTrace) (i : ℕ) (B : List (ℕ × ℕ × Word) → TPred), traceGood codes i B tr cs →
      ∃ T : (Fin (codes i).ℓ → Bool) → E[X], ¬ B cs (codes i).ℓ T ∧
        (1 ≤ (codes i).ℓ → DegLE (codes i).deg T ∧
          (codes i).A ≤
            (agreeT (codes i).dom T (rowsOf (codes i).ℓ (laneO i cs (codes i).n))).card) := by
  intro tr
  induction tr with
  | final rounds folded =>
    intro i B h
    obtain ⟨⟨-, hlen, hbad⟩, -⟩ := h
    exact exists_of_not_roundPred codes cs hlen hbad
  | mid rounds rest ih =>
    intro i B h
    obtain ⟨hκ, hlen, h⟩ := h
    obtain ⟨T', hT', -⟩ := ih (i + 1) _ h
    have hbad : ¬ roundPred i (codes i) B rounds cs 0 fun _ ↦
        msgPoly (codes i).κ (joinMsg hκ (msgT (codes (i + 1)).κ T')) := fun hb ↦ hT' fun h' ↦ by
      cases h'
      exact hb
    exact exists_of_not_roundPred codes cs hlen hbad

/-- A level-0 tuple at level 0's threshold whose stacks are not all bad has a candidate of the
committed word that is not bad. -/
theorem good_candidate_of_tuple {μ R : ℕ} (P₀ : LevelCode) (hμ : laneBits ≤ μ)
    (hκ : P₀.κ = μ - laneBits) (hR : P₀.R = R) (hℓ : P₀.ℓ = laneBits) (hthr : P₀.deg < P₀.A)
    (Bad : Column μ → Prop) (cs : List (ℕ × ℕ × Word)) (T : (Fin P₀.ℓ → Bool) → E[X])
    (hT : ¬ lvl0Pred μ Bad cs P₀.ℓ T) (hd : DegLE P₀.deg T)
    (hag : P₀.A ≤ (agreeT P₀.dom T (rowsOf P₀.ℓ (laneO 0 cs P₀.n))).card) :
    ∃ q ∈ Candidates μ R P₀.A (wordOf cs 0), ¬ Bad q := by
  obtain ⟨κ, R', ℓ, A, h64, hR1⟩ := P₀
  dsimp only at hκ hR hℓ hthr hT hd hag ⊢
  subst hκ hR hℓ
  obtain ⟨q, hq, hUq⟩ := exists_candidate_of_tuple hμ h64 hthr cs T hd hag
  refine ⟨q, hq, fun hb ↦ hT fun _ q' hq' ↦ ?_⟩
  have : q' = q := eq_of_blockOf_eq hμ fun u ↦ by
    have h1 := hq' ((bitsEquiv laneBits).symm u)
    have h2 := hUq ((bitsEquiv laneBits).symm u)
    rw [Equiv.apply_symm_apply] at h1 h2
    exact h1.symm.trans h2
  rw [this]
  exact hb

/-- **A good trace ends on a good candidate**: at level 0, with level 0's code on the stack's
`μ` variables and `2^6` lanes and its threshold above its degree, some candidate of the committed
word at level 0's threshold is not bad. -/
theorem exists_good_candidate (codes : ℕ → LevelCode) {μ R : ℕ} (hμ : laneBits ≤ μ)
    (hκ₀ : (codes 0).κ = μ - laneBits) (hR₀ : (codes 0).R = R) (hℓ₀ : (codes 0).ℓ = laneBits)
    (hthr : (codes 0).deg < (codes 0).A) (Bad : Column μ → Prop) (tr : WhirTrace)
    (cs : List (ℕ × ℕ × Word)) (h : traceGood codes 0 (lvl0Pred μ Bad) tr cs) :
    ∃ q ∈ Candidates μ R (codes 0).A (wordOf cs 0), ¬ Bad q := by
  obtain ⟨T, hT, hrest⟩ := exists_of_traceGood codes cs tr 0 (lvl0Pred μ Bad) h
  obtain ⟨hd, hag⟩ := hrest (by rw [hℓ₀]; decide)
  exact good_candidate_of_tuple (codes 0) hμ hκ₀ hR₀ hℓ₀ hthr Bad cs T hT hd hag

/-! ## The descent as an algorithm -/

end
end LeanPcs.Protocol.Whir.Sound
