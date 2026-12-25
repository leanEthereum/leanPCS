/-
  LeanPcs.Protocol.ToArkLib.Whir.Fold

  The fold of interleaved words by exact line agreement: outside few challenges, every tuple of
  polynomials agreeing with the fold on a set is the fold of a pair agreeing with the halves on the
  same set. Candidate for ArkLib.
-/

module

public import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.Johnson.Agreement
public import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.LineToAffine

/-!
# Folding by exact line agreement

Annex B of the leanVM specification (`doc/leanvm/body/b-polynomial-commitment-scheme.tex`),
`lem:fold-list`, in the per-agreement-set form the agreement-set extractor descends by. An
interleaved word with lanes `ρ` and halves `f`, `g` folds at `s` to `(1 − s) f + s g`, lane by
lane.

* `exists_pair_of_lineExact`: if the Reed-Solomon code of degree below `k` has ArkLib's uniform
  exact line agreement `ReedSolomon.LineExactAgreementBound domain k A B`, at most `|ρ| ⌊B⌋₊`
  challenges `s` are exceptional, and for every other `s` every tuple `P` of degree below `k`
  agreeing with the fold on a set `S` of at least `A` columns is `(1 − s) P₀ + s P₁` for a pair of
  degree below `k` agreeing with `(f, g)` on all of `S`. The exceptional set is the union of the
  lanes' (the row-union factor `|ρ|`); each lane's line is `f + s (g − f)`.
* `lineExactAgreementBound_mono_threshold`: a larger threshold keeps the bound.
* `lineExactAgreementBound_johnson`: ArkLib's Johnson count as uniform exact line agreement, at the
  threshold `⌈(√ρ₋ + η) n⌉₊` with `ρ₋ = D / n`.
-/

namespace LeanPcs.Protocol.Whir

open Finset Polynomial ReedSolomon.HiddenDerivative

@[expose] public section

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]

/-- A larger threshold keeps a uniform exact line agreement bound. -/
theorem lineExactAgreementBound_mono_threshold {domain : ι ↪ F} {k A A' : ℕ} {B : ℝ}
    (h : ReedSolomon.LineExactAgreementBound domain k A B) (hA : A ≤ A') :
    ReedSolomon.LineExactAgreementBound domain k A' B := fun f g ↦
  (h f g).imp fun _ hex ↦ ⟨hex.1, fun z hz P hP hagree ↦ hex.2 z hz P hP (hA.trans hagree)⟩

/-- **ArkLib's Johnson line count as uniform exact line agreement.** For the Reed-Solomon code of
dimension `D + 1` on `n` points with `1 ≤ D ≤ n - 2` and `0 < η`, every pair of words has at most
`johnsonExceptionCount n D ⌈a n⌉₊ η` exceptional challenges at the threshold `⌈a n⌉₊`,
`a = √(D / n) + η`. The counting core of `ReedSolomon.mcaError_affineLine_johnson_le`. -/
theorem lineExactAgreementBound_johnson {n D : ℕ} {η : ℝ} (domain : Fin n ↪ F) (hD : 1 ≤ D)
    (hDn : D ≤ n - 2) (hη : 0 < η) :
    ReedSolomon.LineExactAgreementBound domain (D + 1) ⌈johnsonAgreement n D η * n⌉₊
      (johnsonExceptionCount n D ⌈johnsonAgreement n D η * n⌉₊ η) := by
  intro f g
  obtain ⟨ex, hcard, hgood⟩ :=
    ReedSolomon.exists_johnson_line_exactCorrelatedPair_ceil domain f g hD hDn hη
  refine ⟨ex, hcard, fun z hz P hP hagree ↦ ?_⟩
  obtain ⟨pair, hp0, hp1, heq, hset⟩ := hgood z hz P hP (by convert hagree)
  refine ⟨pair.1, pair.2, hp0, hp1, ?_, ?_⟩
  · simpa [ReedSolomon.correlatedPairSpecialization] using heq
  · ext i
    have hi := congrArg (i ∈ ·) hset
    simp only [ReedSolomon.mem_polynomialAgreementSet, ReedSolomon.mem_commonPolynomialAgreementSet,
      eq_iff_iff] at hi ⊢
    simpa using hi

end
end LeanPcs.Protocol.Whir
