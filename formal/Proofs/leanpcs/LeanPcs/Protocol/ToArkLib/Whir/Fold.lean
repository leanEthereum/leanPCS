/-
  LeanPcs.Protocol.ToArkLib.Whir.Fold

  Uniform exact line agreement for Reed-Solomon codes: monotone in the threshold, and ArkLib's
  Johnson line count as an instance. Candidate for ArkLib.
-/

module

public import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.Johnson.Agreement
public import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.LineToAffine

/-!
# Uniform exact line agreement

ArkLib's `ReedSolomon.LineExactAgreementBound domain k A B`: every pair of words `f, g` has a set
of at most `B` exceptional challenges outside which every polynomial of degree below `k` agreeing
with the line `f + s (g − f)` on a set of at least `A` columns is the line of a pair agreeing with
`(f, g)` on that set. It is what the fold of Annex B of leanVM's specification, `lem:fold-list`,
consumes (`LeanPcs.Protocol.ToArkLib.Whir.FoldInterleaved`).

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
