/-
  LeanPcs.Protocol.Whir.Params.Unique

  The exact line agreement of a level analysed in the unique-decoding regime, from ArkLib's
  unique-decoding correlated agreement, and of the level any certificate names.
-/

module

public import LeanPcs.Protocol.Whir.Params.Cert
import ArkLib.Data.CodingTheory.ProximityGap.BCIKS20.CurveUniqueAgreement

/-!
# The unique-decoding regime

leanPCS analyses its level `0` in the unique-decoding regime ([BCIKS20] Theorem 4.1): the code of
`2^κ` coefficients on `n = 2^(κ+R)` points has distance `d = n − 2^κ + 1`, a word agrees with at
most one codeword on `udThr κ R = n − ⌊(d − 1)/2⌋` points, and a fold round's exceptional
challenges are at most `n`.

* `lineExact_unique`: **the code has uniform exact line agreement at the threshold `udThr κ R`,
  at most `n` exceptional challenges per pair of words**, over any finite field and domain of `n`
  points: ArkLib's `ProximityGap.lineExactAgreementBound_unique` at the relative radius
  `⌊(n − 2^κ)/2⌋/n`, at most the relative unique-decoding radius `(1 − 2^κ/n)/2`.
* `Cert.lineExactA`: the code of a valid certificate has uniform exact line agreement at its
  threshold `Cert.A`, at most `Cert.exc` exceptional challenges per pair of words, over any finite
  field: `lineExact_unique` in the unique-decoding regime, `Cert.lineExact` at the Johnson bound.
-/

namespace LeanPcs.Protocol.Whir.Params
open LeanVM.Protocol.Whir.Params
open LeanVM.Protocol LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Params

open NNReal

@[expose] public section

/-- The relative radius `⌊(N − k)/2⌋/N` is at most the relative unique-decoding radius
`(1 − k/N)/2`. -/
private theorem udRadius_le {N k : ℕ} (hk : k ≤ N) (hN : 0 < N) :
    ((((N - k) / 2 : ℕ) : ℝ≥0) / N) ≤ ((1 : ℝ≥0) - k / N) / 2 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_div, NNReal.coe_sub (by
      rw [div_le_one (by exact_mod_cast hN)]
      exact_mod_cast hk), NNReal.coe_div]
  push_cast
  rw [div_le_div_iff₀ hN' (by norm_num), sub_mul, div_mul_cancel₀ _ hN'.ne']
  have h2 : 2 * ((N - k) / 2) ≤ N - k := Nat.mul_div_le (N - k) 2
  have h2' : ((2 * ((N - k) / 2) : ℕ) : ℝ) ≤ ((N - k : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast [Nat.cast_sub hk] at h2'
  nlinarith

/-- The threshold at the relative radius `⌊(N − k)/2⌋/N`: `N − ⌊(N − k)/2⌋`. -/
private theorem ceil_udRadius {N k : ℕ} (hN : 0 < N) :
    ⌈(N : ℝ) * (1 - ((((N - k) / 2 : ℕ) : ℝ≥0) / N : ℝ≥0))⌉₊ = N - (N - k) / 2 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have htn : (N - k) / 2 ≤ N := (Nat.div_le_self _ _).trans (Nat.sub_le N k)
  rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast, mul_sub, mul_one,
    mul_div_cancel₀ _ hN'.ne', ← Nat.cast_sub htn, Nat.ceil_natCast]

/-- **The unique-decoding code has uniform exact line agreement**: at the threshold `udThr κ R`,
at most `n = 2^(κ+R)` exceptional challenges per pair of words, over any finite field. -/
theorem lineExact_unique {F : Type} [Field F] [Finite F] [DecidableEq F] {κ R : ℕ}
    (domain : Fin (2 ^ (κ + R)) ↪ F) :
    ReedSolomon.LineExactAgreementBound domain (2 ^ κ) (Cert.udThr κ R)
      ((2 ^ (κ + R) : ℕ) : ℝ) := by
  have hk : 2 ^ κ ≤ 2 ^ (κ + R) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hN : 0 < 2 ^ (κ + R) := Nat.two_pow_pos _
  have : NeZero (2 ^ κ) := ⟨by positivity⟩
  have hδ := udRadius_le hk hN
  rw [← Fintype.card_fin (2 ^ (κ + R)),
    ← ReedSolomon.relativeUniqueDecodingRadius_RS_eq (α := domain) (by simpa using hk)] at hδ
  have h := ProximityGap.lineExactAgreementBound_unique domain (by simpa using hk) _ hδ
  rwa [Fintype.card_fin, ceil_udRadius hN] at h

end

end LeanPcs.Protocol.Whir.Params

namespace LeanVM.Protocol.Whir.Params.Cert

@[expose] public section

variable {c : Cert}

/-- **The code of a valid certificate has uniform exact line agreement** at its threshold
`Cert.A`, at most `Cert.exc` exceptional challenges per pair of words, over any finite field. -/
theorem lineExactA (h : c.Valid) {F : Type} [Field F] [Finite F] [DecidableEq F]
    (domain : Fin c.n ↪ F) :
    ReedSolomon.LineExactAgreementBound domain (2 ^ c.κ) c.A c.exc := by
  unfold A exc
  unfold Valid at h
  split_ifs at h ⊢ with he
  · exact LeanPcs.Protocol.Whir.Params.lineExact_unique (κ := c.κ) (R := c.R) domain
  · exact c.lineExact h domain

end

end LeanVM.Protocol.Whir.Params.Cert
