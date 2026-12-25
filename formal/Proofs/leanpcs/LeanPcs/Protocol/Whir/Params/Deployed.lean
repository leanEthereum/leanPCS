/-
  LeanPcs.Protocol.Whir.Params.Deployed

  The codes of every admissible WHIR ladder of the deployed opening, from a table of Johnson
  certificates, with the check, by kernel evaluation, that every group escapes with probability at
  most `2^-securityBits`; what the round-by-round analysis takes of them.
-/

module

public import LeanPcs.Protocol.Whir.Params.Cert
public import LeanPcs.Protocol.Compile.SpecRules.Grind
public import LeanPcs.Protocol.Whir.Sound.Spec
import LeanPcs.Protocol.Whir.Sound.Descent

/-!
# The deployed WHIR parameters

In order:

* the levels' certificates (`certTable`) and the check of a shape (`shapeOK`), passed by every
  admissible shape (`shapeOK_all`);
* the codes of the levels (`codesOf`) and what the round-by-round analysis takes of them.

## The certificates and the check

For each admissible pair `(μ, R)` (`Spec.Whir.Admissible`, stacks of `2^16` to
`2^30`), `certTable` gives one `Cert` per level of the ladder `Whir.ladder μ R`: the level's `κ`
(the variables left after its folds) and rate exponent, its Johnson slack `η = e / 2^22` and the
bracket `s / 2^40 ≤ √ρ₋ ≤ (s + 1) / 2^40`. The table is untrusted data, written by
`scripts/whir-params/gen.py`: from level 1 on the slack balances the fold group against the query
group; level 0 takes the largest slack at which its groups pass, which shortens its list. Level `i`
is the code `RS[E, D_{κ,R}, 2^κ]` analysed at the threshold `A = thrHi` (`codesOf μ R i`), every
round of the level at that one threshold and the degree `d = 2^κ − 1`. `shapeOK μ R` checks, in
natural numbers:

* each certificate (`Cert.OK`) and the ladder's arithmetic: `κ_i + ℓ_i = κ_(i−1)` with
  `κ_(−1) = μ`, the rates, `κ + R ≤ 64`, at least one fold;
* the list each level's rounds face, at most `jl n A d`, defined (`n d < A²`);
* each level's fold group, `(2 jl + 2^(ℓ−1) excHi) / |E| ≤ 2^-securityBits`, `excHi` a bound on
  ArkLib's exceptional challenges of one lane's line (`Cert.lineExact`), `2^(ℓ−1)` the lanes a
  round folds to at most;
* each level's queries, `((A − 1)/n)^t ≤ 2^-(securityBits − q)`, `q = Whir.queryGrindingBits`;
* each level with a next one: its query message with the next level's batching `λ`,
  `((A − 1)/n)^t + (t + 1) L'/|E| ≤ 2^-(securityBits − q)`, and the next level's out-of-domain
  point, `C(L', 2) κ / |E| ≤ 2^-securityBits`, with `1 ≤ κ`;
* level 0: its rate is the shape's, it folds the `2^6` lanes, its list is at most `2^12`, and the
  stacked opening's batching with the ring's map, `(maxStackedClaims + 1) L₀ ≤ 2^64`, so
  `2^-securityBits` over `|E| = 2^192`.

`shapeOK_all`: every admissible shape passes, by kernel evaluation.
-/

namespace LeanPcs.Protocol.Whir.Params

@[expose] public section

section

open Spec.Field

/-- A level's list bound, `jl n A d` at the threshold `A = thrHi` and the degree `d = 2^κ − 1`. -/
def listOf (c : Cert) : ℕ := jl c.n c.thrHi c.D

end

/-!
## The deployed WHIR parameters

Level `i` of a shape is the code `mkCode (certOf μ R i) (foldOf μ R i)` (`codesOf μ R i`). From
`shapeOK μ R = true` (`shapeOK_all`, every admissible shape):

* `deployedBounds`: each level's fold rounds, from its certificate's exact line agreement
  (`Cert.lineExact`), the fold group within `εmsg = 2^-securityBits`;
* `ladderOK_of_chain`: the ladder's groups (`MidOK`, `FinalOK`) within `εmsg`;
* `listMax₀ μ R`, level 0's list bound, at most `2^12`, with the batching row `lambda_row` and
  the candidates' count `card_candidates_le`;
* **`deployedStackedSpec`**: `verifyStackedOpening μ R claims` from `StackedPre` at level 0's
  threshold `thr0Of μ R`, with lead `eBatch J (listMax₀ μ R)`.
-/

section

open Spec.Field LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier LeanPcs.Protocol.Whir
  LeanPcs.Protocol.Whir.Sound LeanPcs.Protocol.EndToEnd

/-! ### The error arithmetic -/

/-- `N · 2^-b ≤ 2^-k` from `N · 2^k ≤ 2^b`. -/
theorem natMul_inv_pow_le {N b k : ℕ} (h : N * 2 ^ k ≤ 2 ^ b) :
    (N : ENNReal) * 2⁻¹ ^ b ≤ 2⁻¹ ^ k := by
  rcases le_or_gt k b with hkb | hkb
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkb
    have h' : 2 ^ k * N ≤ 2 ^ k * 2 ^ m := by rw [← pow_add]; linarith
    have hN : N ≤ 2 ^ m := Nat.le_of_mul_le_mul_left h' (by positivity)
    have h1 : (N : ENNReal) * 2⁻¹ ^ m ≤ 1 :=
      calc (N : ENNReal) * 2⁻¹ ^ m ≤ 2 ^ m * 2⁻¹ ^ m := by gcongr; exact_mod_cast hN
        _ = 1 := by rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
    calc (N : ENNReal) * 2⁻¹ ^ (k + m) = 2⁻¹ ^ k * ((N : ENNReal) * 2⁻¹ ^ m) := by ring
      _ ≤ 2⁻¹ ^ k * 1 := by gcongr
      _ = _ := mul_one _
  · have hN : N = 0 := by
      by_contra h0
      have h1 := Nat.pow_lt_pow_right (by norm_num : 1 < 2) hkb
      have h2 : 2 ^ k ≤ N * 2 ^ k := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h0)
      omega
    simp [hN]

theorem div_card (N : ℕ) : (N : ENNReal) / Fintype.card E = N * 2⁻¹ ^ 192 := by
  rw [Spec.Field.E.card, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, ENNReal.inv_pow]

/-- A count `N` with `N · 2^b ≤ |E|`: `N/|E|` is within `2^-b`. -/
theorem div_card_le_pow {N b : ℕ} (h : N * 2 ^ b ≤ 2 ^ 192) :
    (N : ENNReal) / Fintype.card E ≤ 2⁻¹ ^ b := by
  rw [div_card]
  exact natMul_inv_pow_le h

/-- A count `N` with `N · 2^b ≤ |E|`, `1 ≤ b`: `N/|E|` is below `1`. -/
theorem div_card_lt_one_pow {N b : ℕ} (hb : 1 ≤ b) (h : N * 2 ^ b ≤ 2 ^ 192) :
    (N : ENNReal) / Fintype.card E < 1 := by
  refine lt_of_le_of_lt (div_card_le_pow h) ?_
  exact pow_lt_one₀ (by positivity) (ENNReal.inv_lt_one.mpr (by norm_num)) (by omega)

/-- The tail's escape is within `2^-b` for `b ≤ 191`. -/
theorem eTail_le_pow {b : ℕ} (hb : b ≤ 191) : eTail ≤ 2⁻¹ ^ b := by
  rw [eTail, show (2 : ENNReal) = ((2 : ℕ) : ENNReal) by norm_num]
  refine div_card_le_pow ?_
  calc 2 * 2 ^ b = 2 ^ (b + 1) := by ring
    _ ≤ 2 ^ 192 := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem eQuery_eq (P : LevelCode) (t : ℕ) :
    eQuery P t = (((P.A - 1) ^ t : ℕ) : ENNReal) * 2⁻¹ ^ ((P.κ + P.R) * t) := by
  rw [eQuery, Nat.cast_pow (P.A - 1), pow_mul, ← mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv]
  norm_cast

/-- The query group within `2^-b` after its grind. -/
theorem eQ_le_pow {P : LevelCode} {t b : ℕ} (hq : Spec.Whir.queryGrindingBits ≤ b)
    (h : (P.A - 1) ^ t * 2 ^ (b - Spec.Whir.queryGrindingBits) ≤ (2 ^ (P.κ + P.R)) ^ t) :
    (2 : ENNReal)⁻¹ ^ Spec.Whir.queryGrindingBits * eQuery P t ≤ 2⁻¹ ^ b := by
  rw [eQuery_eq]
  calc (2 : ENNReal)⁻¹ ^ Spec.Whir.queryGrindingBits *
        ((((P.A - 1) ^ t : ℕ) : ENNReal) * 2⁻¹ ^ ((P.κ + P.R) * t)) =
      (((P.A - 1) ^ t : ℕ) : ENNReal) * 2⁻¹ ^ (Spec.Whir.queryGrindingBits + (P.κ + P.R) * t) := by
        rw [pow_add]; ring
    _ ≤ _ := natMul_inv_pow_le (by
      rw [pow_add, pow_mul]
      calc (P.A - 1) ^ t * 2 ^ b =
            (P.A - 1) ^ t * 2 ^ (b - Spec.Whir.queryGrindingBits) *
              2 ^ Spec.Whir.queryGrindingBits := by
            rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hq]
        _ ≤ (2 ^ (P.κ + P.R)) ^ t * 2 ^ Spec.Whir.queryGrindingBits := Nat.mul_le_mul_right _ h
        _ = _ := by ring)

theorem eQuery_lt_one_pow {P : LevelCode} {t b : ℕ} (hq : Spec.Whir.queryGrindingBits < b)
    (h : (P.A - 1) ^ t * 2 ^ (b - Spec.Whir.queryGrindingBits) ≤ (2 ^ (P.κ + P.R)) ^ t) :
    eQuery P t < 1 := by
  rw [eQuery_eq]
  refine lt_of_le_of_lt (natMul_inv_pow_le (k := 1) ?_)
    (by rw [pow_one, ENNReal.inv_lt_one]; norm_num)
  rw [pow_mul]
  calc (P.A - 1) ^ t * 2 ^ 1 ≤ (P.A - 1) ^ t * 2 ^ (b - Spec.Whir.queryGrindingBits) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    _ ≤ _ := h

/-- The out-of-domain point's escape is `C(L', 2) κ / |E|`. -/
theorem eOod_eq {P P' : LevelCode} (hκ : 1 ≤ P.κ) :
    eOod P P' = ((P'.listMax.choose 2 * P.κ : ℕ) : ENNReal) / Fintype.card E := by
  obtain ⟨m, hm⟩ : ∃ m, P.κ = m + 1 := ⟨P.κ - 1, by omega⟩
  have hq1 : (Fintype.card E : ENNReal)⁻¹ * Fintype.card E = 1 :=
    ENNReal.inv_mul_cancel (by simp [Fintype.card_ne_zero]) (by simp)
  rw [eOod, hm, Nat.add_sub_cancel, ENNReal.div_eq_inv_mul, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_mul, Nat.cast_pow]
  generalize (Fintype.card E : ENNReal) = q at hq1 ⊢
  generalize ((P'.listMax.choose 2 : ℕ) : ENNReal) = C
  generalize ((m + 1 : ℕ) : ENNReal) = k
  calc q⁻¹ ^ (m + 1) * (C * (k * q ^ m)) = q⁻¹ * (C * k) * (q⁻¹ * q) ^ m := by ring
    _ = q⁻¹ * (C * k) := by rw [hq1, one_pow, mul_one]

/-- A non-final level's query message and the next level's batching `λ`, within `2^-bits` after
its query grind. -/
theorem eQL_le_pow {P P' : LevelCode} {t bits : ℕ} (hq : Spec.Whir.queryGrindingBits ≤ bits)
    (h : ((P.A - 1) ^ t * 2 ^ 192 + (t + 1) * P'.listMax * (2 ^ (P.κ + P.R)) ^ t) *
      2 ^ (bits - Spec.Whir.queryGrindingBits) ≤ (2 ^ (P.κ + P.R)) ^ t * 2 ^ 192) :
    (2 : ENNReal)⁻¹ ^ Spec.Whir.queryGrindingBits * (eQuery P t + eLam P' t) ≤ 2⁻¹ ^ bits := by
  rw [eQuery_eq, eLam, div_card]
  rw [← pow_mul] at h
  generalize ha : (P.A - 1) ^ t = a at h ⊢
  generalize hb : (t + 1) * P'.listMax = b at h ⊢
  generalize hK : (P.κ + P.R) * t = K at h ⊢
  have hinv (m : ℕ) : (2 : ENNReal) ^ m * 2⁻¹ ^ m = 1 := by
    rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
  have hsum : (a : ENNReal) * 2⁻¹ ^ K + (b : ENNReal) * 2⁻¹ ^ 192 =
      ((a * 2 ^ 192 + b * 2 ^ K : ℕ) : ENNReal) * 2⁻¹ ^ (K + 192) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    calc (a : ENNReal) * 2⁻¹ ^ K + (b : ENNReal) * 2⁻¹ ^ 192 =
        (a : ENNReal) * 2⁻¹ ^ K * (2 ^ 192 * 2⁻¹ ^ 192) + (b : ENNReal) * 2⁻¹ ^ 192 *
          (2 ^ K * 2⁻¹ ^ K) := by rw [hinv, hinv, mul_one, mul_one]
      _ = _ := by ring
  rw [hsum]
  calc (2 : ENNReal)⁻¹ ^ Spec.Whir.queryGrindingBits *
        (((a * 2 ^ 192 + b * 2 ^ K : ℕ) : ENNReal) * 2⁻¹ ^ (K + 192)) =
      ((a * 2 ^ 192 + b * 2 ^ K : ℕ) : ENNReal) *
        2⁻¹ ^ (Spec.Whir.queryGrindingBits + (K + 192)) := by
        rw [pow_add (2⁻¹ : ENNReal) Spec.Whir.queryGrindingBits]; ring
    _ ≤ _ := natMul_inv_pow_le (by
      calc (a * 2 ^ 192 + b * 2 ^ K) * 2 ^ bits =
            (a * 2 ^ 192 + b * 2 ^ K) * 2 ^ (bits - Spec.Whir.queryGrindingBits) *
              2 ^ Spec.Whir.queryGrindingBits := by
            rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hq]
        _ ≤ 2 ^ K * 2 ^ 192 * 2 ^ Spec.Whir.queryGrindingBits := Nat.mul_le_mul_right _ h
        _ = 2 ^ (Spec.Whir.queryGrindingBits + (K + 192)) := by
          rw [Nat.add_comm Spec.Whir.queryGrindingBits, pow_add, pow_add])

/-! ### The codes -/

/-- A level's code from its certificate and its folds: threshold `thrHi`. -/
def mkCode (c : Cert) (ℓ : ℕ) : LevelCode :=
  if h : c.κ + c.R ≤ 64 ∧ 1 ≤ c.R then ⟨c.κ, c.R, ℓ, c.thrHi, h.1, h.2⟩
  else ⟨0, 1, ℓ, 1, by omega, le_rfl⟩

theorem mkCode_eq {c : Cert} {ℓ : ℕ} (h : c.κ + c.R ≤ 64 ∧ 1 ≤ c.R) :
    mkCode c ℓ = ⟨c.κ, c.R, ℓ, c.thrHi, h.1, h.2⟩ := by
  rw [mkCode]
  split_ifs
  rfl

/-- A checked level's code reads its certificate. -/
theorem code_facts {c : Cert} {ℓ : ℕ} (h : c.κ + c.R ≤ 64 ∧ 1 ≤ c.R) :
    (mkCode c ℓ).κ = c.κ ∧ (mkCode c ℓ).R = c.R ∧ (mkCode c ℓ).A = c.thrHi ∧
      (mkCode c ℓ).n = c.n ∧ (mkCode c ℓ).deg = c.D ∧ (mkCode c ℓ).listMax = listOf c := by
  rw [mkCode_eq h]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### The levels -/

/-! ### The shapes -/

/-! ### Level 0's list -/

/-! ### The stacked opening -/

end

end

end LeanPcs.Protocol.Whir.Params
