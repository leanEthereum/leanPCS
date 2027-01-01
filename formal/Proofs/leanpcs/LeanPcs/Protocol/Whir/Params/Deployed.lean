/-
  LeanPcs.Protocol.Whir.Params.Deployed

  A WHIR level's code from its certificate, and the arithmetic that puts the groups' escape
  probabilities within a power of two.
-/

module

public import LeanPcs.Protocol.Whir.Params.Unique
public import LeanPcs.Protocol.Compile.SpecRules.Grind
public import LeanPcs.Protocol.Whir.Sound.Spec
import LeanPcs.Protocol.Whir.Sound.Descent
public import LeanVM.Protocol.Whir.Params.Deployed

/-!
# The deployed WHIR parameters: codes and error arithmetic

A level's certificate (`Cert`, `Params.Cert`) gives its `κ` (the variables
left after its folds), its rate exponent, its threshold `Cert.A` (unique-decoding or Johnson) and
its list bound `Cert.list`.

* The error arithmetic, over `|E| = 2^192` (upstream's `LeanVM.Protocol.Whir.Params.div_card`): a
  count `N` with `N · 2^b ≤ |E|` is within `2^-b` (`div_card_le_pow`, `div_card_lt_one_pow`); the
  tail (`eTail_le_pow`), the query group after its grind (`eQ_le_pow`, `eQuery_lt_one_pow`), the
  out-of-domain point (`eOod_eq`), and a non-final level's query message with the next level's
  batching `λ` (`eQL_le_pow`).
* `mkCode c ℓ`: the level's code `RS[E, D_{κ,R}, 2^κ]` at the threshold `Cert.A`, folding `ℓ`
  variables; `code_facts`: a checked level's code reads its certificate.
-/

namespace LeanPcs.Protocol.Whir.Params
open LeanVM.Protocol.Whir.Params
open LeanVM.Protocol LeanVM.Protocol.Whir

@[expose] public section

section

open LeanVM.Parameters LeanPcs.Protocol.Compile LeanPcs.Protocol.Whir.Sound LeanVM.Protocol.Whir.Sound

/-! ## The error arithmetic -/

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

/-- The query group within `2^-b` after its grind. -/
theorem eQ_le_pow {P : LevelCode} {t b : ℕ} (hq : LeanVM.Parameters.Whir.queryGrindingBits ≤ b)
    (h : (P.A - 1) ^ t * 2 ^ (b - LeanVM.Parameters.Whir.queryGrindingBits) ≤ (2 ^ (P.κ + P.R)) ^ t) :
    (2 : ENNReal)⁻¹ ^ LeanVM.Parameters.Whir.queryGrindingBits * eQuery P t ≤ 2⁻¹ ^ b := by
  rw [eQuery_eq]
  calc (2 : ENNReal)⁻¹ ^ LeanVM.Parameters.Whir.queryGrindingBits *
        ((((P.A - 1) ^ t : ℕ) : ENNReal) * 2⁻¹ ^ ((P.κ + P.R) * t)) =
      (((P.A - 1) ^ t : ℕ) : ENNReal) * 2⁻¹ ^ (LeanVM.Parameters.Whir.queryGrindingBits + (P.κ + P.R) * t) := by
        rw [pow_add]; ring
    _ ≤ _ := natMul_inv_pow_le (by
      rw [pow_add, pow_mul]
      calc (P.A - 1) ^ t * 2 ^ b =
            (P.A - 1) ^ t * 2 ^ (b - LeanVM.Parameters.Whir.queryGrindingBits) *
              2 ^ LeanVM.Parameters.Whir.queryGrindingBits := by
            rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hq]
        _ ≤ (2 ^ (P.κ + P.R)) ^ t * 2 ^ LeanVM.Parameters.Whir.queryGrindingBits := Nat.mul_le_mul_right _ h
        _ = _ := by ring)

theorem eQuery_lt_one_pow {P : LevelCode} {t b : ℕ} (hq : LeanVM.Parameters.Whir.queryGrindingBits < b)
    (h : (P.A - 1) ^ t * 2 ^ (b - LeanVM.Parameters.Whir.queryGrindingBits) ≤ (2 ^ (P.κ + P.R)) ^ t) :
    eQuery P t < 1 := by
  rw [eQuery_eq]
  refine lt_of_le_of_lt (natMul_inv_pow_le (k := 1) ?_)
    (by rw [pow_one, ENNReal.inv_lt_one]; norm_num)
  rw [pow_mul]
  calc (P.A - 1) ^ t * 2 ^ 1 ≤ (P.A - 1) ^ t * 2 ^ (b - LeanVM.Parameters.Whir.queryGrindingBits) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    _ ≤ _ := h

/-- The out-of-domain point's escape is `C(L', 2) κ / |E|`. -/
theorem eOod_eq {P P' : LevelCode} (hκ : 1 ≤ P.κ) :
    LeanPcs.Protocol.Whir.Sound.eOod P P' = (((Sound.LevelCode.listMax P').choose 2 * P.κ : ℕ) : ENNReal) /
      Fintype.card E := by
  obtain ⟨m, hm⟩ : ∃ m, P.κ = m + 1 := ⟨P.κ - 1, by omega⟩
  have hq1 : (Fintype.card E : ENNReal)⁻¹ * Fintype.card E = 1 :=
    ENNReal.inv_mul_cancel (by simp [Fintype.card_ne_zero]) (by simp)
  rw [LeanPcs.Protocol.Whir.Sound.eOod, hm, Nat.add_sub_cancel, ENNReal.div_eq_inv_mul, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_mul, Nat.cast_pow]
  generalize (Fintype.card E : ENNReal) = q at hq1 ⊢
  generalize (((Sound.LevelCode.listMax P').choose 2 : ℕ) : ENNReal) = C
  generalize ((m + 1 : ℕ) : ENNReal) = k
  calc q⁻¹ ^ (m + 1) * (C * (k * q ^ m)) = q⁻¹ * (C * k) * (q⁻¹ * q) ^ m := by ring
    _ = q⁻¹ * (C * k) := by rw [hq1, one_pow, mul_one]

/-- A non-final level's query message and the next level's batching `λ`, within `2^-bits` after
its query grind. -/
theorem eQL_le_pow {P P' : LevelCode} {t bits : ℕ} (hq : LeanVM.Parameters.Whir.queryGrindingBits ≤ bits)
    (h : ((P.A - 1) ^ t * 2 ^ 192 + (t + 1) * Sound.LevelCode.listMax P' * (2 ^ (P.κ + P.R)) ^ t) *
      2 ^ (bits - LeanVM.Parameters.Whir.queryGrindingBits) ≤ (2 ^ (P.κ + P.R)) ^ t * 2 ^ 192) :
    (2 : ENNReal)⁻¹ ^ Whir.queryGrindingBits * (eQuery P t + LeanPcs.Protocol.Whir.Sound.eLam P' t) ≤ 2⁻¹ ^ bits := by
  rw [eQuery_eq, LeanPcs.Protocol.Whir.Sound.eLam, div_card]
  rw [← pow_mul] at h
  generalize ha : (P.A - 1) ^ t = a at h ⊢
  generalize hb : (t + 1) * Sound.LevelCode.listMax P' = b at h ⊢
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
  calc (2 : ENNReal)⁻¹ ^ LeanVM.Parameters.Whir.queryGrindingBits *
        (((a * 2 ^ 192 + b * 2 ^ K : ℕ) : ENNReal) * 2⁻¹ ^ (K + 192)) =
      ((a * 2 ^ 192 + b * 2 ^ K : ℕ) : ENNReal) *
        2⁻¹ ^ (LeanVM.Parameters.Whir.queryGrindingBits + (K + 192)) := by
        rw [pow_add (2⁻¹ : ENNReal) LeanVM.Parameters.Whir.queryGrindingBits]; ring
    _ ≤ _ := natMul_inv_pow_le (by
      calc (a * 2 ^ 192 + b * 2 ^ K) * 2 ^ bits =
            (a * 2 ^ 192 + b * 2 ^ K) * 2 ^ (bits - LeanVM.Parameters.Whir.queryGrindingBits) *
              2 ^ LeanVM.Parameters.Whir.queryGrindingBits := by
            rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hq]
        _ ≤ 2 ^ K * 2 ^ 192 * 2 ^ LeanVM.Parameters.Whir.queryGrindingBits := Nat.mul_le_mul_right _ h
        _ = 2 ^ (LeanVM.Parameters.Whir.queryGrindingBits + (K + 192)) := by
          rw [Nat.add_comm LeanVM.Parameters.Whir.queryGrindingBits, pow_add, pow_add])

/-! ## The codes -/

/-- A level's code from its certificate and its folds: threshold `Cert.A`. -/
def mkCode (c : Params.Cert) (ℓ : ℕ) : LevelCode :=
  if h : c.κ + c.R ≤ 64 ∧ 1 ≤ c.R then ⟨c.κ, c.R, ℓ, c.A, h.1, h.2⟩
  else ⟨0, 1, ℓ, 1, by omega, le_rfl⟩

theorem mkCode_eq {c : Params.Cert} {ℓ : ℕ} (h : c.κ + c.R ≤ 64 ∧ 1 ≤ c.R) :
    mkCode c ℓ = ⟨c.κ, c.R, ℓ, c.A, h.1, h.2⟩ := by
  rw [mkCode]
  split_ifs
  rfl

/-- A checked level's code reads its certificate. -/
theorem code_facts {c : Params.Cert} {ℓ : ℕ} (h : c.κ + c.R ≤ 64 ∧ 1 ≤ c.R) :
    (mkCode c ℓ).κ = c.κ ∧ (mkCode c ℓ).R = c.R ∧ (mkCode c ℓ).A = c.A ∧
      (mkCode c ℓ).n = c.n ∧ (mkCode c ℓ).deg = c.D ∧ Sound.LevelCode.listMax (mkCode c ℓ) = c.list := by
  rw [mkCode_eq h]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end

end

end LeanPcs.Protocol.Whir.Params
