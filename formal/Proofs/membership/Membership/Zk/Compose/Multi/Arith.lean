-- New here: the arithmetic of the bound for several proofs.
module

public import Membership.Zk.Compose.Multi.Abort

/-!
# Several proofs: the errors fit `zkMultiBound`

`multi_arith`: with each proof of at most `2^33` calls (an environment's, the model's and the transfer's oracles'), the
errors of `zeroKnowledgeMulti_of` are at most `zkMultiBound k Q`.
With no request, they are the transfer of the distinguisher's own calls, `Q² / 2^508`, which `zkMultiBound 0 Q` is.
-/

@[expose] public section

namespace Membership.Zk.Compose

open Security.Membership (proofCalls)

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1100 in
/-- **The errors fit `zkMultiBound`**, with each proof of at most `2^33` calls. -/
theorem multi_arith (k Q : Nat) :
    (k * (gapError (Q + k * proofCalls) + (Multi.chainError (Q + k * proofCalls) +
        ((Q + k * proofCalls + proofCalls : Nat) : Rat) ^ 2 / 2 ^ 508)) +
        ((Q + k * proofCalls : Nat) : Rat) ^ 2 / 2 ^ 508) +
      k * (2 * Multi.chainError (Q + k * proofCalls)) ≤ Security.Membership.zkMultiBound k Q := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Security.Membership.zkMultiBound]
  unfold gapError Multi.chainError layoutError endError Security.Membership.zkMultiBound envCalls
  push_cast
  have hp : (proofCalls : Rat) = 2 ^ 33 := by norm_num [proofCalls]
  have hp0 : (0 : Rat) ≤ proofCalls := Nat.cast_nonneg _
  have hK : (1 : Rat) ≤ k := by exact_mod_cast hk
  have hq : (0 : Rat) ≤ Q := Nat.cast_nonneg Q
  set K : Rat := (k : Rat)
  set q : Rat := (Q : Rat)
  set a : Rat := q + K * proofCalls + proofCalls with ha_def
  set X : Rat := 2 * q + K * proofCalls + proofCalls with hX_def
  have ha : a ≤ X := by rw [ha_def, hX_def]; linarith
  have ha0 : 0 ≤ a := by rw [ha_def]; positivity
  have hX : 2 ^ 34 ≤ X := by rw [hX_def, hp]; nlinarith
  have hK0 : 0 ≤ K := by linarith
  -- the linear terms
  have h1 : K * (a / 2 ^ 122) + 3 * (K * (a / 2 ^ 121)) ≤ 7 * (K * X) / 2 ^ 122 := by
    have : K * a ≤ K * X := mul_le_mul_of_nonneg_left ha hK0
    have e : K * (a / 2 ^ 122) + 3 * (K * (a / 2 ^ 121)) = 7 * (K * a) / 2 ^ 122 := by ring
    rw [e]
    linarith
  -- the quadratic terms
  have h2 : K * (a ^ 2 / 2 ^ 198) + 3 * (K * (a ^ 2 / 2 ^ 197)) ≤ 7 * (K * X ^ 2) / 2 ^ 198 := by
    have hsq : a ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ ha0 ha 2
    have : K * a ^ 2 ≤ K * X ^ 2 := mul_le_mul_of_nonneg_left hsq hK0
    have e : K * (a ^ 2 / 2 ^ 198) + 3 * (K * (a ^ 2 / 2 ^ 197)) = 7 * (K * a ^ 2) / 2 ^ 198 := by ring
    rw [e]
    linarith
  -- the layouts' terms
  have h3 : 3 * (K * (2 * ((q + K * proofCalls + 2 ^ 84 + 2 ^ 35) / 2 ^ 189))) ≤ K * X / 2 ^ 122 := by
    have hb : q + K * proofCalls + 2 ^ 84 + 2 ^ 35 ≤ X + 2 ^ 85 := by rw [hX_def]; linarith
    have hb' : 6 * (X + 2 ^ 85) / 2 ^ 189 ≤ X / 2 ^ 122 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hin : 6 * (q + K * proofCalls + 2 ^ 84 + 2 ^ 35) / 2 ^ 189 ≤ X / 2 ^ 122 :=
      calc 6 * (q + K * proofCalls + 2 ^ 84 + 2 ^ 35) / 2 ^ 189 ≤ 6 * (X + 2 ^ 85) / 2 ^ 189 := by
            apply div_le_div_of_nonneg_right _ (by positivity); linarith
        _ ≤ X / 2 ^ 122 := hb'
    calc 3 * (K * (2 * ((q + K * proofCalls + 2 ^ 84 + 2 ^ 35) / 2 ^ 189))) =
          K * (6 * (q + K * proofCalls + 2 ^ 84 + 2 ^ 35) / 2 ^ 189) := by ring
      _ ≤ K * (X / 2 ^ 122) := mul_le_mul_of_nonneg_left hin hK0
      _ = K * X / 2 ^ 122 := by ring
  -- the transfer's terms
  have h5 : K * ((q + K * proofCalls + proofCalls) ^ 2 / 2 ^ 508) + (q + K * proofCalls) ^ 2 / 2 ^ 508 ≤
      K * X ^ 2 / 2 ^ 198 := by
    have hb1 : q + K * proofCalls + proofCalls ≤ 2 ^ 57 * X := by rw [hX_def, hp]; nlinarith
    have hb2 : q + K * proofCalls ≤ 2 ^ 57 * X := by linarith
    have hs1 : (q + K * proofCalls + proofCalls) ^ 2 ≤ (2 ^ 57 * X) ^ 2 := pow_le_pow_left₀ (by positivity) hb1 2
    have hs2 : (q + K * proofCalls) ^ 2 ≤ (2 ^ 57 * X) ^ 2 := pow_le_pow_left₀ (by positivity) hb2 2
    have hX2 : 0 ≤ X ^ 2 := sq_nonneg X
    have : K * ((q + K * proofCalls + proofCalls) ^ 2 / 2 ^ 508) ≤ K * ((2 ^ 57 * X) ^ 2 / 2 ^ 508) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs1 (by positivity)) hK0
    have h' : (q + K * proofCalls) ^ 2 / 2 ^ 508 ≤ K * ((2 ^ 57 * X) ^ 2 / 2 ^ 508) := by
      calc _ ≤ (2 ^ 57 * X) ^ 2 / 2 ^ 508 := div_le_div_of_nonneg_right hs2 (by positivity)
        _ ≤ _ := le_mul_of_one_le_left (by positivity) hK
    have e : K * ((2 ^ 57 * X) ^ 2 / 2 ^ 508) = K * X ^ 2 / 2 ^ 394 := by ring
    have hle : K * X ^ 2 / 2 ^ 394 * 2 ≤ K * X ^ 2 / 2 ^ 198 := by
      have : 0 ≤ K * X ^ 2 := mul_nonneg hK0 hX2
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hX' : X = 2 * q + K * proofCalls + proofCalls := hX_def
  have h6 : 0 ≤ (q + K * proofCalls) ^ 2 / 2 ^ 508 := by positivity
  rw [← ha_def] at *
  nlinarith [h1, h2, h3, h5, h6]

end Membership.Zk.Compose

end
