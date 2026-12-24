-- Ported from `b928045d:formal/legacy/UniKeccakSound/UniKeccakSound/Flock/Instance.lean`: leanVM module style,
-- imports renamed; the interface instances (`kFlockSoundMain`, `kFlockSoundRec3` and their `err`, `good`,
-- `nv`, `nSteps` lemmas, over the legacy channel programs) are not ported; the rest unchanged.
-- Its origin, as the legacy header gave it:
-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Follows `formal/FlockSound/FlockSoundUni/Instance.lean`
-- and `Rec3Instance.lean` for the Keccak verifier's Flock phase.
module

public import Pi1.Flock.Keccak.Rec3

@[expose] public section

/-!
# The Keccak-f block's Flock rounds' errors

For the bad families `kBad F κ` (main line, sizes `dBoundK κ`, catching: `catchesK`) and `kBad3 F κ` (π1-rec3,
sizes `dBound3K κ`, Kronecker for the squares' challenge: `2^(7 + κ) − 1`, catching: `catches3K`): each round's sizes
summed, at most `max(7 + κ, 90)` (`sum_dBoundK_le`) and `2^(7 + κ) + 90` (`sum_dBound3K_le`).
-/

namespace UniKeccakSound.KF

open UniSound hiding rd
open UniStatement LeanVM.Parameters Finset
open scoped ENNReal

variable (F : KeccakVm.KeccakFlockSpec)

/-! ## The rounds' errors -/

theorem kRounds_getElem?_zero (κ : ℕ) (r0 : Compose.RoundSpec) : (kRounds κ r0)[0]? = some r0 := rfl

theorem kRounds_ns_succ_le (κ : ℕ) (r0 : Compose.RoundSpec) (j : ℕ) :
    (((kRounds κ r0)[j + 1]?).map (·.ns)).getD 0 ≤ 5 := by
  cases h : (kRounds κ r0)[j + 1]? with
  | none => simp
  | some s =>
    have hj : j + 1 < (kRounds κ r0).length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at h
      exact absurd h (by simp)
    have hs : s = (kRounds κ r0)[j + 1] := by
      rw [List.getElem?_eq_getElem hj] at h
      exact (Option.some.inj h).symm
    show s.ns ≤ 5
    rw [hs]
    have hl : (kRounds κ r0).length = 29 + κ := length_kRounds κ r0
    simp only [kRounds, kRoundsPre, List.getElem_append, List.length_append, List.length_cons,
      List.length_replicate, List.length_nil, List.getElem_replicate, List.getElem_cons]
    split_ifs <;> first | decide | (exfalso; omega)

theorem dBoundK_le (κ j i : ℕ) : dBoundK κ j i ≤ 15 := by
  unfold dBoundK
  split_ifs <;> omega

/-- **Round `j`'s error, times `|E|`, main line**: `7 + κ` for `τ`, at most `90` after. -/
theorem sum_dBoundK_le (κ j : ℕ) :
    ∑ i ∈ range ((((kRounds κ (r0Main κ))[j]?).map (·.ns)).getD 0 + 1), dBoundK κ j i ≤ max (7 + κ) 90 := by
  rcases j with _ | j
  · rw [kRounds_getElem?_zero]
    simp only [Option.map_some, Option.getD_some]
    have h : ∀ i ∈ range (6 + κ + 1), dBoundK κ 0 i = 1 := fun i _ ↦ by unfold dBoundK; rw [ite_eq_left rfl]
    rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    omega
  · have hns := kRounds_ns_succ_le κ (r0Main κ) j
    generalize (((kRounds κ (r0Main κ))[j + 1]?).map (·.ns)).getD 0 = n at hns ⊢
    calc ∑ i ∈ range (n + 1), dBoundK κ (j + 1) i
        ≤ ∑ _i ∈ range (n + 1), 15 := Finset.sum_le_sum fun i _ ↦ dBoundK_le κ (j + 1) i
      _ ≤ max (7 + κ) 90 := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
          exact le_trans (by omega : (n + 1) * 15 ≤ 90) (le_max_right _ _)

/-- **Round `j`'s error, times `|E|`, π1-rec3**: `2^(7 + κ) − 1` for the squares' challenge, at most `90` after. -/
theorem sum_dBound3K_le (κ j : ℕ) :
    ∑ i ∈ range ((((kRounds κ r0Rec3)[j]?).map (·.ns)).getD 0 + 1), dBound3K κ j i ≤ 2 ^ (7 + κ) + 90 := by
  rcases j with _ | j
  · rw [kRounds_getElem?_zero]
    simp [dBound3K]
    omega
  · have hns := kRounds_ns_succ_le κ r0Rec3 j
    generalize (((kRounds κ r0Rec3)[j + 1]?).map (·.ns)).getD 0 = n at hns ⊢
    calc ∑ i ∈ range (n + 1), dBound3K κ (j + 1) i
        ≤ ∑ _i ∈ range (n + 1), 15 :=
          Finset.sum_le_sum fun i _ ↦ by unfold dBound3K; rw [ite_eq_right (by omega)]; exact dBoundK_le κ _ i
      _ ≤ 2 ^ (7 + κ) + 90 := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
          exact le_trans (by omega : (n + 1) * 15 ≤ 90) (Nat.le_add_left 90 _)

/-! ## Flock's result, and the Fiat–Shamir layer's sizes -/

end UniKeccakSound.KF

end

