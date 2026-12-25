module

public import LeanPcs.Zk.IdealWorld
public import LeanPcs.Zk.Stop.Real

/-!
# leanPCS is zero knowledge

`zeroKnowledge_holds : Security.LeanPcs.ZeroKnowledge zkSimulator`, from the transfer (`Stop/Real.lean`), the steps of
the
masked layouts' chain (`LeanPcs.Zk.Masked`) in leanPCS's layout (`leanPcsLayout`, its facts proved in
`Masked/Instance.lean`) with the distinguisher as the environment (`envOf`), and `Simulator.lean`
(`zeroKnowledge_of_steps`). Every world after the real one runs the opening that stops at the first fold challenge
of level `0` in `K`, on both sides of the Fiat-Shamir run (`stopInK`, `stopScript`), and so does the simulator:

| step | from | to | error |
| --- | --- | --- | --- |
| `RealCloseRom` | the real world | `romWorld` = `romWorldE (envOf D)` | `(Q + 2^82)² / 2^508` |
| `RomCloseLazy` | `romWorldE (envOf D)` | `lazyWorld false realPick` | `lazyError Q` |
| `LazyCloseFake` | `lazyWorld false realPick` | `lazyWorld false fakePick` | `wordsError Q` |
| `RefuseClose` | `lazyWorld false fakePick` | `lazyWorld true fakePick` | `refuseError Q` |
| `IdealEq` | `lazyWorld true fakePick` | the ideal world | `0` |

The errors sum to at most the statement's `zeroKnowledgeBound Q` (`errors_le`): its first part is
the freshness of the oracles' answers, linear in the calls, and the bad challenges of the opening;
its second is the transfer's.
-/

@[expose] public section

open Security.LeanPcs Security

namespace LeanPcs.Zk

open OracleComp OracleSpec
open scoped ENNReal
open Masked (ZkLayout leanPcsLayout leanPcs_facts leanPcs_m2 leanPcs_rare envOf envOf_callsAtMost)

attribute [local instance] leanPcs_facts leanPcs_m2 leanPcs_rare

/-! ## The errors -/

-- The bound's constants are powers of two past `2^256`.
set_option exponentiation.threshold 1100 in
/-- **The errors of the steps sum to at most the statement's bound**, at leanPCS's bad
challenges' bounds. -/
theorem errors_le (Q : Nat) :
    ((Q : Rat) + 2 ^ 82) ^ 2 / 2 ^ 508 +
        (Masked.lazyError leanPcsLayout Q + Masked.wordsError leanPcsLayout Q + refuseError Q) ≤ zeroKnowledgeBound Q := by
  have hQ : (0 : Rat) ≤ Q := Nat.cast_nonneg Q
  have hg : (leanPcsLayout.goodError : Rat) = 69 / 2 ^ 192 + 1024 / 2 ^ 256 := rfl
  have hl : (leanPcsLayout.leafError : Rat) = 2 ^ 36 / 2 ^ 192 := rfl
  unfold Masked.lazyError Masked.m1Error Masked.leafBadError m2Error Masked.wordsError refuseError
    zeroKnowledgeBound
  rw [hg, hl]
  linarith [show (2 : Rat) * (69 / 2 ^ 192 + 1024 / 2 ^ 256) + 2 ^ 36 / 2 ^ 192 + 2 * (2 ^ 34 / 2 ^ 191) +
      2 * (2 ^ 36 / 2 ^ 309) + 3 / 2 ^ 200 + 2 ^ 82 / 2 ^ 1000 + 2 ^ 41 / 2 ^ 200 ≤ 2 ^ 35 / 2 ^ 189 by
      norm_num,
    show (Q : Rat) * (2 / 2 ^ 191 + 2 / 2 ^ 309 + 1 / 2 ^ 1000 + 1 / 2 ^ 200) ≤ (Q : Rat) / 2 ^ 189 by
      have : (2 : Rat) / 2 ^ 191 + 2 / 2 ^ 309 + 1 / 2 ^ 1000 + 1 / 2 ^ 200 ≤ 1 / 2 ^ 189 := by
        norm_num
      calc (Q : Rat) * (2 / 2 ^ 191 + 2 / 2 ^ 309 + 1 / 2 ^ 1000 + 1 / 2 ^ 200)
          ≤ (Q : Rat) * (1 / 2 ^ 189) := mul_le_mul_of_nonneg_left this hQ
        _ = (Q : Rat) / 2 ^ 189 := by ring]

/-! ## Zero knowledge -/

/-- **leanPCS is zero knowledge in the random-permutation model**, for the simulator
`zkSimulator`, from the steps: the transfer at the distinguisher, the masked layouts' steps at its
environment (`envOf`). -/
theorem zeroKnowledge_of_steps (hreal : RealCloseRom) (hlazy : Masked.RomCloseLazy leanPcsLayout)
    (hwords : Masked.LazyCloseFake leanPcsLayout) (hrefuse : Masked.RefuseClose leanPcsLayout) (hideal : IdealEq) :
    ZeroKnowledge zkSimulator := by
  intro distinguisher Q hD
  have hE := envOf_callsAtMost hD
  have h1 := hreal distinguisher Q hD
  rw [transferError_eq, Masked.romWorld_eq_romWorldE] at h1
  have h2 := hlazy _ Q hE
  have h3 := hwords _ Q hE
  have h4 := hrefuse _ Q hE
  rw [← hideal distinguisher] at h4
  have hr : (0 : Rat) ≤ refuseError Q := by unfold refuseError; positivity
  have ht : (0 : Rat) ≤ ((Q : Rat) + 2 ^ 82) ^ 2 / 2 ^ 508 :=
    div_nonneg (sq_nonneg _) (pow_nonneg (by norm_num) _)
  have hri := rat_le_of_ofReal_le (Rpm.Pr_nonneg _ _) ht (Masked.lazyError_nonneg Q)
    (Masked.wordsError_nonneg Q) hr (chain h1.1 h2.1 h3.1 h4.1)
  have hir := rat_le_of_ofReal_le (Rpm.Pr_nonneg _ _) hr (Masked.wordsError_nonneg Q)
    (Masked.lazyError_nonneg Q) ht (chain h4.2 h3.2 h2.2 h1.2)
  exact bounds_of_chain hri hir (errors_le Q)

/-- **leanPCS is zero knowledge in the random-permutation model**, for the simulator
`zkSimulator`. -/
theorem zeroKnowledge_holds : ZeroKnowledge zkSimulator :=
  zeroKnowledge_of_steps real_close_rom Masked.rom_close_lazy Masked.lazy_close_fake
    Masked.refuse_close ideal_eq

end LeanPcs.Zk

end
