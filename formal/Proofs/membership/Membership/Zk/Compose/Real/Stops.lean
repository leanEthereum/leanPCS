-- New here: the refusals of an environment that counts them, in the random-oracle model with the honest tree.
module

public import LeanPcs.Zk.Masked.RefusalRare
public import LeanPcs.Zk.Masked.Step.RomCloseLazy
public import Membership.Zk.T.Req

/-!
# The refusals with the honest tree

leanPCS bounds the refusals of the Merkle-lazy world on the honest table for an environment whose choices count them
(`LeanPcs.Zk.Masked.lazyFalse_le`). With the Merkle-lazy step (`rom_close_lazy`), the world with the honest tree
(`romWorldE`) refuses as rarely, but for `lazyError`: **`romFalse_le`**, within `refusalErrorZk Q + lazyError L Q`,
at `W`'s layout and at `T`'s.
-/

@[expose] public section

open Security

namespace Membership.Zk.Compose

open LeanPcs Spec.LeanPcs Security.LeanPcs LeanVM.Parameters LeanPcs.Protocol LeanPcs.Field LeanVM.Protocol
open LeanPcs.Zk.Masked
open LeanPcs.Zk (plainBase)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## From the Merkle-lazy world to the honest tree -/

/-- **The honest tree refuses as rarely as the Merkle-lazy world**, but for `lazyError`: its `false` against the
Merkle-lazy world's, by the second half of the Merkle-lazy step, and the complements. -/
theorem romFalse_le_of {L : ZkLayout} [ZkLayoutFacts L] [ZkLayoutM2 L] [ZkLayoutRare L] {env : Environment L}
    {Q : ℕ} (hD : env.CallsAtMost Q) {ε : ℝ}
    (hlazy : Pr{let b ← lazyWorld (realPick L) env}[b = false] ≤ ENNReal.ofReal ε) (hε : 0 ≤ ε) :
    Pr{let b ← romWorldE env}[b = false] ≤ ENNReal.ofReal (ε + (lazyError L Q : ℝ)) := by
  have h1 := (rom_close_lazy env Q hD).2
  have hr : Pr{let b ← romWorldE env}[b = false] = 1 - Pr{let b ← romWorldE env}[b = true] := by
    rw [← prEvent_not_eq_one_sub]
    exact prEvent_congr _ _ _ fun b ↦ by cases b <;> simp
  have hl : Pr{let b ← lazyWorld (realPick L) env}[b = false] =
      1 - Pr{let b ← lazyWorld (realPick L) env}[b = true] := by
    rw [← prEvent_not_eq_one_sub]
    exact prEvent_congr _ _ _ fun b ↦ by cases b <;> simp
  have hle : Pr{let b ← lazyWorld (realPick L) env}[b = true] ≤ 1 := prEvent_le_one _
  have he : (0 : ℝ) ≤ (lazyError L Q : ℝ) := by exact_mod_cast lazyError_nonneg Q
  rw [ENNReal.ofReal_add hε he, hr]
  refine tsub_le_iff_right.mpr ?_
  calc (1 : ℝ≥0∞)
      = (1 - Pr{let b ← lazyWorld (realPick L) env}[b = true]) +
          Pr{let b ← lazyWorld (realPick L) env}[b = true] := (tsub_add_cancel_of_le hle).symm
    _ ≤ (1 - Pr{let b ← lazyWorld (realPick L) env}[b = true]) +
          (Pr{let b ← romWorldE env}[b = true] + ENNReal.ofReal (lazyError L Q : ℝ)) := by gcongr
    _ ≤ ENNReal.ofReal ε + ENNReal.ofReal (lazyError L Q : ℝ) + Pr{let b ← romWorldE env}[b = true] := by
        rw [← hl, add_comm (Pr{let b ← romWorldE env}[b = true]), ← add_assoc]
        gcongr

/-- **The world with the honest tree refuses rarely**, for an environment of at most `Q` calls
whose choices count the refusals. -/
theorem romFalse_le {L : ZkLayout} [ZkLayoutFacts L] [ZkLayoutM2 L] [ZkLayoutRare L] {env : Environment L} {Q : ℕ}
    (hD : env.CallsAtMost Q)
    (hcount : ∀ c ∈ support (choiceRun plainBase env (Common.SimState.init Common.KState320.zero, ∅)),
      CountsRefusals c.1) :
    Pr{let b ← romWorldE env}[b = false] ≤
      ENNReal.ofReal ((refusalErrorZk Q : ℝ) + (lazyError L Q : ℝ)) :=
  romFalse_le_of hD (lazyFalse_le hD hcount) (by exact_mod_cast refusalErrorZk_nonneg Q)

end Membership.Zk.Compose

end
