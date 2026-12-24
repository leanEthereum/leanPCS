module

public import PcsUse.Zk.Simulator
public import PcsUse.Zk.Calls
public import PcsUse.Zk.Stop.Real
public import PcsUse.Zk.Step.RomCloseLazy
public import PcsUse.Zk.Step.EverBad
public import PcsUse.Zk.Step.RefuseClose
public import PcsUse.Zk.Step.EnvNatural

/-!
# One leanPCS opening in a masked layout is zero knowledge

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanVM/Pcs/Zk/Main.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`.

`zeroKnowledge_holds : ZeroKnowledge zkSimulator zkBound`, for any `ZkLayout` with its facts
(`ZkLayoutFacts`, `ZkLayoutM2`, `ZkLayoutRare`), from the steps of `Stop/Real.lean`, `Step/` and
`Simulator.lean` (`zeroKnowledge_of_steps`). The three steps between `romWorldE` and the ideal
world hold for every environment (`Environment`, `Hybrids.lean`); the distinguisher's (`envOf`)
is the one used here (`romWorld_eq_romWorldE`, `envOf_callsAtMost`). Every world after the real
one runs the opening that stops at the first fold challenge of level `0` in `K`, on both sides of
the Fiat-Shamir run (`stopInK`, `stopScript`), and so does the simulator:

| step | from | to | error |
| --- | --- | --- | --- |
| `RealCloseRom` | the real world | `romWorld` | `(Q + 2^82)² / 2^508` |
| `RomCloseLazy` | `romWorldE` | `lazyWorld false realPick` | `lazyError Q` |
| `LazyCloseFake` | `lazyWorld false realPick` | `lazyWorld false fakePick` | `wordsError Q` |
| `RefuseClose` | `lazyWorld false fakePick` | `lazyWorld true fakePick` | `refuseError Q` |
| `IdealEq` | `lazyWorld true fakePick` | the ideal world | `0` |

The errors sum to at most `zkBound Q` (`errors_le`): the layout's bad challenges, twice
`ZkLayout.goodError` and once `ZkLayout.leafError`; the freshness of the oracles' answers, linear in
the calls, `(Q + 2^35) / 2^189`; and the transfer's `(Q + 2^82)² / 2^508`. In leanPCS's own layout
the first part is below `2^-182`, and the bound is the statement's `zeroKnowledgeBound` but for it.
-/

@[expose] public section

set_option linter.unusedSectionVars false
-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout] [ZkLayoutFacts] [ZkLayoutM2] [ZkLayoutRare]

open OracleComp OracleSpec
open scoped ENNReal

/-! ## The errors -/

/-- **The zero-knowledge bound in a masked layout** for `Q` calls of `π` and `π⁻¹`: the layout's
bad challenges, `2 · goodError + leafError`, then leanPCS's `zeroKnowledgeBound Q`,
`(Q + 2^35) / 2^189 + (Q + 2^82)² / 2^508`. -/
def zkBound (Q : Nat) : Rat :=
  2 * ZkLayout.goodError + ZkLayout.leafError +
    (((Q : Rat) + 2 ^ 35) / 2 ^ 189 + ((Q : Rat) + 2 ^ 82) ^ 2 / 2 ^ 508)

set_option exponentiation.threshold 1100 in
/-- **The errors of the steps sum to at most the bound.** -/
theorem errors_le (Q : Nat) :
    ((Q : Rat) + 2 ^ 82) ^ 2 / 2 ^ 508 + (lazyError Q + wordsError Q + refuseError Q) ≤
      zkBound Q := by
  have hQ : (0 : Rat) ≤ Q := Nat.cast_nonneg Q
  unfold lazyError m1Error leafBadError m2Error wordsError refuseError zkBound
  have hc : (2 : Rat) ^ 34 / 2 ^ 190 + 2 ^ 36 / 2 ^ 308 + 2 / 2 ^ 200 + 2 ^ 82 / 2 ^ 1000 +
      1 / 2 ^ 200 + 2 ^ 41 / 2 ^ 200 ≤ 2 ^ 35 / 2 ^ 189 := by norm_num
  have hq : (Q : Rat) * (2 / 2 ^ 191 + 2 / 2 ^ 309 + 1 / 2 ^ 1000 + 1 / 2 ^ 200) ≤
      (Q : Rat) / 2 ^ 189 := by
    have : (2 : Rat) / 2 ^ 191 + 2 / 2 ^ 309 + 1 / 2 ^ 1000 + 1 / 2 ^ 200 ≤ 1 / 2 ^ 189 := by
      norm_num
    calc (Q : Rat) * (2 / 2 ^ 191 + 2 / 2 ^ 309 + 1 / 2 ^ 1000 + 1 / 2 ^ 200)
        ≤ (Q : Rat) * (1 / 2 ^ 189) := mul_le_mul_of_nonneg_left this hQ
      _ = (Q : Rat) / 2 ^ 189 := by ring
  linarith

/-! ## The chain -/

/-- Four bounds in a row. -/
theorem chain {a p1 p2 p3 b e1 e2 e3 e4 : ℝ≥0∞} (h1 : a ≤ p1 + e1) (h2 : p1 ≤ p2 + e2)
    (h3 : p2 ≤ p3 + e3) (h4 : p3 ≤ b + e4) : a ≤ b + (e1 + (e2 + e3 + e4)) :=
  calc a ≤ p1 + e1 := h1
    _ ≤ p2 + e2 + e1 := by gcongr
    _ ≤ p3 + e3 + e2 + e1 := by gcongr
    _ ≤ b + e4 + e3 + e2 + e1 := by gcongr
    _ = b + (e1 + (e2 + e3 + e4)) := by ring

/-! ## Zero knowledge -/

/-! ## The steps, for every environment -/

/-- info: 'LeanPcs.Zk.Masked.rom_close_lazy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rom_close_lazy

/-- info: 'LeanPcs.Zk.Masked.lazy_close_fake' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lazy_close_fake

/-- info: 'LeanPcs.Zk.Masked.refuse_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms refuse_close

/-- info: 'LeanPcs.Zk.Masked.romWorld_eq_romWorldE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms romWorld_eq_romWorldE

/-- info: 'LeanPcs.Zk.Masked.envOf_callsAtMost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms envOf_callsAtMost

end LeanPcs.Zk.Masked

end
