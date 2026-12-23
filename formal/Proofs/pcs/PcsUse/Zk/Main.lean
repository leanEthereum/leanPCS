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

/-- The transfer's error, of `ℝ≥0∞`, is the statement's second term, of `Rat`. -/
theorem transferError_eq (Q : Nat) :
    ((Q + 2 ^ 82 : ℕ) ^ 2 : ℝ≥0∞) / 2 ^ 508 =
      ENNReal.ofReal ((((Q : Rat) + 2 ^ 82) ^ 2 / 2 ^ 508 : Rat) : ℝ) := by
  rw [Rpm.ofReal_ratCast_div_two_pow, Rpm.ofReal_ratCast_pow _ (by positivity),
    Rpm.ofReal_ratCast_add (by positivity) (by positivity), Rpm.ofReal_ratCast_natCast,
    Rpm.ofReal_ratCast_pow _ (by positivity), Rpm.ofReal_ratCast_ofNat, div_eq_mul_inv,
    ENNReal.inv_pow, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]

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

/-- A bound of `ℝ≥0∞` between probabilities of `Rat` is one of `Rat`. -/
theorem rat_le_of_ofReal_le {a b e1 e2 e3 e4 : Rat} (hb : 0 ≤ b) (h1 : 0 ≤ e1) (h2 : 0 ≤ e2)
    (h3 : 0 ≤ e3) (h4 : 0 ≤ e4)
    (h : ENNReal.ofReal (a : ℝ) ≤ ENNReal.ofReal (b : ℝ) +
      (ENNReal.ofReal (e1 : ℝ) + (ENNReal.ofReal (e2 : ℝ) + ENNReal.ofReal (e3 : ℝ) +
        ENNReal.ofReal (e4 : ℝ)))) :
    a ≤ b + (e1 + (e2 + e3 + e4)) := by
  rw [← Rpm.ofReal_ratCast_add h2 h3, ← Rpm.ofReal_ratCast_add (add_nonneg h2 h3) h4,
    ← Rpm.ofReal_ratCast_add h1 (add_nonneg (add_nonneg h2 h3) h4),
    ← Rpm.ofReal_ratCast_add hb (add_nonneg h1 (add_nonneg (add_nonneg h2 h3) h4)),
    ENNReal.ofReal_le_ofReal_iff (Rat.cast_nonneg.mpr
      (add_nonneg hb (add_nonneg h1 (add_nonneg (add_nonneg h2 h3) h4))))] at h
  exact_mod_cast h

/-- Two chains of bounds, one each way, within a bound on the errors' sum. -/
theorem bounds_of_chain {real ideal t l w r bound : Rat}
    (hri : real ≤ ideal + (t + (l + w + r))) (hir : ideal ≤ real + (r + (w + l + t)))
    (hbound : t + (l + w + r) ≤ bound) : real - ideal ≤ bound ∧ ideal - real ≤ bound := by
  constructor <;> linarith

/-! ## Zero knowledge -/

/-- **One opening in the layout is zero knowledge in the random-permutation model**, for the
simulator `zkSimulator`, from the steps. -/
theorem zeroKnowledge_of_steps (hreal : RealCloseRom) (hlazy : RomCloseLazy)
    (hwords : LazyCloseFake) (hrefuse : RefuseClose) (hideal : IdealEq) :
    ZeroKnowledge zkSimulator zkBound := by
  intro distinguisher Q hD
  have h1 := hreal distinguisher Q hD
  rw [transferError_eq, romWorld_eq_romWorldE] at h1
  have hE := envOf_callsAtMost hD
  have h2 := hlazy (envOf distinguisher) Q hE
  have h3 := hwords (envOf distinguisher) Q hE
  have h4 := hrefuse (envOf distinguisher) Q hE
  rw [← hideal distinguisher] at h4
  have hl : (0 : Rat) ≤ lazyError Q := lazyError_nonneg Q
  have hw : (0 : Rat) ≤ wordsError Q := wordsError_nonneg Q
  have hr : (0 : Rat) ≤ refuseError Q := by unfold refuseError; positivity
  have ht : (0 : Rat) ≤ ((Q : Rat) + 2 ^ 82) ^ 2 / 2 ^ 508 :=
    div_nonneg (sq_nonneg _) (pow_nonneg (by norm_num) _)
  have hri := rat_le_of_ofReal_le (Rpm.Pr_nonneg _ _) ht hl hw hr
    (chain h1.1 h2.1 h3.1 h4.1)
  have hir := rat_le_of_ofReal_le (Rpm.Pr_nonneg _ _) hr hw hl ht
    (chain h4.2 h3.2 h2.2 h1.2)
  exact bounds_of_chain hri hir (errors_le Q)

/-- **One leanPCS opening in a masked layout is zero knowledge in the random-permutation model**,
for the simulator `zkSimulator`, within `zkBound`, given the layout's facts. -/
theorem zeroKnowledge_holds : ZeroKnowledge zkSimulator zkBound :=
  zeroKnowledge_of_steps real_close_rom rom_close_lazy lazy_close_fake refuse_close ideal_eq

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
