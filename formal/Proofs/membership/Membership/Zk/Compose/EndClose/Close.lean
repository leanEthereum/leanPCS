-- New here: the last step from the honest run's two bad events.
module

public import Membership.Zk.Compose.EndClose.Padding

/-!
# The last step

`EndClose` (`hybT2` to the ideal world, within `endError`) from **two statements on the honest run of `hybT2`** in
the two-oracle random-oracle model: the run up to the verifier's claims is good (`HonestRunGood`: the decision is
constant, or the verifier's claimed values are the data's and `T`'s data exists), except with probability `runError Q`,
and `s ∉ K` (`FreshS`), except with probability `sError Q` (`runError Q + sError Q + 2^-126 = endError Q`).

The chain (`endClose_of`): `hybT2_pr` (`hybT2` is `gameA`), `gameA_le` (`gameA` to `gameB`, the claimed values the
verifier's, off `HonestRunGood`'s event), `gameB_pr` (the padding words drawn after `s`), `gameLate_le` (the revealed
values of no cell, off `FreshS`'s event and `badX ≤ 2^-126`), `ideal_pr` (the simulator's game). `s` is the same with
the padding words drawn before or after it (`pr_preL_sInK`).
-/

@[expose] public section

namespace Membership.Zk.Compose

open OracleComp OracleSpec OracleComp.ProgramLogic.Relational LeanPcs Spec.LeanPcs Security.LeanPcs LeanVM.Parameters
  LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Field
open LeanPcs LeanPcs.Zk.Masked Spec.Membership
open LeanPcs.Zk (LSpec RomCache RomSim lazyImpl plainBase runRom runS runS_bind runS_pure)
open Membership.Zk.W (wZkLayout)
open Membership.Zk.T (tZkLayout)
open scoped ENNReal

/-- **The error of a challenge drawn after `T`'s commitment** at `Q` calls of the first phase and its decision: the
challenge in `K`, `2^-128`, or degenerate at `α`, below `2^-166`, and `T`'s Merkle-lazy commitment and the calls
(`(Q + 2^36) / 2^314`). -/
def sError (Q : Nat) : Rat := 1 / 2 ^ 128 + 1 / 2 ^ 166 + ((Q : Rat) + 2 ^ 36) / 2 ^ 314

theorem sError_nonneg (Q : Nat) : 0 ≤ sError Q := by unfold sError; positivity

/-- **The error of the honest run's bad event**: `α`'s and the verifier's, each within `halfError`, and `s`'s, within
`sError`. -/
def runError (Q : Nat) : Rat := 1 / 2 ^ 128 + 2 / 2 ^ 166 + 3 * ((Q : Rat) + 2 ^ 36) / 2 ^ 314

theorem runError_nonneg (Q : Nat) : 0 ≤ runError Q := by unfold runError; positivity

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 400 in
/-- `endError` is `runError`, `sError` and `2^-126`. -/
theorem endError_eq (Q : Nat) : endError Q = runError Q + sError Q + 1 / 2 ^ 126 := by
  unfold endError runError sError
  ring

/-- **The honest run of `hybT2` is good, but rarely.** After a first phase in scope of at most `Q` calls, with `W` and
`T` committed Merkle-lazily, the run of `hybT2` up to the verifier's claims (`preAWith wCommitLazy`) is good
(`RunGood`: the decision is constant, or the verifier accepts the honest stream, `T`'s data exists, and the values the
verifier's witness and copy claims claim are the data's at their points) except with probability `runError Q`.
Proved given the evaluated `wiringCheck` (`honestRunGood_of_challenges`, `honestChallenges_of`, `honestAccepts`). -/
def HonestRunGood : Prop :=
  ∀ (start : OracleComp ESpec GoodStart) (Q : Nat), StartBudget start (fun s ↦ s.1.2.2) Q →
    Pr{let x ← runRom (simulateQ (lazyImpl plainBase) (preAWith wCommitLazy start))}[¬ RunGood x] ≤
      ENNReal.ofReal (runError Q)

/-- **`s` is in `K` but rarely.** After a first phase in scope of at most `Q` calls, with `W` and `T` committed
Merkle-lazily (`preL`), the decision is not constant and the challenge `s` drawn after `T`'s commitment is in `K`
(`SInK`) with probability at most `sError Q`: `s` is a fresh answer of the indifferentiability simulator after
`T`'s fresh planted root (proved, `freshS`). -/
def FreshS : Prop :=
  ∀ (start : OracleComp ESpec GoodStart) (Q : Nat), StartBudget start (fun s ↦ s.1.2.2) Q →
    Pr{let y ← runRom (simulateQ (lazyImpl plainBase) (preL start))}[SInK y] ≤ ENNReal.ofReal (sError Q)

/-- **An event after a draw that each continuation decides surely** as a predicate of the draw has its probability. -/
theorem pr_bind_eq_of_support {α β : Type} (mx : ProbComp α) (f : α → ProbComp β) (p : α → Prop) (q : β → Prop)
    (h : ∀ a, ∀ b ∈ support (f a), (q b ↔ p a)) :
    Pr{let y ← mx >>= f}[q y] = Pr{let a ← mx}[p a] := by
  classical
  rw [prEvent_bind_eq_tsum, prEvent_eq_tsum_ite mx p]
  refine tsum_congr fun a ↦ ?_
  by_cases hp : p a
  · rw [ite_eq_left hp, prEvent_eq_one_of_forall_mem_support _ _ fun b hb ↦ (h a b hb).2 hp, mul_one]
  · rw [ite_eq_right hp, prEvent_eq_zero_of_forall_mem_support _ _ fun b hb hq ↦ hp ((h a b hb).1 hq), mul_zero]

section W

/-- `preAWith`'s end after `preL`: the padding words, the revealed values, the verifier's claims. -/
noncomputable def tailL (y : GoodStart × Option (Prover.Committed indexShapeD) × Mid) : OracleComp LSpec Run := do
  let padding ← padL
  let cols := columnsFrom y.1.1.2.1 padding.toArray
  let revealed := revealedAt (deployedIndex ()) cols.uC cols.vC y.2.2.s
  let r ← verifyL y.1.1.1 y.2.1 y.2.2 revealed
  return ⟨y.1, y.2.1, cols, y.2.2, revealed, r⟩

theorem mem_support_tailL {y : GoodStart × Option (Prover.Committed indexShapeD) × Mid} {σ : RomSim}
    {c : RomCache} {b : (Run × RomSim) × RomCache} (hb : b ∈ support (runS (tailL y) σ c)) :
    b.1.1.g = y.1 ∧ b.1.1.m = y.2.2 := by
  unfold tailL at hb
  rw [runS_bind] at hb
  simp only [mem_support_bind_iff] at hb
  obtain ⟨z, -, hz⟩ := hb
  rw [runS_bind] at hz
  simp only [mem_support_bind_iff, runS_pure, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨w, -, rfl⟩ := hz
  exact ⟨rfl, rfl⟩

/-- **`s` is the same with the padding words drawn before or after it.** -/
theorem pr_preL_sInK (start : OracleComp ESpec GoodStart) :
    Pr{let y ← runRom (simulateQ (lazyImpl plainBase) (preL start))}[SInK y] =
      Pr{let x ← runRom (simulateQ (lazyImpl plainBase) (preAWith wCommitLazy start))}[
        ¬ IsConst x.g ∧ x.m.s ∈ Set.range (algebraMap K E)] := by
  have hreq : REq (preAWith wCommitLazy start) (preL start >>= tailL) := by
    unfold preAWith preL tailL
    simp only [bind_assoc, pure_bind]
    refine REq.bind (REq.refl _) fun g ↦ REq.bind (REq.refl _) fun index ↦ ?_
    exact REq.swap_coins (draws paddingCount uniformWord) _ _
  rw [pr_runRom, pr_runRom, prEvent_eq_of_relTriple_eqRel (hreq _ _), runS_bind]
  refine (pr_bind_eq_of_support _ _ _ _ fun z b hb ↦ ?_).symm
  obtain ⟨hg, hm⟩ := mem_support_tailL hb
  rw [hg, hm]
  rfl

end W

/-- Three hops, the middle one an equality. -/
theorem chain3 {a b c d s₁ s₂ x e₁ e₂ ex : ℝ≥0∞} (h₁ : a ≤ b + s₁) (h₂ : b = c) (h₃ : c ≤ d + s₂ + x)
    (hs₁ : s₁ ≤ e₁) (hs₂ : s₂ ≤ e₂) (hx : x ≤ ex) : a ≤ d + (e₁ + e₂ + ex) :=
  calc a ≤ b + s₁ := h₁
    _ = c + s₁ := by rw [h₂]
    _ ≤ d + s₂ + x + s₁ := by gcongr
    _ ≤ d + e₂ + ex + e₁ := by gcongr
    _ = d + (e₁ + e₂ + ex) := by ring

/-- The same hops the other way. -/
theorem chain3' {a b c d s₁ s₂ x e₁ e₂ ex : ℝ≥0∞} (h₁ : a ≤ b + s₂ + x) (h₂ : b = c) (h₃ : c ≤ d + s₁)
    (hs₁ : s₁ ≤ e₁) (hs₂ : s₂ ≤ e₂) (hx : x ≤ ex) : a ≤ d + (e₁ + e₂ + ex) :=
  calc a ≤ b + s₂ + x := h₁
    _ = c + s₂ + x := by rw [h₂]
    _ ≤ d + s₁ + s₂ + x := by gcongr
    _ ≤ d + e₁ + e₂ + ex := by gcongr
    _ = d + (e₁ + e₂ + ex) := by ring

/-- **The last step, from the honest run's two bad events**: `hybT2` and the ideal world are within `endError Q`. -/
theorem endClose_of (hgood : HonestRunGood) (hs : FreshS) : EndClose := by
  intro start Q hQ
  have h1 := hgood start Q hQ
  have h2 := hs start Q hQ
  have hr := runError_nonneg Q
  have hs := sError_nonneg Q
  have hsum : ENNReal.ofReal (runError Q : ℝ) + ENNReal.ofReal (sError Q : ℝ) +
      ENNReal.ofReal ((1 / 2 ^ 126 : Rat) : ℝ) = ENNReal.ofReal (endError Q : ℝ) := by
    rw [ofReal_add_rat hr hs, ofReal_add_rat (add_nonneg hr hs) (by norm_num), endError_eq]
  rw [hybT2_pr, ideal_pr, ← hsum]
  exact ⟨chain3 (gameA_le start) (gameB_pr start) (gameLate_le witnessCells (fun _ ↦ #[]) start) h1 h2 badX_le,
    chain3' (gameLate_le (fun _ ↦ #[]) witnessCells start) (gameB_pr start).symm (gameB_le start) h1 h2 badX_le⟩

end Membership.Zk.Compose

end
