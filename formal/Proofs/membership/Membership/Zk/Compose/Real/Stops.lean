-- New here: the refusals of an environment that counts them, in the random-oracle model with the honest tree, for
-- `W`'s layout and for `T`'s.
module

public import LeanPcs.Zk.Masked.RefusalRare
public import LeanPcs.Zk.Masked.Step.RomCloseLazy
public import Membership.Zk.T.Req

/-!
# The refusals with the honest tree, for `W` and `T`

leanPCS bounds the refusals of the Merkle-lazy world on the honest table for an environment whose choices count them
(`LeanPcs.Zk.Masked.lazyFalse_le`, at a layout that admits every out-of-domain point). With the Merkle-lazy step
(`rom_close_lazy`), the world with the honest tree (`romWorldE`) refuses as rarely, but for `lazyError`:

* **`romFalse_le`**: at a layout that admits every out-of-domain point (`W`'s), within
  `refusalErrorZk Q + lazyError L Q`.
* **`romFalse_le_t`**: at `T`'s layout, which admits the out-of-domain points that read its `κ`-masks
  (`eKap(z₂₀, z₂₁) ≠ 0`): the same with the ideal opening's out-of-domain point that does not, `2 / 2^192`
  (`Membership.Zk.T.idealDraws_eKap_le`), charged with the fold challenges of level `0` in `K`
  (`foldInK_or_grindFails_le_t`, `lazyFalse_le_t`).
-/

@[expose] public section

open Security

namespace Membership.Zk.Compose

open LeanPcs Spec.LeanPcs Security.LeanPcs Spec.Field LeanPcs.Protocol LeanPcs.Field
open LeanPcs.Zk.Masked
open LeanPcs.Zk (Level0Coins StopView idealDraws idealOpening plainBase iopPart freshError grindError prEvent_bind_mono
  m2Error natCast_div_two_pow)
open Membership.Zk.T (tZkLayout)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## From the Merkle-lazy world to the honest tree -/

/-- **The honest tree refuses as rarely as the Merkle-lazy world**, but for `lazyError`: its `false` against the
Merkle-lazy world's, by the second half of the Merkle-lazy step, and the complements. -/
theorem romFalse_le_of {L : ZkLayout} [ZkLayoutFacts L] [ZkLayoutM2 L] [ZkLayoutRare L] {env : Environment L}
    {Q : ℕ} (hD : env.CallsAtMost Q) {ε : ℝ}
    (hlazy : Pr{let b ← lazyWorld false (realPick L) env}[b = false] ≤ ENNReal.ofReal ε) (hε : 0 ≤ ε) :
    Pr{let b ← romWorldE env}[b = false] ≤ ENNReal.ofReal (ε + (lazyError L Q : ℝ)) := by
  have h1 := (rom_close_lazy env Q hD).2
  have hr : Pr{let b ← romWorldE env}[b = false] = 1 - Pr{let b ← romWorldE env}[b = true] := by
    rw [← prEvent_not_eq_one_sub]
    exact prEvent_congr _ _ _ fun b ↦ by cases b <;> simp
  have hl : Pr{let b ← lazyWorld false (realPick L) env}[b = false] =
      1 - Pr{let b ← lazyWorld false (realPick L) env}[b = true] := by
    rw [← prEvent_not_eq_one_sub]
    exact prEvent_congr _ _ _ fun b ↦ by cases b <;> simp
  have hle : Pr{let b ← lazyWorld false (realPick L) env}[b = true] ≤ 1 := prEvent_le_one _
  have he : (0 : ℝ) ≤ (lazyError L Q : ℝ) := by exact_mod_cast lazyError_nonneg Q
  rw [ENNReal.ofReal_add hε he, hr]
  refine tsub_le_iff_right.mpr ?_
  calc (1 : ℝ≥0∞)
      = (1 - Pr{let b ← lazyWorld false (realPick L) env}[b = true]) +
          Pr{let b ← lazyWorld false (realPick L) env}[b = true] := (tsub_add_cancel_of_le hle).symm
    _ ≤ (1 - Pr{let b ← lazyWorld false (realPick L) env}[b = true]) +
          (Pr{let b ← romWorldE env}[b = true] + ENNReal.ofReal (lazyError L Q : ℝ)) := by gcongr
    _ ≤ ENNReal.ofReal ε + ENNReal.ofReal (lazyError L Q : ℝ) + Pr{let b ← romWorldE env}[b = true] := by
        rw [← hl, add_comm (Pr{let b ← romWorldE env}[b = true]), ← add_assoc]
        gcongr

/-- **`W`-type layouts: the world with the honest tree refuses rarely**, for an environment of at most `Q` calls
whose choices count the refusals, at a layout that admits every out-of-domain point. -/
theorem romFalse_le {L : ZkLayout} [ZkLayoutFacts L] [ZkLayoutM2 L] [ZkLayoutRare L] (hok : ∀ z, L.oodOk z)
    {env : Environment L} {Q : ℕ} (hD : env.CallsAtMost Q)
    (hcount : ∀ c ∈ support (choiceRun plainBase env (Common.SimState.init Common.KState320.zero, ∅)),
      CountsRefusals c.1) :
    Pr{let b ← romWorldE env}[b = false] ≤
      ENNReal.ofReal ((refusalErrorZk Q : ℝ) + (lazyError L Q : ℝ)) :=
  romFalse_le_of hD (lazyFalse_le hok hD hcount) (by exact_mod_cast refusalErrorZk_nonneg Q)

/-! ## `T`'s layout -/

/-- **The ideal opening at `T`'s layout has a fold challenge of level `0` in `K`, or an out-of-domain point that
reads no `κ`-mask**, with probability at most `foldError + 2 / 2^192`. -/
theorem idealOpening_t_le (choose : List E → Vector E (20 + 6) × E) (queries : ProbComp (List Nat)) :
    Pr{let b ← idealOpening (fun _ z coins ↦ ∃ c, StopView coins c ∧
        ((∃ x ∈ c.alphas, inK x = true) ∨ ¬tZkLayout.oodOk z)) choose queries}[b] ≤
      ENNReal.ofReal (foldError + 2 / 2 ^ 192) := by
  have hf := idealOpening_view_foldInK_le choose queries
  have hk := Membership.Zk.T.idealDraws_eKap_le choose queries
  simp only [idealOpening] at hf ⊢
  refine (prEvent_mono _ _ _ fun y hy ↦ ?_).trans ((prEvent_or_le _ _ _).trans
    ((add_le_add hf hk).trans (le_of_eq ?_)))
  · obtain ⟨c, hv, hc | hc⟩ := hy
    · exact .inl ⟨c, hv, hc⟩
    · exact .inr (not_not.mp hc)
  · rw [← ENNReal.ofReal_add (by unfold foldError; positivity) (by positivity)]

/-- **A fold challenge of level `0` in `K`, or a grind that finds no nonce**, in the run of the strategy at `T`'s
layout after the choice of an environment of at most `Q` calls: `lazyFalse_le`'s with the out-of-domain points `T`
does not admit charged, `2 / 2^192`. -/
theorem foldInK_or_grindFails_le_t {env : Environment tZkLayout} {Q : Nat} (hD : env.CallsAtMost Q) :
    Pr{let b ← choiceRun plainBase env (Common.SimState.init Common.KState320.zero, ∅) >>=
        runHas (realPick tZkLayout) fun _ τ g ↦ FoldInK (iopPart τ) ∨ g.driver.failed = true}[b] ≤
      ENNReal.ofReal (foldError + 2 / 2 ^ 192) + ENNReal.ofReal (freshError Q) + ENNReal.ofReal grindError := by
  refine (prEvent_runHas_mono (realPick tZkLayout) (fun choice masks τ g hf h ↦ ?_) _).trans
    (run_le_ideal hD (fun _ _ _ z coins ↦ (∃ x ∈ coins.alphas, inK x = true) ∨ ¬tZkLayout.oodOk z) _
      (fun n logInvRate hv choose _ queries _ ↦ ?_) fun _ _ _ _ _ h ↦ .inr h)
  · rcases h with hfold | h
    · obtain ⟨o, p, v, z', hmem⟩ := announce_mem_of_follows _ _ masks τ () hf hfold.ne_nil
      obtain ⟨o', p', v', z'', hm, hB⟩ := opened_of_foldInK hmem hfold
      exact .inr (.inl ⟨o', p', v', z'', hm, .inl hB⟩)
    · exact .inr (.inr h)
  · obtain ⟨rfl, -⟩ := hv
    exact idealOpening_t_le choose queries

/-- **A grind found no nonce, or a fold challenge of level `0` is in `K`**, at `T`'s layout. -/
theorem foldOrGrind_le_t {env : Environment tZkLayout} {Q : Nat} (hD : env.CallsAtMost Q) :
    Pr{let x ← choiceRun plainBase env (Common.SimState.init Common.KState320.zero, ∅) >>=
        causeRun (foldOrGrind tZkLayout)}[x] ≤
      ENNReal.ofReal (foldError + 2 / 2 ^ 192) + ENNReal.ofReal (freshError Q) + ENNReal.ofReal grindError :=
  (prEvent_bind_mono _ _ _ foldOrGrind_le_runHas).trans (foldInK_or_grindFails_le_t hD)

-- The bound's constants are powers of two past `2^256`.
set_option exponentiation.threshold 1700 in
/-- **The Merkle-lazy world at `T`'s layout says `false` to an environment that counts the refusals** with
probability at most `refusalErrorZk Q + 2 / 2^192`. -/
theorem lazyFalse_le_t {env : Environment tZkLayout} {Q : ℕ} (hD : env.CallsAtMost Q)
    (hcount : ∀ c ∈ support (choiceRun plainBase env
      (Common.SimState.init Common.KState320.zero, ∅)), CountsRefusals c.1) :
    Pr{let b ← lazyWorld false (realPick tZkLayout) env}[b = false] ≤
      ENNReal.ofReal ((refusalErrorZk Q : ℝ) + 2 / 2 ^ 192) := by
  refine (prEvent_refusal_le env hcount).trans ?_
  set mx := choiceRun plainBase env (Common.SimState.init Common.KState320.zero, ∅) with hmx
  have h1 : Pr{let x ← mx >>= refusalCauses}[x] ≤ Pr{let x ← mx >>= causeRun (fourCauses tZkLayout)}[x] :=
    choice_mono _ fun c m z h ↦ refusalCause_imp c m z h
  refine h1.trans ((choice_or_le _ _ _).trans ?_)
  refine (add_le_add (decideNone_le hD) ((choice_or_le _ _ _).trans
    (add_le_add (foldOrGrind_le_t hD) ((choice_or_le _ _ _).trans
      (add_le_add (srcDup_le hD) (collide_le _)))))).trans (le_of_eq ?_)
  have p1 : 0 ≤ refuseHeadError Q := by unfold refuseHeadError; positivity
  have p2 : 0 ≤ foldError + 2 / 2 ^ 192 := by unfold foldError; positivity
  have p3 : 0 ≤ freshError Q := by unfold freshError; positivity
  have p4 : 0 ≤ grindError := by unfold grindError; positivity
  have p5 : (0 : ℝ) ≤ (((Q + 2 ^ 82) * (Q + 2 ^ 82) : ℕ) : ℝ) / 2 ^ 1600 := by positivity
  have p6 : (0 : ℝ) ≤ (m2Error : ℝ) := by unfold m2Error; positivity
  rw [natCast_div_two_pow, ← ENNReal.ofReal_add p2 p3, ← ENNReal.ofReal_add (add_nonneg p2 p3) p4,
    ← ENNReal.ofReal_add p5 p6, ← ENNReal.ofReal_add (add_nonneg (add_nonneg p2 p3) p4)
      (add_nonneg p5 p6), ← ENNReal.ofReal_add p1
      (add_nonneg (add_nonneg (add_nonneg p2 p3) p4) (add_nonneg p5 p6))]
  congr 1
  unfold refusalErrorZk srcNodupError refuseHeadError foldError freshError grindError
  push_cast
  ring

/-- **`T`'s layout: the world with the honest tree refuses rarely**, for an environment of at most `Q` calls whose
choices count the refusals: `romFalse_le`'s with the out-of-domain points `T` does not admit, `2 / 2^192`. -/
theorem romFalse_le_t {env : Environment tZkLayout} {Q : ℕ} (hD : env.CallsAtMost Q)
    (hcount : ∀ c ∈ support (choiceRun plainBase env (Common.SimState.init Common.KState320.zero, ∅)),
      CountsRefusals c.1) :
    Pr{let b ← romWorldE env}[b = false] ≤
      ENNReal.ofReal ((refusalErrorZk Q : ℝ) + 2 / 2 ^ 192 + (lazyError tZkLayout Q : ℝ)) :=
  romFalse_le_of hD (lazyFalse_le_t hD hcount)
    (add_nonneg (by exact_mod_cast refusalErrorZk_nonneg Q) (by positivity))

end Membership.Zk.Compose

end
