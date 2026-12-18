-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I: the prefix congruence of the honest opening). `corrF_trees` and
-- `corrF_lane` follow `WhirView.corrRun_trees` (`Run.lean`) and `WhirView.corrRun_lane` (`Lane.lean`) on a feed.

import WhirView.PrefixRun
import WhirView.Lane

/-!
# Agreeing along the path on a feed: the trees and the lane rounds

* **`corrF_trees`**: one program, one script, two lists of trees equal but for the first, which agree wherever the
  path opens it: the runs agree along the path, strictly. **`corrF_trees_q0`**: the same without the openings'
  agreement, when level 0's rows reach no call (`Q0Ok`): the runs agree along the path, not strictly.
* **`corrF_lane`**: `j` fold rounds of two stack tables whose round polynomials agree at the challenges the run
  draws and whose folds agree after them, then one continuation: the runs agree along the path.
-/

namespace WhirView

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover PcsQuotient

set_option autoImplicit false

variable (fuel : ℕ)

/-- **One script, two trees at commitment `0`** agreeing wherever the path opens it: the runs agree along the path
(strictly). -/
theorem corrF_trees (strict : Bool) {γ β : Type} :
    ∀ (P : Prog γ) (S : Option (Script β)) (sp : Sponge) (t₁ t₂ : Tree) (L : List Tree) (s : FS),
      (∀ ps ∈ queriesAt 0 (traceF fuel P S sp (t₁ :: L) s), ps.map t₁.opening = ps.map t₂.opening) →
      CorrF fuel strict P S S sp (t₁ :: L) (t₂ :: L) s := by
  intro P
  induction P with
  | ret a => intros; trivial
  | fail => intros; trivial
  | read k ih =>
    intro S sp t₁ t₂ L s h
    exact ⟨rfl, ih _ _ _ _ _ _ _ h⟩
  | sample k ih =>
    intro S sp t₁ t₂ L s h
    simp only [traceF, queriesAt_chal] at h
    exact ih _ _ _ _ _ _ _ h
  | grind bits k ih =>
    intro S sp t₁ t₂ L s h
    simp only [traceF] at h
    simp only [CorrF]
    revert h
    cases ((findNonceM fpop bits sp fuel).run s).1 with
    | none => intro _; trivial
    | some n => intro h; exact ih _ _ _ _ _ _ h
  | commit ht w k ih =>
    intro S sp t₁ t₂ L s h
    simp only [traceF, List.cons_append] at h
    refine ⟨rfl, ?_⟩
    simp only [List.cons_append]
    exact ih _ _ _ _ _ _ h
  | query i ps k ih =>
    intro S sp t₁ t₂ L s h
    simp only [traceF] at h
    simp only [CorrF]
    rcases i with _ | j
    · simp only [List.getElem?_cons_zero] at h ⊢
      simp only [queriesAt_qry, ite_true, List.mem_cons, forall_eq_or_imp] at h
      exact Or.inl ⟨h.1, ih _ _ _ _ _ _ _ h.2⟩
    · simp only [List.getElem?_cons_succ] at h ⊢
      revert h
      cases L[j]? with
      | none => intro _; trivial
      | some t =>
        intro h
        simp only [queriesAt_qry, Nat.succ_ne_zero, ite_false] at h
        exact Or.inl ⟨rfl, ih _ _ _ _ _ _ _ h⟩

/-- **One script, two trees at commitment `0`, level 0's rows reaching no call**: the runs agree along the path,
not strictly. -/
theorem corrF_trees_q0 {γ β : Type} :
    ∀ (P : Prog γ) (S : Option (Script β)) (sp : Sponge) (t₁ t₂ : Tree) (L : List Tree) (s : FS),
      Q0Ok P S → CorrF fuel false P S S sp (t₁ :: L) (t₂ :: L) s := by
  intro P
  induction P with
  | ret a => intros; trivial
  | fail => intros; trivial
  | read k ih =>
    intro S sp t₁ t₂ L s h
    exact ⟨rfl, ih _ _ _ _ _ _ _ h⟩
  | sample k ih =>
    intro S sp t₁ t₂ L s h
    exact ih _ _ _ _ _ _ _ (h _)
  | grind bits k ih =>
    intro S sp t₁ t₂ L s h
    simp only [CorrF]
    cases ((findNonceM fpop bits sp fuel).run s).1 with
    | none => trivial
    | some n => exact ih _ _ _ _ _ _ h
  | commit ht w k ih =>
    intro S sp t₁ t₂ L s h
    refine ⟨rfl, ?_⟩
    simp only [List.cons_append]
    exact ih _ _ _ _ _ _ h
  | query i ps k ih =>
    intro S sp t₁ t₂ L s h
    simp only [CorrF]
    rcases i with _ | j
    · simp only [List.getElem?_cons_zero]
      obtain ⟨hT, hS⟩ := h.1 rfl _ _
      exact Or.inr ⟨by trivial, hT, hS, by simp⟩
    · simp only [List.getElem?_cons_succ]
      cases L[j]? with
      | none => trivial
      | some t => exact Or.inl ⟨by trivial, ih _ _ _ _ _ _ _ (h.2 (Nat.succ_ne_zero j) _)⟩

/-- **The lane rounds agree along the path on a feed.** `j` fold rounds from the verifier state `sT` and the prover
state `s`, the weight table `W`, the stack tables `g₁`, `g₂`, then the continuations `K` and `G`: if the lane
condition holds at the challenges the run of `g₁` draws, and (strictly) the trees at commitment `0` agree wherever
that run opens it, or (not strictly) level 0's rows reach no call, the runs agree along the path. -/
theorem corrF_lane (strict : Bool) {γ β : Type} (K : WhirStateT × List E → Prog γ)
    (G : WhirState × List E × Array E × Array E → Script β) (t₁ t₂ : Tree) (L : List Tree) :
    ∀ (j : ℕ) (sT : WhirStateT) (s : WhirState) (lf : List E) (W g₁ g₂ : Array E) (sp : Sponge) (st : FS),
      LaneOK W g₁ g₂ j (chals (traceF fuel ((foldRoundsT j sT lf).bind K)
        (some ((foldRoundsA j s lf W g₁).bind G)) sp (t₁ :: L) st)) →
      (strict = true → ∀ ps ∈ queriesAt 0 (traceF fuel ((foldRoundsT j sT lf).bind K)
        (some ((foldRoundsA j s lf W g₁).bind G)) sp (t₁ :: L) st), ps.map t₁.opening = ps.map t₂.opening) →
      (strict = false → Q0Ok ((foldRoundsT j sT lf).bind K) (some ((foldRoundsA j s lf W g₁).bind G))) →
      CorrF fuel strict ((foldRoundsT j sT lf).bind K) (some ((foldRoundsA j s lf W g₁).bind G))
        (some ((foldRoundsA j s lf W g₂).bind G)) sp (t₁ :: L) (t₂ :: L) st
  | 0, sT, s, lf, W, g₁, g₂, sp, st, hl, hs, hq => by
    have hg : g₁ = g₂ := by simpa [LaneOK] using hl.2
    subst hg
    cases strict with
    | true => exact corrF_trees fuel true _ _ _ _ _ _ _ (hs rfl)
    | false => exact corrF_trees_q0 fuel _ _ _ _ _ _ _ (hq rfl)
  | j + 1, sT, s, lf, W, g₁, g₂, sp, st, hl, hs, hq => by
    simp only [foldRoundsT, foldRoundsA, roundA_eq, Prog.bind_eq, Prog.bind_assoc, Prog.sampleChallenge,
      sumcheckRoundPoly, Prog.readScalar, Prog.readScalars, Prog.bind, Script.bind_eq,
      Script.sampleE, Script.bind] at hl hs hq ⊢
    simp only [traceF, chals_chal, queriesAt_chal, Script.afterSample, Script.msgOf, Script.afterSend,
      CorrF, Q0Ok] at hl hs hq ⊢
    obtain ⟨hm, hl⟩ := hl.succ
    simp only [laneMsg, foldsW_nil, Prod.mk.injEq] at hm
    rw [← hm.1, ← hm.2]
    exact ⟨rfl, rfl, corrF_lane strict K G t₁ t₂ L j _ _ _ _ _ _ _ _ hl hs (fun h ↦ hq h _)⟩

/-! ## One opening on a feed -/

/-- **One opening agrees along the path on a feed** (as `proveClaimWith_congr`): two tables `a₁`, `a₂` and two
trees, one out-of-domain point `z`, one commitment and claim: if the round polynomials `P₀ … P₅` and `f₁` agree at
the challenges of the path of `(t₁, a₁)`, and (strictly) the trees open alike where that path opens them, or (not
strictly) level 0's rows reach no call, the runs agree along the path. -/
theorem openF_corr (strict : Bool) (t₁ t₂ : Tree) (a₁ a₂ : Array K) (z : List E) (c : Commitment) (claim : Claim)
    (hadm : Whir.Admissible claim.point.length logInvRate) (sp : Sponge) (st : FS)
    (h₀ : laneMsg [] (pcsWeightTable claim.point.length z claim.point (openLam (traceF fuel
        (verifyStackedOpening claim.point.length logInvRate (pcsStackClaims z c claim))
        (some (pcsOpeningScript claim.point.length a₁ z c claim)) sp [t₁] st)))
        (stack₀A claim.point.length a₁) =
      laneMsg [] (pcsWeightTable claim.point.length z claim.point (openLam (traceF fuel
        (verifyStackedOpening claim.point.length logInvRate (pcsStackClaims z c claim))
        (some (pcsOpeningScript claim.point.length a₁ z c claim)) sp [t₁] st)))
        (stack₀A claim.point.length a₂))
    (hlane : LaneOK (pcsWeightTable claim.point.length z claim.point (openLam (traceF fuel
        (verifyStackedOpening claim.point.length logInvRate (pcsStackClaims z c claim))
        (some (pcsOpeningScript claim.point.length a₁ z c claim)) sp [t₁] st)))
      (stack₀A claim.point.length a₁) (stack₀A claim.point.length a₂) 6 (openAlpha (traceF fuel
        (verifyStackedOpening claim.point.length logInvRate (pcsStackClaims z c claim))
        (some (pcsOpeningScript claim.point.length a₁ z c claim)) sp [t₁] st)))
    (hs : strict = true → ∀ ps ∈ queriesAt 0 (traceF fuel
        (verifyStackedOpening claim.point.length logInvRate (pcsStackClaims z c claim))
        (some (pcsOpeningScript claim.point.length a₁ z c claim)) sp [t₁] st),
      ps.map t₁.opening = ps.map t₂.opening)
    (hq : strict = false → Q0Ok (verifyStackedOpening claim.point.length logInvRate (pcsStackClaims z c claim))
      (some (pcsOpeningScript claim.point.length a₁ z c claim))) :
    CorrF fuel strict (verifyStackedOpening claim.point.length logInvRate (pcsStackClaims z c claim))
      (some (pcsOpeningScript claim.point.length a₁ z c claim))
      (some (pcsOpeningScript claim.point.length a₂ z c claim)) sp [t₁] [t₂] st := by
  obtain ⟨q₀, rest, hc, -⟩ := Whir.Complete.exists_ladder hadm
  unfold openLam openAlpha stack₀A at *
  simp only [verifyStackedOpening, verifyWhir_eq_target, verifyWhirT, pcsOpeningScript,
    hc, Verifier.liftOption, sumcheckRoundPoly, Prog.readScalar, Prog.readScalars, Prog.sampleChallenge,
    Prog.bind_eq, Prog.pure_eq, Prog.bind, whirLevelsT, levelsA, roundA_eq, Script.bind_eq, Script.pure_eq,
    Script.sampleE, Script.bind] at h₀ hlane hs hq ⊢
  simp only [traceF, chals_chal, queriesAt_chal, Script.afterSample, Script.msgOf, Script.afterSend, CorrF,
    Q0Ok, List.headD_cons, List.drop_succ_cons, List.drop_zero] at h₀ hlane hs hq ⊢
  simp only [laneMsg, foldsW_nil, Prod.mk.injEq] at h₀
  rw [← h₀.1, ← h₀.2]
  exact ⟨rfl, rfl, corrF_lane fuel strict _ _ t₁ t₂ [] _ _ _ _ _ _ _ _ _ hlane hs (fun h ↦ hq h _)⟩

end WhirView
