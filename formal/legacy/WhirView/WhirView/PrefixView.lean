-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I: the prefix congruence of the honest opening). `openF_corr_view` follows
-- `WhirView.proveClaimWith_congr_view` (`ViewBridge.lean`) on a feed.

import WhirView.PrefixLane

/-!
# One opening on a feed, through the view

`openF_corr` states its conditions on the prover's arrays; here they are `V5zCore.view`'s, at coins whose
out-of-domain point, `λ` and lane challenges are the path's (`openF_corr_view`): two tables whose views agree in (V2)
and `f₁` agree along the path, strictly if their trees open alike where the path opens them, not strictly if level
0's rows reach no call.
-/

namespace WhirView

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover PcsQuotient V5zCore
open LeanVM.Protocol.Whir.Complete (foldAll)

set_option autoImplicit false

variable (fuel : ℕ)

/-- The opening's weight table at an out-of-domain point `z` is `V5zCore`'s at coins with that point. -/
theorem pcsWeightTable_toList_z {n nq : ℕ} (claim : Claim) (hn : claim.point.length = n) (h6 : 6 ≤ n)
    (co : OpenCoins n 1 nq) (P : Fin n → E) (hP : List.ofFn P = claim.point) (z : List E)
    (hz : List.ofFn (co.z 0) = z) :
    (pcsWeightTable claim.point.length z claim.point co.lam).toList = weight₀ co P := by
  unfold weight₀
  subst hn
  refine pcsWeightTable_toList h6 _ _ _ ?_ ?_ rfl co.lam
  · simp [V5zCore.stackClaims, hz, hP]
  · rw [← hz]; simp

theorem laneMsg_eq_roundAt_z {n nq : ℕ} (claim : Claim) (hn : claim.point.length = n) (h6 : 6 ≤ n)
    (co : OpenCoins n 1 nq) (P : Fin n → E) (hP : List.ofFn P = claim.point) (z : List E)
    (hz : List.ofFn (co.z 0) = z) (t : Table n) (i : Fin 6) :
    laneMsg (foldsUpTo co i) (pcsWeightTable claim.point.length z claim.point co.lam) (stack₀A n t.toArray) =
      roundAt co P t i := by
  rw [laneMsg_eq, pcsWeightTable_toList_z claim hn h6 co P hP z hz, stack₀A_toList]
  rfl

/-- **One opening on a feed, through the view.** -/
theorem openF_corr_view (strict : Bool) {n nq : ℕ} (tr₁ tr₂ : Tree) (t₁ t₂ : Table n) (z : List E)
    (c : Commitment) (claim : Claim) (hn : claim.point.length = n) (hadm : Whir.Admissible n logInvRate)
    (sp : Sponge) (st : FS) (co : OpenCoins n 1 nq) (P : Fin n → E) (hP : List.ofFn P = claim.point)
    (hz : List.ofFn (co.z 0) = z)
    (hlam : co.lam = openLam (traceF fuel (verifyStackedOpening claim.point.length logInvRate
      (pcsStackClaims z c claim)) (some (pcsOpeningScript claim.point.length t₁.toArray z c claim)) sp [tr₁] st))
    (hα : List.ofFn co.α = (openAlpha (traceF fuel (verifyStackedOpening claim.point.length logInvRate
      (pcsStackClaims z c claim)) (some (pcsOpeningScript claim.point.length t₁.toArray z c claim)) sp [tr₁]
        st)).take 6)
    (hrounds : (view co P t₁).rounds = (view co P t₂).rounds) (hf₁ : (view co P t₁).f₁ = (view co P t₂).f₁)
    (hs : strict = true → ∀ ps ∈ queriesAt 0 (traceF fuel (verifyStackedOpening claim.point.length logInvRate
        (pcsStackClaims z c claim)) (some (pcsOpeningScript claim.point.length t₁.toArray z c claim)) sp [tr₁] st),
      ps.map tr₁.opening = ps.map tr₂.opening)
    (hq : strict = false → Q0Ok (verifyStackedOpening claim.point.length logInvRate (pcsStackClaims z c claim))
      (some (pcsOpeningScript claim.point.length t₁.toArray z c claim))) :
    CorrF fuel strict (verifyStackedOpening claim.point.length logInvRate (pcsStackClaims z c claim))
      (some (pcsOpeningScript claim.point.length t₁.toArray z c claim))
      (some (pcsOpeningScript claim.point.length t₂.toArray z c claim)) sp [tr₁] [tr₂] st := by
  subst hn
  have h6 : 6 ≤ claim.point.length := by
    have := hadm.1; simp only [Whir.minLogStack] at this; omega
  generalize hτ : traceF fuel (verifyStackedOpening claim.point.length logInvRate (pcsStackClaims z c claim))
    (some (pcsOpeningScript claim.point.length t₁.toArray z c claim)) sp [tr₁] st = τ at *
  generalize hβ : openAlpha τ = β at *
  have hfoldL : ∀ t : Table claim.point.length,
      (foldsW (β.take 6) (stack₀A claim.point.length t.toArray)).toList = foldAll (stack₀ t) (List.ofFn co.α) := by
    intro t; rw [foldsW_toList, stack₀A_toList, hα]
  have hfold : foldsW (β.take 6) (stack₀A claim.point.length t₁.toArray) =
      foldsW (β.take 6) (stack₀A claim.point.length t₂.toArray) := by
    apply Array.ext'
    rw [hfoldL, hfoldL]
    have hlen : ∀ t : Table claim.point.length,
        (foldAll (stack₀ t) (List.ofFn co.α)).length = 2 ^ (claim.point.length - 6) := by
      intro t
      unfold stack₀
      rw [Whir.Complete.length_foldAll_f₀ (Whir.Complete.length_stackTable _ _) _ (by simpa using h6)]
      simp
    refine Enc.list_ext_getD (by rw [hlen, hlen]) fun i hi ↦ ?_
    rw [hlen] at hi
    exact congrFun hf₁ ⟨i, hi⟩
  have hmsg : ∀ i (hi : i < 6), laneMsg (β.take i) (pcsWeightTable claim.point.length z claim.point co.lam)
        (stack₀A claim.point.length t₁.toArray) =
      laneMsg (β.take i) (pcsWeightTable claim.point.length z claim.point co.lam)
        (stack₀A claim.point.length t₂.toArray) := by
    intro i hi
    rw [← foldsUpTo_eq co hα i hi.le, laneMsg_eq_roundAt_z claim rfl h6 co P hP z hz t₁ ⟨i, hi⟩,
      laneMsg_eq_roundAt_z claim rfl h6 co P hP z hz t₂ ⟨i, hi⟩]
    exact congrFun hrounds ⟨i, hi⟩
  rw [hlam] at hmsg
  have hadm' : Whir.Admissible claim.point.length logInvRate := hadm
  refine openF_corr fuel strict tr₁ tr₂ t₁.toArray t₂.toArray z c claim hadm' sp st ?_ ?_ ?_ hq
  · rw [hτ]; simpa using hmsg 0 (by omega)
  · rw [hτ, hβ]
    refine ⟨fun i hi ↦ ?_, hfold⟩
    rcases Nat.lt_or_ge (i + 1) 6 with h | h
    · exact hmsg (i + 1) h
    · have : i + 1 = 6 := by omega
      rw [this]
      simp only [laneMsg, stack₀A] at hfold ⊢
      rw [hfold]
  · rw [hτ]; exact hs

end WhirView
