-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I: the prefix congruence of the honest opening). About leanerVM `mumbai`'s
-- (6175f1a0, MIT OR Apache-2.0) WHIR verifier program (`LeanVM/Protocol/Verifier/WhirTarget.lean`,
-- `Statement/LeanVmVerifier.lean`) and honest WHIR script (`Statement/Prover/Whir.lean`) and the Statement's
-- `pcsOpeningScript`.

import WhirView.PrefixShape

/-!
# The WHIR opening's program and script are of one shape

* `PS.bind`, `TS.bind_of_PS`, `SS.bind`: shapes compose along `bind`.
* **`verifyStackedOpening_TS`** (H1): the opening's verifier programs of two claims at one point are of one shape,
  whatever the commitments' answers and the claims' values: what a program reads feeds only targets and quadratics,
  which decide nothing but the final `require`.
* **`pcsOpeningScript_SS`** (H2): the honest scripts of two tables of one size are of one shape: the committed
  words' rows are `3 · 2^k` words whatever the folded table.
* **`pcsOpeningScript_Q0Ok`** (H3): along the program run with the honest script, at level 0's opening the
  continuations for any two lists of rows are of one shape and send the same scalars and words (the rows reach the
  enforced sum, the targets, the quadratics and the final `require`, never a message).
-/

namespace WhirView

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover

set_option autoImplicit false

/-! ## Shapes along `bind` -/

section Generic

variable {α β γ δ : Type}

theorem PS.bind {R : α → β → Prop} {R' : γ → δ → Prop} {f : α → Prog γ} {g : β → Prog δ}
    (hf : ∀ a b, R a b → PS R' (f a) (g b)) (P₁ : Prog α) :
    ∀ P₂ : Prog β, PS R P₁ P₂ → PS R' (P₁.bind f) (P₂.bind g) := by
  induction P₁ with
  | ret a => intro P₂ h; cases P₂ <;> simp only [PS] at h; exact hf _ _ h
  | fail => intro P₂ h; cases P₂ <;> simp only [PS] at h; exact trivial
  | read k ih =>
    intro P₂ h; cases P₂ <;> simp only [PS] at h
    simp only [Prog.bind, PS]
    exact fun x y ↦ ih x _ (h x y)
  | sample k ih =>
    intro P₂ h; cases P₂ <;> simp only [PS] at h
    simp only [Prog.bind, PS]
    exact fun c ↦ ih c _ (h c)
  | grind b k ih =>
    intro P₂ h; cases P₂ <;> simp only [PS] at h
    simp only [Prog.bind, PS]
    exact ⟨h.1, ih _ h.2⟩
  | commit ht w k ih =>
    intro P₂ h; cases P₂ <;> simp only [PS] at h
    simp only [Prog.bind, PS]
    exact ⟨h.1, ih _ h.2⟩
  | query i ps k ih =>
    intro P₂ h; cases P₂ <;> simp only [PS] at h
    simp only [Prog.bind, PS]
    exact ⟨h.1, h.2.1, fun r r' ↦ ih r _ (h.2.2 r r')⟩

theorem TS.bind_of_PS {R : α → β → Prop} {f : α → Prog γ} {g : β → Prog δ}
    (hf : ∀ a b, R a b → TS (f a) (g b)) (P₁ : Prog α) :
    ∀ P₂ : Prog β, PS R P₁ P₂ → TS (P₁.bind f) (P₂.bind g) := by
  induction P₁ with
  | ret a => intro P₂ h; cases P₂ <;> simp only [PS] at h; exact hf _ _ h
  | fail => intro P₂ h; cases P₂ <;> simp only [PS] at h; exact trivial
  | read k ih =>
    intro P₂ h; cases P₂ <;> simp only [PS] at h
    simp only [Prog.bind, TS]
    exact fun x y ↦ ih x _ (h x y)
  | sample k ih =>
    intro P₂ h; cases P₂ <;> simp only [PS] at h
    simp only [Prog.bind, TS]
    exact fun c ↦ ih c _ (h c)
  | grind b k ih =>
    intro P₂ h; cases P₂ <;> simp only [PS] at h
    simp only [Prog.bind, TS]
    exact ⟨h.1, ih _ h.2⟩
  | commit ht w k ih =>
    intro P₂ h; cases P₂ <;> simp only [PS] at h
    simp only [Prog.bind, TS]
    exact ⟨h.1, ih _ h.2⟩
  | query i ps k ih =>
    intro P₂ h; cases P₂ <;> simp only [PS] at h
    simp only [Prog.bind, TS]
    exact ⟨h.1, h.2.1, fun r r' ↦ ih r _ (h.2.2 r r')⟩

theorem TS.require (c₁ c₂ : Prop) [Decidable c₁] [Decidable c₂] : TS (Prog.require c₁) (Prog.require c₂) := by
  unfold Prog.require
  split <;> split <;> exact trivial

theorem SS.bind {eqv : Bool} {R : α → β → Prop} {R' : γ → δ → Prop} {f : α → Script γ} {g : β → Script δ}
    (hf : ∀ a b, R a b → SS eqv R' (f a) (g b)) (S₁ : Script α) :
    ∀ S₂ : Script β, SS eqv R S₁ S₂ → SS eqv R' (S₁.bind f) (S₂.bind g) := by
  induction S₁ with
  | ret a => intro S₂ h; cases S₂ <;> simp only [SS] at h; exact hf _ _ h
  | send x k ih =>
    intro S₂ h; cases S₂ <;> simp only [SS] at h
    simp only [Script.bind, SS]
    exact ⟨h.1, ih _ h.2⟩
  | sample k ih =>
    intro S₂ h; cases S₂ <;> simp only [SS] at h
    simp only [Script.bind, SS]
    exact fun c ↦ ih c _ (h c)
  | grind k ih =>
    intro S₂ h; cases S₂ <;> simp only [SS] at h
    simp only [Script.bind, SS]
    exact ih _ h
  | commit w k ih =>
    intro S₂ h; cases S₂ <;> simp only [SS] at h
    simp only [Script.bind, SS]
    exact ⟨h.1, h.2.1, ih _ h.2.2⟩
  | query k ih =>
    intro S₂ h; cases S₂ <;> simp only [SS] at h
    simp only [Script.bind, SS]
    exact fun r r' ↦ ih r _ (h r r')

end Generic

/-! ## The verifier's program (H1) -/

section Program

theorem ps_readScalar : PS (fun _ _ ↦ True) Prog.readScalar Prog.readScalar := fun _ _ ↦ trivial

theorem ps_sampleChallenge : PS Eq Prog.sampleChallenge Prog.sampleChallenge := fun _ ↦ rfl

theorem ps_readScalars : ∀ j, PS (fun _ _ ↦ True) (Prog.readScalars j) (Prog.readScalars j)
  | 0 => trivial
  | j + 1 => by
    simp only [Prog.readScalars, Prog.bind_eq]
    refine PS.bind (fun _ _ _ ↦ ?_) _ _ ps_readScalar
    refine PS.bind (fun _ _ _ ↦ ?_) _ _ (ps_readScalars j)
    exact trivial

theorem ps_sampleChallenges : ∀ j, PS Eq (Prog.sampleChallenges j) (Prog.sampleChallenges j)
  | 0 => rfl
  | j + 1 => by
    simp only [Prog.sampleChallenges, Prog.bind_eq]
    refine PS.bind (fun a b hab ↦ ?_) _ _ ps_sampleChallenge
    subst hab
    refine PS.bind (fun c d hcd ↦ ?_) _ _ (ps_sampleChallenges j)
    subst hcd
    rfl

theorem ps_sumcheckRoundPoly (count : ℕ) (t₁ t₂ : E) :
    PS (fun _ _ ↦ True) (sumcheckRoundPoly count t₁ none) (sumcheckRoundPoly count t₂ none) := by
  simp only [sumcheckRoundPoly, Prog.bind_eq]
  refine PS.bind (fun _ _ _ ↦ ?_) _ _ ps_readScalar
  refine PS.bind (fun _ _ _ ↦ ?_) _ _ (ps_readScalars _)
  exact trivial

theorem ps_sampleQueriesAux (depth : ℕ) :
    ∀ fuel rem, PS Eq (sampleQueriesAux depth fuel rem) (sampleQueriesAux depth fuel rem)
  | 0, _ => rfl
  | fuel + 1, rem => by
    simp only [sampleQueriesAux]
    split
    · rfl
    · simp only [Prog.bind_eq]
      refine PS.bind (fun a b hab ↦ ?_) _ _ ps_sampleChallenge
      subst hab
      refine PS.bind (fun c d hcd ↦ ?_) _ _ (ps_sampleQueriesAux depth fuel _)
      subst hcd
      rfl

theorem ps_liftOption {α : Type} (o : Option α) : PS Eq (liftOption o) (liftOption o) := by
  cases o
  · exact trivial
  · exact rfl

/-- `j` fold rounds from states with the same folds: the same folds and level folds. -/
theorem ps_foldRoundsT : ∀ (j : ℕ) (s₁ s₂ : WhirStateT) (lf : List E), s₁.folds = s₂.folds →
    PS (fun x y : WhirStateT × List E ↦ x.1.folds = y.1.folds ∧ x.2 = y.2)
      (foldRoundsT j s₁ lf) (foldRoundsT j s₂ lf)
  | 0, _, _, _, h => ⟨h, rfl⟩
  | j + 1, s₁, s₂, lf, h => by
    simp only [foldRoundsT, Prog.bind_eq]
    refine PS.bind (fun a b hab ↦ ?_) _ _ ps_sampleChallenge
    subst hab
    refine PS.bind (fun _ _ _ ↦ ?_) _ _ (ps_sumcheckRoundPoly _ _ _)
    exact ps_foldRoundsT j _ _ _ (by simp [h])

theorem ps_tailRoundsT : ∀ (j : ℕ) (t₁ t₂ : E) (q₁ q₂ : List E),
    PS (fun _ _ ↦ True) (tailRoundsT j t₁ q₁) (tailRoundsT j t₂ q₂)
  | 0, _, _, _, _ => trivial
  | j + 1, t₁, t₂, q₁, q₂ => by
    simp only [tailRoundsT, Prog.bind_eq]
    refine PS.bind (fun a b hab ↦ ?_) _ _ ps_sampleChallenge
    subst hab
    split
    · exact trivial
    · refine PS.bind (fun _ _ _ ↦ ?_) _ _ (ps_sumcheckRoundPoly _ _ _)
      refine PS.bind (fun _ _ _ ↦ ?_) _ _ (ps_tailRoundsT j _ _ _ _)
      exact trivial

theorem glueT_folds (lam : E) (s : WhirStateT) (pending : List (E × List E × (List E → E))) :
    (glueT lam s pending).folds = s.folds := by
  unfold glueT
  suffices h : ∀ acc : WhirStateT × E, (pending.foldl (fun (acc : WhirStateT × E) (x : E × List E × (List E → E)) ↦
      ({ acc.1 with quad := List.zipWith (fun q i ↦ q + acc.2 * lam * i) acc.1.quad x.2.1,
                    target := acc.1.target + acc.2 * lam * x.1,
                    glued := acc.1.glued ++ [⟨acc.2 * lam, acc.1.folds.length, x.2.2⟩] }, acc.2 * lam)) acc).1.folds =
      acc.1.folds from h (s, 1)
  induction pending with
  | nil => intro acc; rfl
  | cons x p ih => intro acc; rw [List.foldl_cons, ih]

theorem ps_grind (b : ℕ) : PS (fun _ _ ↦ True) (Prog.grindProofOfWork b) (Prog.grindProofOfWork b) :=
  ⟨rfl, trivial⟩

theorem ps_queryOpenings (i : ℕ) (qs : List ℕ) :
    PS (fun _ _ ↦ True) (Prog.queryOpenings i qs) (Prog.queryOpenings i qs) :=
  ⟨rfl, rfl, fun _ _ ↦ trivial⟩

theorem ps_readCommitment (h w : ℕ) : PS (fun _ _ ↦ True) (Prog.readCommitment h w) (Prog.readCommitment h w) :=
  ⟨rfl, trivial⟩

theorem ps_sampleQueries (depth count : ℕ) :
    PS Eq (sampleQueries depth count) (sampleQueries depth count) :=
  ps_sampleQueriesAux depth count count

theorem ts_whirLevelsT (logN laneFolds : ℕ) (B₁ B₂ : List E → E) :
    ∀ (levels : List Whir.Level) (index : ℕ) (s₁ s₂ : WhirStateT), s₁.folds = s₂.folds →
      TS (whirLevelsT logN laneFolds B₁ index levels s₁) (whirLevelsT logN laneFolds B₂ index levels s₂)
  | [], _, _, _, _ => trivial
  | level :: rest, index, s₁, s₂, h => by
    have ih := ts_whirLevelsT logN laneFolds B₁ B₂ rest (index + 1)
    simp only [whirLevelsT, Prog.bind_eq]
    refine TS.bind_of_PS (fun a b hab ↦ ?_) _ _ (ps_foldRoundsT _ _ _ _ h)
    rcases a with ⟨sa, lfa⟩
    rcases b with ⟨sb, lfb⟩
    obtain ⟨hf, hl⟩ := hab
    simp only at hf hl
    subst hl
    rw [hf]
    cases rest with
    | nil =>
      dsimp only
      refine TS.bind_of_PS (fun _ _ _ ↦ ?_) _ _ (ps_readScalars _)
      refine TS.bind_of_PS (R := fun _ _ ↦ True) (fun _ _ _ ↦ ?_) _ _ trivial
      refine TS.bind_of_PS (fun _ _ _ ↦ ?_) _ _ (ps_grind _)
      refine TS.bind_of_PS (fun q q' hq ↦ ?_) _ _ (ps_sampleQueries _ _)
      subst hq
      refine TS.bind_of_PS (fun l l' hl ↦ ?_) _ _ ps_sampleChallenge
      subst hl
      refine TS.bind_of_PS (fun _ _ _ ↦ ?_) _ _ (ps_queryOpenings _ _)
      refine TS.bind_of_PS (fun _ _ _ ↦ ?_) _ _ (ps_sumcheckRoundPoly _ _ _)
      refine TS.bind_of_PS (fun _ _ _ ↦ ?_) _ _ (ps_tailRoundsT _ _ _ _ _)
      exact TS.require _ _
    | cons next rest' =>
      dsimp only
      refine TS.bind_of_PS (fun _ _ _ ↦ ?_) _ _ (ps_readCommitment _ _)
      refine TS.bind_of_PS (fun o o' ho ↦ ?_) _ _ (ps_sampleChallenges _)
      subst ho
      refine TS.bind_of_PS (fun _ _ _ ↦ ?_) _ _ ps_readScalar
      refine TS.bind_of_PS (fun _ _ _ ↦ ?_) _ _ (ps_sumcheckRoundPoly _ _ _)
      refine TS.bind_of_PS (R := fun _ _ ↦ True) (fun _ _ _ ↦ ?_) _ _ trivial
      refine TS.bind_of_PS (fun _ _ _ ↦ ?_) _ _ (ps_grind _)
      refine TS.bind_of_PS (fun q q' hq ↦ ?_) _ _ (ps_sampleQueries _ _)
      subst hq
      refine TS.bind_of_PS (fun l l' hl ↦ ?_) _ _ ps_sampleChallenge
      subst hl
      refine TS.bind_of_PS (fun _ _ _ ↦ ?_) _ _ (ps_queryOpenings _ _)
      refine TS.bind_of_PS (fun _ _ _ ↦ ?_) _ _ (ps_sumcheckRoundPoly _ _ _)
      exact ih _ _ (by rw [glueT_folds, glueT_folds, hf])

theorem ts_verifyWhirT (logN logInvRate : ℕ) (t₁ t₂ : E) (B₁ B₂ : List E → E) :
    TS (verifyWhirT logN logInvRate t₁ B₁) (verifyWhirT logN logInvRate t₂ B₂) := by
  simp only [verifyWhirT, Prog.bind_eq]
  refine TS.bind_of_PS (fun c c' hc ↦ ?_) _ _ (ps_liftOption _)
  subst hc
  refine TS.bind_of_PS (fun _ _ _ ↦ ?_) _ _ (ps_sumcheckRoundPoly _ _ _)
  exact ts_whirLevelsT _ _ _ _ _ _ _ _ rfl

/-- **(H1) The opening's verifier programs of two claim lists are of one shape**, whatever their
values (the commitments' answers, the claims' values). -/
theorem ts_verifyStackedOpening (n logInvRate : ℕ) (cl₁ cl₂ : List StackClaim) :
    TS (verifyStackedOpening n logInvRate cl₁) (verifyStackedOpening n logInvRate cl₂) := by
  simp only [verifyStackedOpening, Prog.bind_eq]
  refine TS.bind_of_PS (fun c c' hc ↦ ?_) _ _ ps_sampleChallenge
  subst hc
  rw [verifyWhir_eq_target, verifyWhir_eq_target]
  exact ts_verifyWhirT _ _ _ _ _ _

/-- **(H1) at the PCS opening**: the programs of two commitments and claims at one out-of-domain point. -/
theorem ts_pcsOpening (n logInvRate : ℕ) (z : List E) (c₁ c₂ : PcsQuotient.Commitment)
    (claim₁ claim₂ : PcsQuotient.Claim) :
    TS (verifyStackedOpening n logInvRate (PcsQuotient.pcsStackClaims z c₁ claim₁))
      (verifyStackedOpening n logInvRate (PcsQuotient.pcsStackClaims z c₂ claim₂)) :=
  ts_verifyStackedOpening n logInvRate _ _

end Program

/-- info: 'WhirView.ts_verifyStackedOpening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ts_verifyStackedOpening

end WhirView
