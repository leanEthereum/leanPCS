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

/-! ## The honest script (H2, and H3's sends) -/

section Script

variable (eqv : Bool)

theorem ss_sendList : ∀ (l₁ l₂ : List E), l₁.length = l₂.length → (eqv = true → l₁ = l₂) →
    SS eqv (fun _ _ ↦ True) (Script.sendList l₁) (Script.sendList l₂)
  | [], [], _, _ => trivial
  | x :: l₁, y :: l₂, hl, he => by
    simp only [Script.sendList, SS]
    exact ⟨fun h ↦ by have := he h; simp only [List.cons.injEq] at this; exact this.1,
      ss_sendList l₁ l₂ (by simpa using hl) fun h ↦ by have := he h; simp only [List.cons.injEq] at this; exact this.2⟩

theorem ss_sampleE : SS eqv Eq Script.sampleE Script.sampleE := fun _ ↦ rfl

theorem ss_sampleN : ∀ j, SS eqv Eq (Script.sampleN j) (Script.sampleN j)
  | 0 => rfl
  | j + 1 => by
    simp only [Script.sampleN, Script.bind_eq]
    refine SS.bind (fun a b hab ↦ ?_) _ _ (ss_sampleE eqv)
    subst hab
    refine SS.bind (fun c d hcd ↦ ?_) _ _ (ss_sampleN j)
    subst hcd
    rfl

theorem ss_sampleQueriesS (depth : ℕ) :
    ∀ fuel rem, SS eqv Eq (sampleQueriesS depth fuel rem) (sampleQueriesS depth fuel rem)
  | 0, _ => rfl
  | fuel + 1, rem => by
    simp only [sampleQueriesS]
    split
    · rfl
    · simp only [Script.bind_eq]
      refine SS.bind (fun a b hab ↦ ?_) _ _ (ss_sampleE eqv)
      subst hab
      refine SS.bind (fun c d hcd ↦ ?_) _ _ (ss_sampleQueriesS depth fuel _)
      subst hcd
      rfl

theorem ss_roundA (c₁ c₂ : E) (W₁ W₂ g₁ g₂ : Array E) (h : eqv = true → W₁ = W₂ ∧ g₁ = g₂) :
    SS eqv (fun _ _ ↦ True) (roundA c₁ W₁ g₁) (roundA c₂ W₂ g₂) := by
  simp only [roundA, Script.bind_eq, Script.sendE, Script.sendList, Script.bind, SS]
  refine ⟨fun he ↦ by rw [(h he).1, (h he).2], fun he ↦ by rw [(h he).1, (h he).2], trivial⟩

theorem size_foldPairsW (r : E) (t : Array E) : (foldPairsW r t).size = t.size / 2 := by
  simp [foldPairsW]

/-- `j` fold rounds of the honest script from states with the same folds, tables of one size (the same tables
with `eqv`). -/
theorem ss_foldRoundsA : ∀ (j : ℕ) (s₁ s₂ : WhirState) (lf : List E) (W₁ W₂ g₁ g₂ : Array E),
    s₁.folds = s₂.folds → g₁.size = g₂.size → (eqv = true → W₁ = W₂ ∧ g₁ = g₂) →
    SS eqv (fun x y : WhirState × List E × Array E × Array E ↦ x.1.folds = y.1.folds ∧ x.2.1 = y.2.1 ∧
        x.2.2.2.size = y.2.2.2.size ∧ (eqv = true → x.2.2.1 = y.2.2.1 ∧ x.2.2.2 = y.2.2.2))
      (foldRoundsA j s₁ lf W₁ g₁) (foldRoundsA j s₂ lf W₂ g₂)
  | 0, _, _, _, _, _, _, _, hs, hg, he => ⟨hs, rfl, hg, he⟩
  | j + 1, s₁, s₂, lf, W₁, W₂, g₁, g₂, hs, hg, he => by
    simp only [foldRoundsA, Script.bind_eq]
    refine SS.bind (fun a b hab ↦ ?_) _ _ (ss_sampleE eqv)
    subst hab
    refine SS.bind (fun _ _ _ ↦ ?_) _ _ (ss_roundA eqv _ _ _ _ _ _ fun h ↦ by obtain ⟨h1, h2⟩ := he h; exact ⟨by rw [h1], by rw [h2]⟩)
    exact ss_foldRoundsA j _ _ _ _ _ _ _ (by simp [hs]) (by simp [size_foldPairsW, hg])
      fun h ↦ by obtain ⟨h1, h2⟩ := he h; exact ⟨by rw [h1], by rw [h2]⟩

theorem ss_tailRoundsA : ∀ (j : ℕ) (q₁ q₂ : List E) (W₁ W₂ g₁ g₂ : Array E), (eqv = true → W₁ = W₂ ∧ g₁ = g₂) →
    SS eqv (fun _ _ ↦ True) (tailRoundsA j q₁ W₁ g₁) (tailRoundsA j q₂ W₂ g₂)
  | 0, _, _, _, _, _, _, _ => trivial
  | j + 1, q₁, q₂, W₁, W₂, g₁, g₂, he => by
    simp only [tailRoundsA, Script.bind_eq]
    refine SS.bind (fun a b hab ↦ ?_) _ _ (ss_sampleE eqv)
    subst hab
    split
    · exact trivial
    · refine SS.bind (fun _ _ _ ↦ ?_) _ _ (ss_roundA eqv _ _ _ _ _ _ fun h ↦ by obtain ⟨h1, h2⟩ := he h; exact ⟨by rw [h1], by rw [h2]⟩)
      exact ss_tailRoundsA j _ _ _ _ _ _ fun h ↦ by obtain ⟨h1, h2⟩ := he h; exact ⟨by rw [h1], by rw [h2]⟩

theorem glue_folds (lam : E) (s : WhirState) (pending : List (List E × (List E → E))) :
    (glue lam s pending).folds = s.folds := by
  unfold glue
  suffices h : ∀ acc : WhirState × E, (pending.foldl (fun (acc : WhirState × E) (x : List E × (List E → E)) ↦
      ({ acc.1 with quad := List.zipWith (fun q i ↦ q + acc.2 * lam * i) acc.1.quad x.1,
                    glued := acc.1.glued ++ [⟨acc.2 * lam, acc.1.folds.length, x.2⟩] }, acc.2 * lam)) acc).1.folds =
      acc.1.folds from h (s, 1)
  induction pending with
  | nil => intro acc; rfl
  | cons x p ih => intro acc; rw [List.foldl_cons, ih]

theorem length_levelWordFast (κ k R : ℕ) (g : Array E) (p : ℕ) :
    (levelWordFast κ k R g p).length = 3 * 2 ^ k := by
  simp only [levelWordFast, levelWordFast.levelWordOf]
  split
  · rw [List.length_flatMap]
    simp [Nat.mul_comm]
  · simp [Whir.Complete.levelWord, Whir.Complete.laneCodes, Whir.Complete.limbsOf, List.length_flatMap,
      Function.comp_def, List.map_const', List.sum_replicate, Nat.mul_comm]

/-- **The honest script's levels** from states with the same folds and stack tables of one size (the same weight
and stack tables with `eqv`). -/
theorem ss_levelsA (μ : ℕ) : ∀ (levels : List Whir.Level) (index : ℕ) (s₁ s₂ : WhirState) (W₁ W₂ g₁ g₂ : Array E),
    s₁.folds = s₂.folds → g₁.size = g₂.size → (eqv = true → W₁ = W₂ ∧ g₁ = g₂) →
    SS eqv (fun _ _ ↦ True) (levelsA μ index levels s₁ W₁ g₁) (levelsA μ index levels s₂ W₂ g₂)
  | [], _, _, _, _, _, _, _, _, _, _ => trivial
  | level :: rest, index, s₁, s₂, W₁, W₂, g₁, g₂, hs, hg, he => by
    have ih := ss_levelsA μ rest (index + 1)
    simp only [levelsA, Script.bind_eq]
    refine SS.bind (fun a b hab ↦ ?_) _ _ (ss_foldRoundsA eqv _ _ _ _ _ _ _ _ hs hg he)
    rcases a with ⟨sa, lfa, Wa, ga⟩
    rcases b with ⟨sb, lfb, Wb, gb⟩
    obtain ⟨hf, hl, hgs, hab⟩ := hab
    simp only at hf hl hgs hab
    subst hl
    rw [hf]
    cases rest with
    | nil =>
      dsimp only
      refine SS.bind (fun _ _ _ ↦ ?_) _ _ (ss_sendList eqv _ _ (by simp [hgs])
        fun h ↦ by rw [(hab h).2])
      refine SS.bind (R := fun x y : Array E × List (List E × (List E → E)) × List (Array E) ↦
        x.2.2 = y.2.2 ∧ (eqv = true → x.1 = y.1)) (fun m m' hm ↦ ?_) _ _
        ⟨rfl, fun h ↦ (hab h).2⟩
      rcases m with ⟨ra, pa, ta⟩
      rcases m' with ⟨rb, pb, tb⟩
      obtain ⟨ht, hr⟩ := hm
      simp only at ht hr
      subst ht
      dsimp only
      refine SS.bind (R := fun _ _ ↦ True) (fun _ _ _ ↦ ?_) _ _ trivial
      refine SS.bind (fun q q' hq ↦ ?_) _ _ (ss_sampleQueriesS eqv _ _ _)
      subst hq
      refine SS.bind (fun l l' hl ↦ ?_) _ _ (ss_sampleE eqv)
      subst hl
      refine SS.bind (R := fun _ _ ↦ True) (fun _ _ _ ↦ ?_) _ _ (fun _ _ ↦ trivial)
      refine SS.bind (fun _ _ _ ↦ ?_) _ _ (ss_roundA eqv _ _ _ _ _ _ fun h ↦ ⟨rfl, (hab h).2⟩)
      exact ss_tailRoundsA eqv _ _ _ _ _ _ _ fun h ↦ ⟨by rw [(hab h).1], hr h⟩
    | cons next rest' =>
      dsimp only
      refine SS.bind (R := fun _ _ ↦ True) (fun _ _ _ ↦ ?_) _ _
        ⟨fun i ↦ by rw [length_levelWordFast, length_levelWordFast], fun h ↦ by rw [(hab h).2], trivial⟩
      refine SS.bind (fun o o' ho ↦ ?_) _ _ (ss_sampleN eqv _)
      subst ho
      refine SS.bind (R := fun _ _ ↦ True) (fun _ _ _ ↦ ?_) _ _ ⟨fun h ↦ by rw [(hab h).2], trivial⟩
      refine SS.bind (fun _ _ _ ↦ ?_) _ _ (ss_roundA eqv _ _ _ _ _ _ fun h ↦ ⟨rfl, (hab h).2⟩)
      refine SS.bind (R := fun x y : Array E × List (List E × (List E → E)) × List (Array E) ↦
        x.2.2 = y.2.2 ∧ (eqv = true → x.1 = y.1)) (fun m m' hm ↦ ?_) _ _ ⟨rfl, fun _ ↦ rfl⟩
      rcases m with ⟨ra, pa, ta⟩
      rcases m' with ⟨rb, pb, tb⟩
      obtain ⟨ht, -⟩ := hm
      simp only at ht
      subst ht
      dsimp only
      refine SS.bind (R := fun _ _ ↦ True) (fun _ _ _ ↦ ?_) _ _ trivial
      refine SS.bind (fun q q' hq ↦ ?_) _ _ (ss_sampleQueriesS eqv _ _ _)
      subst hq
      refine SS.bind (fun l l' hl ↦ ?_) _ _ (ss_sampleE eqv)
      subst hl
      refine SS.bind (R := fun _ _ ↦ True) (fun _ _ _ ↦ ?_) _ _ (fun _ _ ↦ trivial)
      refine SS.bind (fun _ _ _ ↦ ?_) _ _ (ss_roundA eqv _ _ _ _ _ _ fun h ↦ ⟨rfl, (hab h).2⟩)
      exact ih _ _ _ _ _ _ (by rw [glue_folds, glue_folds, hf]) hgs fun h ↦ ⟨by rw [(hab h).1], (hab h).2⟩

/-- **(H2) The honest scripts of two tables are of one shape** (at any out-of-domain points, commitments and
claims): the stack tables have `2^n` entries, the committed words' rows `3 · 2^k` words. -/
theorem ss_pcsOpeningScript (n : ℕ) (a₁ a₂ : Array K) (z₁ z₂ : List E) (c₁ c₂ : PcsQuotient.Commitment)
    (claim₁ claim₂ : PcsQuotient.Claim) :
    SS false (fun _ _ ↦ True) (PcsQuotient.pcsOpeningScript n a₁ z₁ c₁ claim₁)
      (PcsQuotient.pcsOpeningScript n a₂ z₂ c₂ claim₂) := by
  simp only [PcsQuotient.pcsOpeningScript, Script.bind_eq]
  refine SS.bind (fun l l' hl ↦ ?_) _ _ (ss_sampleE false)
  subst hl
  split
  · exact trivial
  · refine SS.bind (fun _ _ _ ↦ ?_) _ _ (ss_roundA false _ _ _ _ _ _ fun h ↦ absurd h (by decide))
    exact ss_levelsA false n _ _ _ _ _ _ _ _ rfl (by simp [stackTableA]) fun h ↦ absurd h (by decide)

end Script

/-! ## Level 0's rows reach no call (H3) -/

section Q0

/-- **A program and a script in lockstep** (every read meets a send, every challenge a challenge, …; no opening of
commitment `0`), results related by `Rel`. -/
def LS {γ α : Type} (Rel : γ → α → Prop) : Prog γ → Script α → Prop
  | .ret a, .ret b => Rel a b
  | .fail, _ => True
  | .read k, .send x S => LS Rel (k x) S
  | .sample k, .sample S => ∀ c, LS Rel (k c) (S c)
  | .grind _ k, .grind S => LS Rel k S
  | .commit _ _ k, .commit _ S => LS Rel k S
  | .query i _ k, .query S => i ≠ 0 ∧ ∀ r, LS Rel (k r) (S r)
  | _, _ => False

variable {α β γ δ : Type}

theorem LS.bind {Rel : γ → α → Prop} {Rel' : δ → β → Prop} {f : γ → Prog δ} {g : α → Script β}
    (hf : ∀ a b, Rel a b → LS Rel' (f a) (g b)) (P : Prog γ) :
    ∀ S : Script α, LS Rel P S → LS Rel' (P.bind f) (S.bind g) := by
  induction P with
  | ret a => intro S h; cases S <;> simp only [LS] at h; exact hf _ _ h
  | fail => intro S _; exact trivial
  | read k ih =>
    intro S h; cases S <;> simp only [LS] at h
    simp only [Prog.bind, Script.bind, LS]
    exact ih _ _ h
  | sample k ih =>
    intro S h; cases S <;> simp only [LS] at h
    simp only [Prog.bind, Script.bind, LS]
    exact fun c ↦ ih c _ (h c)
  | grind b k ih =>
    intro S h; cases S <;> simp only [LS] at h
    simp only [Prog.bind, Script.bind, LS]
    exact ih _ h
  | commit ht w k ih =>
    intro S h; cases S <;> simp only [LS] at h
    simp only [Prog.bind, Script.bind, LS]
    exact ih _ h
  | query i ps k ih =>
    intro S h; cases S <;> simp only [LS] at h
    simp only [Prog.bind, Script.bind, LS]
    exact ⟨h.1, fun r ↦ ih r _ (h.2 r)⟩

/-- **`Q0Ok` along a lockstep prefix.** -/
theorem q0Ok_bind_of_LS {Rel : γ → α → Prop} {f : γ → Prog δ} {g : α → Script β}
    (hf : ∀ a b, Rel a b → Q0Ok (f a) (some (g b))) (P : Prog γ) :
    ∀ S : Script α, LS Rel P S → Q0Ok (P.bind f) (some (S.bind g)) := by
  induction P with
  | ret a => intro S h; cases S <;> simp only [LS] at h; exact hf _ _ h
  | fail => intro S _; exact trivial
  | read k ih =>
    intro S h; cases S <;> simp only [LS] at h
    exact ih _ _ h
  | sample k ih =>
    intro S h; cases S <;> simp only [LS] at h
    exact fun c ↦ ih c _ (h c)
  | grind b k ih =>
    intro S h; cases S <;> simp only [LS] at h
    exact ih _ h
  | commit ht w k ih =>
    intro S h; cases S <;> simp only [LS] at h
    exact ih _ h
  | query i ps k ih =>
    intro S h; cases S <;> simp only [LS] at h
    exact ⟨fun h0 ↦ absurd h0 h.1, fun _ r ↦ ih r _ (h.2 r)⟩

theorem LSmono {Rel Rel' : γ → α → Prop} {P : Prog γ} {S : Script α} (h : LS Rel P S)
    (hR : ∀ a b, Rel a b → Rel' a b) : LS Rel' P S := by
  have := LS.bind (f := Prog.ret) (g := Script.ret) (Rel' := Rel') (fun a b hab ↦ hR a b hab) P S h
  rwa [Prog.bind_ret, Script.bind_ret] at this

theorem ls_sample : LS Eq Prog.sampleChallenge Script.sampleE := fun _ ↦ rfl

theorem ls_sumcheck_roundA (t c : E) (W g : Array E) :
    LS (fun _ _ ↦ True) (sumcheckRoundPoly 3 t none) (roundA c W g) := by
  simp only [sumcheckRoundPoly, roundA, Prog.bind_eq, Script.bind_eq, Prog.readScalar, Prog.readScalars,
    Script.sendE, Script.sendList, Prog.bind, Script.bind, LS]
  exact trivial

theorem ls_foldRounds : ∀ (j : ℕ) (sT : WhirStateT) (s : WhirState) (lf : List E) (W g : Array E) (m : ℕ),
    sT.folds = s.folds → g.size = 2 ^ m → j ≤ m →
    LS (fun x y ↦ x.1.folds = y.1.folds ∧ x.2 = y.2.1 ∧ y.2.2.2.size = 2 ^ (m - j) ∧
        y.1.folds.length = s.folds.length + j)
      (foldRoundsT j sT lf) (foldRoundsA j s lf W g)
  | 0, _, _, _, _, _, m, hs, hg, _ => ⟨hs, rfl, by simpa using hg, rfl⟩
  | j + 1, sT, s, lf, W, g, m, hs, hg, hj => by
    simp only [foldRoundsT, foldRoundsA, Prog.bind_eq, Script.bind_eq]
    refine LS.bind (fun c c' hc ↦ ?_) _ _ ls_sample
    subst hc
    refine LS.bind (fun q₁ q₂ _ ↦ ?_) _ _ (ls_sumcheck_roundA _ _ _ _)
    rw [show m - (j + 1) = m - 1 - j by omega]
    have h := ls_foldRounds j { target := polyEval sT.quad c, quad := q₁, folds := sT.folds ++ [c], glued := sT.glued }
      { quad := q₂, folds := s.folds ++ [c], glued := s.glued } (lf ++ [c]) (foldPairsW c W) (foldPairsW c g)
      (m - 1) (by simp [hs]) ?_ (by omega)
    · refine LSmono h fun x y hxy ↦ ⟨hxy.1, hxy.2.1, hxy.2.2.1, by rw [hxy.2.2.2]; simp; omega⟩
    · rw [size_foldPairsW, hg]
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp [Nat.pow_succ]

theorem ls_readScalars_sendList : ∀ l : List E,
    LS (fun _ _ ↦ True) (Prog.readScalars l.length) (Script.sendList l)
  | [] => trivial
  | x :: l => by
    simp only [List.length_cons, Prog.readScalars, Prog.bind_eq, Prog.readScalar, Script.sendList, Prog.bind, LS]
    rw [← Script.bind_ret (Script.sendList l)]
    refine LS.bind (fun _ _ _ ↦ ?_) _ _ (ls_readScalars_sendList l)
    exact trivial

theorem ls_sampleChallenges_sampleN : ∀ j, LS Eq (Prog.sampleChallenges j) (Script.sampleN j)
  | 0 => rfl
  | j + 1 => by
    simp only [Prog.sampleChallenges, Script.sampleN, Prog.bind_eq, Script.bind_eq]
    refine LS.bind (fun a b hab ↦ ?_) _ _ ls_sample
    subst hab
    refine LS.bind (fun c d hcd ↦ ?_) _ _ (ls_sampleChallenges_sampleN j)
    subst hcd
    rfl

theorem ls_sampleQueries (depth : ℕ) :
    ∀ fuel rem, LS Eq (sampleQueriesAux depth fuel rem) (sampleQueriesS depth fuel rem)
  | 0, _ => rfl
  | fuel + 1, rem => by
    simp only [sampleQueriesAux, sampleQueriesS]
    split
    · rfl
    · simp only [Prog.bind_eq, Script.bind_eq]
      refine LS.bind (fun a b hab ↦ ?_) _ _ ls_sample
      subst hab
      refine LS.bind (fun c d hcd ↦ ?_) _ _ (ls_sampleQueries depth fuel _)
      subst hcd
      rfl

theorem q0Ok_whirLevels0 (n laneFolds : ℕ) (B : List E → E) (level : Whir.Level) (rest : List Whir.Level)
    (sT : WhirStateT) (s : WhirState) (W g : Array E) (hs : sT.folds = s.folds)
    (hg : g.size = 2 ^ (n - s.folds.length)) (hle : s.folds.length + level.fold ≤ n) :
    Q0Ok (whirLevelsT n laneFolds B 0 (level :: rest) sT) (some (levelsA n 0 (level :: rest) s W g)) := by
  simp only [whirLevelsT, levelsA, Prog.bind_eq, Script.bind_eq]
  refine q0Ok_bind_of_LS (fun a b hab ↦ ?_) _ _
    (ls_foldRounds level.fold sT s [] W g (n - s.folds.length) hs hg (by omega))
  rcases a with ⟨sa, lfa⟩
  rcases b with ⟨sb, lfb, Wb, gb⟩
  obtain ⟨hf, hl, hsz, hlen⟩ := hab
  simp only at hf hl hsz hlen
  subst hl
  rw [hf]
  cases rest with
  | nil =>
    dsimp only
    have hN : 2 ^ (n - sb.folds.length) = gb.toList.length := by
      rw [Array.length_toList, hsz, hlen]
      congr 1
      omega
    rw [hN]
    refine q0Ok_bind_of_LS (fun _ _ _ ↦ ?_) _ _ (ls_readScalars_sendList _)
    refine q0Ok_bind_of_LS (Rel := fun _ _ ↦ True) (fun _ _ _ ↦ ?_) _ _ trivial
    refine q0Ok_bind_of_LS (Rel := fun _ _ ↦ True) (fun _ _ _ ↦ ?_) _ _ trivial
    refine q0Ok_bind_of_LS (fun q q' hq ↦ ?_) _ _ (ls_sampleQueries _ _ _)
    subst hq
    refine q0Ok_bind_of_LS (fun l l' hl ↦ ?_) _ _ ls_sample
    subst hl
    refine ⟨fun _ r₁ r₂ ↦ ⟨?_, ?_⟩, fun h ↦ absurd rfl h⟩
    · dsimp only [Prog.bind]
      refine TS.bind_of_PS (fun _ _ _ ↦ ?_) _ _ (ps_sumcheckRoundPoly _ _ _)
      refine TS.bind_of_PS (fun _ _ _ ↦ ?_) _ _ (ps_tailRoundsT _ _ _ _ _)
      exact TS.require _ _
    · dsimp only [Script.afterQuery, Script.bind, SSo]
      refine SS.bind (R := fun _ _ ↦ True) (fun _ _ _ ↦ ?_) _ _ trivial
      refine SS.bind (fun _ _ _ ↦ ?_) _ _ (ss_roundA true _ _ _ _ _ _ fun _ ↦ ⟨rfl, rfl⟩)
      exact ss_tailRoundsA true _ _ _ _ _ _ _ fun _ ↦ ⟨rfl, rfl⟩
  | cons next rest' =>
    dsimp only
    refine q0Ok_bind_of_LS (Rel := fun _ _ ↦ True) (fun _ _ _ ↦ ?_) _ _ trivial
    refine q0Ok_bind_of_LS (fun o o' ho ↦ ?_) _ _ (ls_sampleChallenges_sampleN _)
    subst ho
    refine q0Ok_bind_of_LS (Rel := fun _ _ ↦ True) (fun _ _ _ ↦ ?_) _ _ trivial
    refine q0Ok_bind_of_LS (fun _ _ _ ↦ ?_) _ _ (ls_sumcheck_roundA _ _ _ _)
    refine q0Ok_bind_of_LS (Rel := fun _ _ ↦ True) (fun _ _ _ ↦ ?_) _ _ trivial
    refine q0Ok_bind_of_LS (Rel := fun _ _ ↦ True) (fun _ _ _ ↦ ?_) _ _ trivial
    refine q0Ok_bind_of_LS (fun q q' hq ↦ ?_) _ _ (ls_sampleQueries _ _ _)
    subst hq
    refine q0Ok_bind_of_LS (fun l l' hl ↦ ?_) _ _ ls_sample
    subst hl
    refine ⟨fun _ r₁ r₂ ↦ ⟨?_, ?_⟩, fun h ↦ absurd rfl h⟩
    · dsimp only [Prog.bind]
      refine TS.bind_of_PS (fun _ _ _ ↦ ?_) _ _ (ps_sumcheckRoundPoly _ _ _)
      exact ts_whirLevelsT _ _ _ _ _ _ _ _ (by rw [glueT_folds, glueT_folds])
    · dsimp only [Script.afterQuery, Script.bind, SSo]
      refine SS.bind (R := fun _ _ ↦ True) (fun _ _ _ ↦ ?_) _ _ trivial
      refine SS.bind (fun _ _ _ ↦ ?_) _ _ (ss_roundA true _ _ _ _ _ _ fun _ ↦ ⟨rfl, rfl⟩)
      exact ss_levelsA true _ _ _ _ _ _ _ _ _ (by rw [glue_folds, glue_folds]) rfl fun _ ↦ ⟨rfl, rfl⟩

/-- **(H3) Level 0's rows reach no call**: the opening's verifier program (any claims) run with the honest script
(any table, point, commitment and claim). -/
theorem q0Ok_pcsOpening (n : ℕ) (cl : List StackClaim) (a : Array K) (z : List E) (c : PcsQuotient.Commitment)
    (claim : PcsQuotient.Claim) :
    Q0Ok (verifyStackedOpening n PcsQuotient.logInvRate cl) (some (PcsQuotient.pcsOpeningScript n a z c claim)) := by
  simp only [verifyStackedOpening, PcsQuotient.pcsOpeningScript, Prog.bind_eq, Script.bind_eq]
  refine q0Ok_bind_of_LS (fun l l' hl ↦ ?_) _ _ ls_sample
  subst hl
  rw [verifyWhir_eq_target]
  simp only [verifyWhirT, Prog.bind_eq]
  cases h : Whir.ladder n PcsQuotient.logInvRate with
  | none => exact trivial
  | some config =>
    dsimp only [Verifier.liftOption, Prog.bind]
    refine q0Ok_bind_of_LS (fun _ _ _ ↦ ?_) _ _ (ls_sumcheck_roundA _ _ _ _)
    cases config with
    | nil => exact trivial
    | cons level rest =>
      have hsum := WhirTarget.ladder_sum_lt h
      simp only [List.map_cons, List.sum_cons] at hsum
      exact q0Ok_whirLevels0 n _ _ level rest _ _ _ _ rfl (by simp [stackTableA]) (by simp; omega)

end Q0

/-- info: 'WhirView.ts_verifyStackedOpening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ts_verifyStackedOpening

/-- info: 'WhirView.ss_pcsOpeningScript' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ss_pcsOpeningScript

/-- info: 'WhirView.q0Ok_pcsOpening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms q0Ok_pcsOpening

end WhirView
