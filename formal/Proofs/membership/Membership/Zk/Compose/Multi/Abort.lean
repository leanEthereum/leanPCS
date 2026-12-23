-- New here: hybW1's prover refuses rarely at a cut of the deployed prover's hybrid, from the one-proof chain.
module

public import Membership.Zk.Compose.Multi.Transfer

/-!
# Several proofs: the refusals are rare

`AbortBound` (`Transfer.lean`): at the cut of `D` at request `j` (`cutR`), `hybW1`'s prover refuses (`W` or `T`
refused at every attempt) rarely. The cut is written in any monad (`cutWith`), so that it moves from the
random-permutation model to the transfer's oracles (`toOracleComp_cutR`) and to an environment's (`embedZ_cutZ`); the
refusal game moves by `transferZ`, and there the refusal is at most as likely as `hybW1`'s prover's refusal after the
cut as a first phase (`proverRun`), which `abort_le` bounds by the one-proof chain.

* **`abortBound_of_end`**: `AbortBound` from `EndClose` and the provers' calls.
-/

@[expose] public section

set_option linter.unusedSectionVars false
-- The layout is an instance of leanPCS's development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace Membership.Zk.Compose.Multi

open OracleComp OracleSpec LeanVM LeanVM.Parameters LeanVM.Semantics LeanPcs.Zk.Masked Spec.Membership
open Security.Membership (MultiQuery MultiDistinguisher)
open Membership.Zk.W (wZkLayout)
open scoped ENNReal

attribute [local instance] wZkLayout

/-! ## The cut in any monad -/

section With

variable {m : Type → Type} [Monad m] (ask : (q : Rpm.Query) → m q.Answer)
  (masked : Statement → Witness → m (Option Proof))

open Classical in
/-- **`cutR` in any monad**: the queries of the model by `ask`, the requests before the cut by `masked`. -/
noncomputable def cutWith (j : Nat) : MultiDistinguisher → Nat → m CutR
  | .pure b, _ => pure (.inl b)
  | .query (.model q) k, n => ask q >>= fun r ↦ cutWith j (k r) n
  | .query (.prove statement witness) k, n =>
    if h : InScope statement witness then
      if n < j then masked statement witness >>= fun p ↦ cutWith j (k p) (n + 1)
      else pure (.inr ⟨(statement, witness, fun p ↦ (k p).interp Security.Membership.realAnswer), h⟩)
    else cutWith j (k none) n

theorem cutWith_natural {n' : Type → Type} [Monad n'] (φ : ∀ {α : Type}, m α → n' α)
    (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
    (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a)) (j : Nat) :
    ∀ (D : MultiDistinguisher) (n : Nat),
      φ (cutWith ask masked j D n) = cutWith (fun q ↦ φ (ask q)) (fun st w ↦ φ (masked st w)) j D n
  | .pure b, _ => hpure _
  | .query (.model q) k, n => by
    simp only [cutWith, hbind]
    exact bind_congr fun r ↦ cutWith_natural φ hpure hbind j (k r) n
  | .query (.prove statement witness) k, n => by
    classical
    by_cases h : InScope statement witness
    · by_cases hj : n < j
      · simp only [cutWith, h, hj, ↓reduceIte, ↓reduceDIte, hbind]
        exact bind_congr fun p ↦ cutWith_natural φ hpure hbind j (k p) (n + 1)
      · simp only [cutWith, h, hj, ↓reduceIte, ↓reduceDIte, hpure]
    · simp only [cutWith, h, ↓reduceDIte]
      exact cutWith_natural φ hpure hbind j (k none) n

end With

theorem cutR_eq (j : Nat) : ∀ (D : MultiDistinguisher) (n : Nat),
    cutR j D n = cutWith Rpm.Free.ask maskedNone j D n
  | .pure _, _ => rfl
  | .query (.model q) k, n => by
    simp only [cutR, cutWith]
    exact bind_congr fun r ↦ cutR_eq j (k r) n
  | .query (.prove statement witness) k, n => by
    classical
    by_cases h : InScope statement witness
    · by_cases hj : n < j
      · simp only [cutR, cutWith, h, hj, ↓reduceIte, ↓reduceDIte]
        exact bind_congr fun p ↦ cutR_eq j (k p) (n + 1)
      · simp only [cutR, cutWith, h, hj, ↓reduceIte, ↓reduceDIte]
    · simp only [cutR, cutWith, h, ↓reduceDIte]
      exact cutR_eq j (k none) n

/-! ## The refusal game in the three models -/

/-- `hybW1`'s prover in the transfer's oracles, a refusal read as no proof. -/
noncomputable def maskedNoneZ (statement : Statement) (witness : Witness) : OracleComp ZSpec (Option Proof) :=
  (fun o ↦ o.getD none) <$> maskedZ statement witness

/-- The prover's answer at a cut, in any monad with `hybW1`'s prover `prover`. -/
def withProver {m : Type → Type} [Monad m] (prover : Statement → Witness → m (Option (Option Proof))) (c : CutR) :
    m (CutR × Option (Option Proof)) :=
  match c with
  | .inl _ => pure (c, none)
  | .inr ⟨(statement, witness, _), _⟩ => (c, ·) <$> prover statement witness

/-- **The refusal game in the transfer's oracles.** -/
noncomputable def abortZ (j : Nat) (D : MultiDistinguisher) : OracleComp ZSpec Bool :=
  cutWith askZ maskedNoneZ j D 0 >>= withProver maskedZ >>= fun a ↦ pure (refusedR a)

theorem toOracleComp_ask (q : Rpm.Query) : Rpm.toOracleComp (Rpm.Free.ask q) = simulateQ toModel (askZ q) := by
  have h := toModel_liftZ (Rpm.Free.ask q)
  simp only [liftZ, Rpm.Free.ask, Rpm.Free.interp_query, Rpm.Free.interp_pure, bind_pure] at h
  exact h.symm

theorem toOracleComp_maskedNone (st : Statement) (w : Witness) :
    Rpm.toOracleComp (maskedNone st w) = simulateQ toModel (maskedNoneZ st w) := by
  simp only [maskedNone, maskedNoneZ, map_eq_bind_pure_comp, Rpm.toOracleComp_bind, simulateQ_bind,
    toOracleComp_maskedRpm, Function.comp_def, simulateQ_pure]
  rfl

theorem withProver_natural {m n' : Type → Type} [Monad m] [Monad n'] [LawfulMonad m] [LawfulMonad n']
    (φ : ∀ {α : Type}, m α → n' α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
    (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
    (prover : Statement → Witness → m (Option (Option Proof))) (c : CutR) :
    φ (withProver prover c) = withProver (fun st w ↦ φ (prover st w)) c := by
  rcases c with b | ⟨⟨st, w, d⟩, hs⟩
  · exact hpure _
  · simp only [withProver, map_eq_bind_pure_comp, hbind, Function.comp_def, hpure]

/-- **The refusal game of the model is the transfer's**, SHAKE256-320 the sponge. -/
theorem toOracleComp_abort (j : Nat) (D : MultiDistinguisher) :
    Rpm.toOracleComp (cutR j D 0 >>= withMasked >>= fun a ↦ pure (refusedR a)) =
      simulateQ toModel (abortZ j D) := by
  have hw : ∀ c, withMasked c = withProver maskedRpm c := fun c ↦ by rcases c with b | ⟨⟨st, w, d⟩, hs⟩ <;> rfl
  simp only [hw, abortZ, Rpm.toOracleComp_bind, simulateQ_bind, cutR_eq,
    cutWith_natural _ _ (fun x ↦ Rpm.toOracleComp x) (fun _ ↦ rfl) Rpm.toOracleComp_bind,
    cutWith_natural _ _ (fun x ↦ simulateQ toModel x) (fun _ ↦ simulateQ_pure _ _) (fun _ _ ↦ simulateQ_bind _ _ _),
    toOracleComp_ask, toOracleComp_maskedNone,
    withProver_natural (fun x ↦ Rpm.toOracleComp x) (fun _ ↦ rfl) Rpm.toOracleComp_bind,
    withProver_natural (fun x ↦ simulateQ toModel x) (fun _ ↦ simulateQ_pure _ _) (fun _ _ ↦ simulateQ_bind _ _ _),
    toOracleComp_maskedRpm]
  rfl

/-! ## The calls -/

/-- **A cut makes at most `Q + r · C` calls**, in any oracle computations whose queries of the model cost what they
cost the distinguisher and whose prover costs at most `C` a request in scope. -/
theorem cutWith_cost {ι : Type} {spec : OracleSpec.{0, 0} ι} (w : ι → Nat)
    (ask : (q : Rpm.Query) → OracleComp spec q.Answer) (masked : Statement → Witness → OracleComp spec (Option Proof))
    {C : Nat}
    (hask : ∀ (q : Rpm.Query) (f : q.Answer → OracleComp spec CutR) (B : Nat), Rpm.permutationCallCost q ≤ B →
      (∀ u, Common.QueryCostAtMost (f u) w (B - Rpm.permutationCallCost q)) →
      Common.QueryCostAtMost (ask q >>= f) w B)
    (hm : ∀ st wt, InScope st wt → Common.QueryCostAtMost (masked st wt) w C) (j : Nat) :
    ∀ (D : MultiDistinguisher) (n Q r : Nat), D.QueryCostAtMost MultiQuery.callCost Q →
      D.QueryCostAtMost MultiQuery.proofCost r → Common.QueryCostAtMost (cutWith ask masked j D n) w (Q + r * C)
  | .pure _, _, _, _, _, _ => trivial
  | .query (.model q) k, n, Q, r, hc, hp => by
    have hq : Rpm.permutationCallCost q ≤ Q := hc.1
    simp only [cutWith]
    refine hask q _ _ (by omega) fun u ↦ (cutWith_cost w ask masked hask hm j (k u) n _ _ (hc.2 u) (hp.2 u)).mono ?_
    simp only [MultiQuery.callCost, MultiQuery.proofCost, Nat.sub_zero]
    omega
  | .query (.prove statement witness) k, n, Q, r, hc, hp => by
    classical
    have h1 : 1 ≤ r := hp.1
    have hle : (r - 1) * C ≤ r * C := Nat.mul_le_mul_right C (Nat.sub_le r 1)
    by_cases h : InScope statement witness
    · by_cases hj : n < j
      · simp only [cutWith, h, hj, ↓reduceIte, ↓reduceDIte]
        have hk : ∀ p, Common.QueryCostAtMost (cutWith ask masked j (k p) (n + 1)) w (Q + (r - 1) * C) :=
          fun p ↦ by
            simpa [MultiQuery.callCost, MultiQuery.proofCost] using
              cutWith_cost w ask masked hask hm j (k p) (n + 1) _ _ (hc.2 p) (hp.2 p)
        exact ((hm _ _ h).bind hk).mono (le_of_eq (by rw [← split_mul h1]; omega))
      · simp only [cutWith, h, hj, ↓reduceIte, ↓reduceDIte]
        trivial
    · simp only [cutWith, h, ↓reduceDIte]
      refine (cutWith_cost w ask masked hask hm j (k none) n _ _ (hc.2 none) (hp.2 none)).mono ?_
      simp only [MultiQuery.callCost, MultiQuery.proofCost]
      omega

/-- A query of the model in the transfer's oracles costs what it costs the distinguisher. -/
theorem askZ_bind_cost {β : Type} (q : Rpm.Query) (f : q.Answer → OracleComp ZSpec β) (B : Nat)
    (hq : Rpm.permutationCallCost q ≤ B)
    (hf : ∀ u, Common.QueryCostAtMost (f u) zCost (B - Rpm.permutationCallCost q)) :
    Common.QueryCostAtMost (askZ q >>= f) zCost B := by
  rcases q with n | x | y <;>
  · simp only [askZ]
    rw [Common.isWeightBound_query_bind_iff]
    exact ⟨hq, hf⟩

/-! ## The refusal in the random-oracle model -/

/-- The first phase of a cut: its request's statement and witness (the default pair if `D` stopped first), and the
constant decision `true`. -/
def goodOfCut (c : CutR) : GoodStart :=
  match c with
  | .inl _ => ⟨(default, default, fun _ ↦ pure true), Or.inr ⟨true, fun _ ↦ rfl⟩⟩
  | .inr ⟨(statement, witness, _), _⟩ => ⟨(statement, witness, fun _ ↦ pure true), Or.inr ⟨true, fun _ ↦ rfl⟩⟩

theorem goodOfCut_bounded (c : CutR) : (goodOfCut c).1.1.resolvedClaim.bytes.length ≤ 2 ^ 80 := by
  rcases c with b | ⟨⟨st, w, d⟩, hs⟩
  · show (default : Statement).resolvedClaim.bytes.length ≤ 2 ^ 80
    decide
  · exact claimBounded _ _ hs.1 hs.2

theorem embedZ_maskedNoneZ (st : Statement) (w : Witness) : embedZ (maskedNoneZ st w) = embedE (maskedE st w) := by
  rw [maskedNoneZ, maskedE, embedE_map, maskedA, embedE_maskedProverWith, map_eq_bind_pure_comp, embedZ_bind,
    embedZ_maskedZ, map_eq_bind_pure_comp]
  simp only [Function.comp_apply, embedZ_pure]
  rfl

/-- Two continuations, the first `false` or the second: at most as likely, in the game. -/
theorem runRom_bind_mono {α : Type} (X : OracleComp LSpec α) (f g : α → OracleComp LSpec Bool)
    (h : ∀ a, f a = pure false ∨ f a = g a) :
    Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (X >>= f))}[b = true] ≤
      Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (X >>= g))}[b = true] := by
  rw [runRom_eq_runR, runRom_eq_runR, prEvent_map, prEvent_map, runR_bind, runR_bind, prEvent_bind_eq_tsum,
    prEvent_bind_eq_tsum]
  refine tsum_le_tsum fun z ↦ ?_
  gcongr
  rcases h z.1.1 with e | e
  · rw [e, runR_pure]
    simp
  · rw [e]

/-- **The refusal at a cut, in the game, is at most `hybW1`'s prover's refusal after the cut as a first phase.** -/
theorem abortZ_le (j : Nat) (D : MultiDistinguisher) :
    Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (embedZ (abortZ j D)))}[b = true] ≤
      Pr{let a ← runRom (simulateQ (lazyImpl plainBase)
        (proverRun (goodOfCut <$> cutWith askEnv maskedE j D 0)))}[¬ a.2.isSome = true] := by
  have e1 : embedZ (cutWith askZ maskedNoneZ j D 0) = embedE (cutWith askEnv maskedE j D 0) := by
    rw [cutWith_natural _ _ (fun x ↦ embedZ x) embedZ_pure embedZ_bind,
      cutWith_natural _ _ (fun x ↦ embedE x) embedE_pure embedE_bind]
    simp only [embedZ_askZ, embedE_askEnv, embedZ_maskedNoneZ]
  have e2 : (proverRun (goodOfCut <$> cutWith askEnv maskedE j D 0) >>= fun a ↦ pure (decide (¬ a.2.isSome = true))) =
      embedE (cutWith askEnv maskedE j D 0) >>= fun c ↦
        maskedProverWith lazyOps.hash lazyOps.perm lazyOps.lift (goodOfCut c).1.1 (goodOfCut c).1.2.1 >>=
          fun o ↦ pure (decide (¬ o.isSome = true)) := by
    simp only [proverRun, embedE_map, bind_map_left, bind_assoc, pure_bind, maskedA, embedE_maskedProverWith]
  have hev : Pr{let a ← runRom (simulateQ (lazyImpl plainBase)
        (proverRun (goodOfCut <$> cutWith askEnv maskedE j D 0)))}[¬ a.2.isSome = true] =
      Pr{let b ← runRom (simulateQ (lazyImpl plainBase)
        (proverRun (goodOfCut <$> cutWith askEnv maskedE j D 0) >>= fun a ↦
          pure (decide (¬ a.2.isSome = true))))}[b = true] := by
    rw [runRom_eq_runR, runRom_eq_runR, prEvent_map, prEvent_map, runR_bind, prEvent_bind_eq_tsum,
      prEvent_eq_tsum_ite (runR _ _ _)]
    refine tsum_congr fun z ↦ ?_
    rw [runR_pure]
    by_cases hz : ¬ z.1.1.2.isSome = true <;> simp [hz]
  rw [hev, e2, abortZ, embedZ_bind, embedZ_bind, e1, bind_assoc]
  refine runRom_bind_mono _ _ _ fun c ↦ ?_
  rcases c with b | ⟨⟨st, w, d⟩, hs⟩
  · left
    simp [withProver, embedZ_pure, refusedR]
  · right
    simp only [withProver, map_eq_bind_pure_comp, embedZ_bind, embedZ_maskedZ, bind_assoc, Function.comp_apply,
      embedZ_pure, pure_bind, goodOfCut]
    refine bind_congr fun o ↦ ?_
    rcases o with _ | p <;> rfl

/-! ## The bound -/

set_option exponentiation.threshold 1100 in
/-- **The refusals are rare at every cut**, from the last step and the provers' calls: at most the one-proof chain's
error after the cut and the hash transfer's, `chainError (Q + k · C) + (Q + (k + 1) · Cz)² / 2^508`. -/
theorem abortBound_of_end {C Cz : Nat} (hend : EndClose) (hC : ProofCost maskedE C)
    (hz : ∀ st w, InScope st w → Common.QueryCostAtMost (maskedZ st w) zCost Cz) :
    AbortBound fun k Q ↦ chainError (Q + k * C) + ((Q + k * Cz + Cz : Nat) : Rat) ^ 2 / 2 ^ 508 := by
  intro D k Q j hc hp _
  set start := goodOfCut <$> cutWith askEnv maskedE j D 0
  have hcutE := cutWith_cost envCost askEnv maskedE (C := C) (fun q f B hq hf ↦ askEnv_bind_cost q f B hq hf)
    (fun st w h ↦ hC.honest st w h) j D 0 Q k hc hp
  have hN : StartBudget start (fun s ↦ s.1.2.2) (Q + k * C) := fun proof ↦ by
    simp only [start, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
    refine (Common.QueryCostAtMost.bind (b := 0) hcutE fun c ↦ ?_).mono ?_
    · rcases c with b | ⟨⟨st, w, d⟩, hs⟩ <;> exact Common.isWeightBound_pure _ _ 0
    · omega
  have hb : ∀ s ∈ support start, s.1.1.resolvedClaim.bytes.length ≤ 2 ^ 80 := by
    intro s hs
    simp only [start, support_map, Set.mem_image] at hs
    obtain ⟨c, -, rfl⟩ := hs
    exact goodOfCut_bounded c
  have hab := abort_le hend start (Q + k * C) hN hb
  have hcutZ := cutWith_cost zCost askZ maskedNoneZ (C := Cz) (fun q f B hq hf ↦ askZ_bind_cost q f B hq hf)
    (fun st w h ↦ Common.isWeightBound_map _ (hz st w h)) j D 0 Q k hc hp
  have hcost : Common.QueryCostAtMost (abortZ j D) zCost (Q + k * Cz + Cz) := by
    unfold abortZ
    have h2 := Common.QueryCostAtMost.bind (ob := withProver maskedZ) (b := Cz) hcutZ fun c ↦ by
      rcases c with b | ⟨⟨st, w, d⟩, hs⟩
      · exact (Common.isWeightBound_pure _ _ 0).mono (Nat.zero_le _)
      · exact Common.isWeightBound_map _ (hz st w hs)
    have h3 := Common.QueryCostAtMost.bind (ob := fun a ↦ (pure (refusedR a) : OracleComp ZSpec Bool)) (b := 0) h2
      fun a ↦ Common.isWeightBound_pure (refusedR a) zCost 0
    refine h3.mono ?_
    omega
  obtain ⟨t1, -⟩ := transferZ (abortZ j D) hcost
  have hle := abortZ_le j D
  have hm : ENNReal.ofReal (abortR (cutR j D 0) : ℝ) =
      Pr{let b ← Common.runWithRandomPermutation (simulateQ toModel (abortZ j D))}[b = true] := by
    rw [abortR, Rpm.Pr_run, toOracleComp_abort]
  have hT : ((Q + k * Cz + Cz : ℕ) ^ 2 : ℝ≥0∞) / 2 ^ 508 =
      ENNReal.ofReal (((((Q + k * Cz + Cz : Nat) : Rat) ^ 2 / 2 ^ 508 : Rat)) : ℝ) := by
    rw [Rpm.ofReal_ratCast_div_two_pow, Rpm.ofReal_ratCast_pow _ (by positivity), Rpm.ofReal_ratCast_natCast,
      div_eq_mul_inv, ENNReal.inv_pow]
  rw [← hm, hT] at t1
  have htot : ENNReal.ofReal (abortR (cutR j D 0) : ℝ) ≤
      ENNReal.ofReal ((chainError (Q + k * C) + ((Q + k * Cz + Cz : Nat) : Rat) ^ 2 / 2 ^ 508 : Rat) : ℝ) := by
    rw [← ofReal_add_rat (chainError_nonneg _) (by positivity)]
    calc _ ≤ _ := t1
      _ ≤ _ := by gcongr; exact hle.trans hab
  have h0 : (0 : Rat) ≤ chainError (Q + k * C) + ((Q + k * Cz + Cz : Nat) : Rat) ^ 2 / 2 ^ 508 :=
    add_nonneg (chainError_nonneg _) (by positivity)
  exact_mod_cast (ENNReal.ofReal_le_ofReal_iff (by exact_mod_cast h0)).1 htot

/--
info: 'Membership.Zk.Compose.Multi.abortBound_of_end' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms abortBound_of_end

end Membership.Zk.Compose.Multi

end
