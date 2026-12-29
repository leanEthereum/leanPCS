-- New here: the deployed prover's reported runs are rare, charged once each: `DeployedBad` from the flags' coupling.
module

public import Membership.Zk.Compose.Real.GapArith
public import Membership.Zk.Compose.Real.FlagGame
public import Membership.Zk.Compose.Real.Couple

/-!
# The deployed prover's reported runs, charged once each

At a permutation fixed from the start, a report of the deployed prover is its second report (`α ∈ alphaBad`, `t = 1`)
or raises a flag of the masked prover's own run (`UnifFlags`, proved in `Couple2.lean`). So, averaged over the
permutations, a report is within the second report's probability (`atBad_le`, a union over the calls) and the flags'
(`flGame … KFlags.any`), each flag's carried to the random-oracle model (`flGame_transfer`) and bounded there once
(`flag_w1_le`, `flag_t1_le`, `flag_sn_le`, `flag_ws_le`, `flag_ts_le`); the sum is `gapSum N ≤ gapError N`
(`GapArith.lean`).

* `atPerm_deployedF2`, `deployedF2_relTriple_unif`: the second reporting prover at a fixed permutation, on uniform
  tables;
* `deployedF2_flags`, `deployedGameF2_flags`: the flags' coupling, of the prover and of the game;
* `report_le`: a report within the second report and the flags, in the model;
* `flGame_any_le`: the flags' game within the five flags' games;
* **`deployedBad_of_unif`**: `DeployedBad` from `UnifFlags`, given `wiringCheck`.
-/

@[expose] public section

open Security

namespace Membership.Zk.Compose

open OracleComp OracleSpec OracleComp.ProgramLogic.Relational LeanPcs Spec.LeanPcs Security.LeanPcs Spec.Keccak
  Spec.Field Spec.LeanIsa LeanPcs.Field
open LeanPcs LeanPcs.Zk.Masked LeanPcs.Prover Spec.Membership
open LeanPcs.Zk (embedZ lazyImpl plainBase runRom)
open Spec.Prover (grindTries)
open scoped ENNReal

/-! ## The second reporting prover at a fixed permutation -/

section Natural

variable {m' n' : Type → Type} [Monad m'] [Monad n'] [LawfulMonad m'] [LawfulMonad n']
  (φ : ∀ {α : Type}, m' α → n' α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m' α) (f : α → m' β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (H : List UInt8 → m' Digest320) (π : KeccakState → m' KeccakState)

include hpure hbind

/-- **A monad morphism commutes with the second reporting prover** at the deployed tables' draws. -/
theorem proveCellsHF2_natural (draw : UInt64 → Nat → m' (List K)) (index : Index) (statement : Statement)
    (cells : Array K) :
    φ (proveCellsHFG2 H π draw (deployedWTbl draw index.vars) (deployedTTbl draw index.vars) index.vars index
        statement cells) =
      proveCellsHFG2 (fun x ↦ φ (H x)) (fun y ↦ φ (π y)) (fun s c ↦ φ (draw s c))
        (deployedWTbl (fun s c ↦ φ (draw s c)) index.vars) (deployedTTbl (fun s c ↦ φ (draw s c)) index.vars)
        index.vars index statement cells := by
  unfold proveCellsHFG2 tailHFG2 openingsHFG deployedWTbl deployedTTbl wMasksWith tMasksWith
  repeat' (first
    | exact hpure _
    | (refine bind_congr fun _ ↦ ?_)
    | (refine congrArg (Functor.map _) ?_)
    | split
    | (simp only [hbind, hpure, PcsUse.Honest.forIn_natural φ hpure hbind,
        LeanPcs.Prover.commitH_natural φ hpure hbind, Membership.Completeness.initWith_natural φ hpure hbind,
        Membership.Completeness.sampleWith_natural φ hpure hbind,
        Membership.Completeness.verifyWith_natural φ hpure hbind,
        LeanPcs.Prover.proveH_natural φ hpure hbind, oodBad_natural φ hpure hbind,
        openBad_natural φ hpure hbind, LeanPcs.Common.OverPermutation.map_natural φ hpure hbind]))

end Natural

/-- **At a fixed permutation, the second reporting prover** is `proveCellsHFG2` with its oracles functions. -/
theorem atPerm_deployedF2 (σ : Equiv.Perm KeccakState) (st : Statement) (w : Witness) :
    atPerm σ (deployedF2 st w) =
      proveCellsHFG2 (fun x ↦ pure (Spec.LeanPcs.shake256_320With (M := Id) (fun y ↦ σ y) x).run)
        (fun x ↦ pure (σ x)) (fun s c ↦ atPerm σ (Security.Membership.uniformDraw s c))
        (deployedWTbl (fun s c ↦ atPerm σ (Security.Membership.uniformDraw s c)) (deployedIndex ()).vars)
        (deployedTTbl (fun s c ↦ atPerm σ (Security.Membership.uniformDraw s c)) (deployedIndex ()).vars)
        (deployedIndex ()).vars (deployedIndex ()) st (cells (deployedIndex ()).circuit w) := by
  rw [deployedF2, proveCellsHF2_natural (fun x ↦ atPerm σ x) (fun a ↦ atPerm_pure σ a)
    (fun x f ↦ atPerm_bind σ x f), funext (atPerm_shake σ), funext (atPerm_queryPermutation σ)]

/-- **At a fixed permutation, the second reporting prover has the law of its form on uniform tables.** -/
theorem deployedF2_relTriple_unif (σ : Equiv.Perm KeccakState) (st : Statement) (w : Witness) :
    RelTriple (atPerm σ (deployedF2 st w))
      (proveCellsHFG2 (fun x ↦ pure (Spec.LeanPcs.shake256_320With (M := Id) (fun y ↦ σ y) x).run)
        (fun x ↦ pure (σ x)) (fun s c ↦ atPerm σ (Security.Membership.uniformDraw s c)) (unifWTbl σ) (unifTTbl σ)
        (deployedIndex ()).vars (deployedIndex ()) st (cells (deployedIndex ()).circuit w)) (EqRel _) := by
  rw [atPerm_deployedF2]
  refine relTriple_proveCellsHFG2 _ _ _ (fun d ↦ ?_) (fun d ↦ ?_) _ _ _ _
  · unfold deployedWTbl unifWTbl
    rw [wMasksWith_atPerm, ← atPerm_liftCoins_map]
    exact wTables_coupled σ d
  · unfold deployedTTbl unifTTbl
    rw [tMasksWith_atPerm, ← atPerm_liftCoins_map]
    exact tTables_coupled σ d

/-! ## The flags' coupling -/

/-- **The flags' coupling** (`Couple2.lean`'s `unifFlags_at`): at a fixed permutation, the second reporting prover on
uniform tables and the masked prover's flagged run are coupled so that a report is the second report or raises a
flag. -/
def UnifFlags : Prop :=
  ∀ (σ : Equiv.Perm KeccakState) (p : KeccakState → KeccakState) (index : Index)
    (_ : index.circuit.logRows = logRows)
    (_ : (⟨index.vars, Spec.Frame.logInvRate⟩ : Spec.LeanPcs.Shape).Valid) (st : Statement) (cells : Array K),
    RelTriple (proveCellsHFG2 (fun x ↦ pure (Spec.LeanPcs.shake256_320With (M := Id) p x).run) (fun x ↦ pure (p x))
        (fun s c ↦ atPerm σ (Security.Membership.uniformDraw s c)) (unifWTbl σ) (unifTTbl σ) wDataVars index st
        cells)
      (maskedFl (fun x ↦ pure (Spec.LeanPcs.shake256_320With (M := Id) p x).run) (fun x ↦ pure (p x))
        (fun c ↦ atPerm σ c) index st cells)
      fun pb fl ↦ pb.1.2 = true → fl.any = true ∨ pb.2 = true

/-- **The second reporting prover against the masked prover's flags**, at a fixed permutation. -/
theorem deployedF2_flags (hU : UnifFlags) (σ : Equiv.Perm KeccakState) (st : Statement) (w : Witness) :
    RelTriple (atPerm σ (deployedF2 st w)) (atPerm σ (maskedFlRpm st w))
      fun pb fl ↦ pb.1.2 = true → fl.any = true ∨ pb.2 = true := by
  refine relTriple_of_evalDistEq_left (evalDistEq_of_relTriple_eqRel (deployedF2_relTriple_unif σ st w)) ?_
  rw [atPerm_maskedFlRpm]
  have hv : (deployedIndex ()).vars = wDataVars := Completeness.deployedIndex_vars
  rw [hv]
  exact hU σ (fun y ↦ σ y) (deployedIndex ()) Completeness.logRows_circuit indexShapeD_valid st _

/-- **The game's coupling**: at a fixed permutation, the second reporting game and the flags' game, a report being
the second report or a flag. -/
theorem deployedGameF2_flags (hU : UnifFlags) {γ : Type} (pre : Rpm.Comp γ) (sel : γ → Option (Statement × Witness))
    (dec : γ → Option Proof → Rpm.Comp Bool) (σ : Equiv.Perm KeccakState) :
    RelTriple (atPerm σ (deployedGameF2 pre sel dec)) (atPerm σ (flGame pre sel KFlags.any))
      fun z b ↦ z.1.2 = true → b = true ∨ z.2 = true := by
  simp only [deployedGameF2, flGame, atPerm_bind]
  refine relTriple_bind (relTriple_refl _) fun c c' hcc ↦ ?_
  cases hcc
  rcases sel c with _ | ⟨st, w⟩
  · dsimp only
    rw [atPerm_pure, atPerm_pure]
    exact relTriple_pure_pure fun h ↦ by cases h
  · dsimp only
    rw [atPerm_bind, atPerm_map, map_eq_bind_pure_comp]
    refine relTriple_bind (deployedF2_flags hU σ st w) fun pb fl hpf ↦ ?_
    rw [atPerm_map, Function.comp_apply,
      show (pure (KFlags.any fl) : ProbComp Bool) = (fun _ : Unit ↦ KFlags.any fl) <$> pure () by simp]
    refine relTriple_map ?_
    exact relTriple_post_const fun _ _ h ↦ hpf h

/-! ## Averaged over the permutations -/

/-- **A report within the second report and the flags**, in the model. -/
theorem report_le (hU : UnifFlags) {γ : Type} (pre : Rpm.Comp γ) (sel : γ → Option (Statement × Witness))
    (dec : γ → Option Proof → Rpm.Comp Bool) :
    Rpm.Pr (Rpm.run (deployedGameF pre sel dec)) (fun z ↦ z.2 = true) ≤
      Rpm.Pr (Rpm.run (deployedGameF2 pre sel dec)) (fun z ↦ z.2 = true) +
        Rpm.Pr (Rpm.run (flGame pre sel KFlags.any)) (· = true) := by
  rw [← fst_deployedGameF2, PcsUse.Pr_run_map]
  set DF := deployedGameF2 pre sel dec
  set F := flGame pre sel KFlags.any
  have h1 : ∀ σ, Pr{let z ← atPerm σ DF}[z.1.2 = true] ≤
      Pr{let z ← atPerm σ DF}[z.2 = true] + Pr{let b ← atPerm σ F}[b = true] := fun σ ↦ by
    calc Pr{let z ← atPerm σ DF}[z.1.2 = true]
        ≤ Pr{let z ← atPerm σ DF}[z.2 = true ∨ (z.1.2 = true ∧ z.2 = false)] :=
          prEvent_mono _ _ _ fun z hz ↦ by
            rcases hc : z.2
            · exact Or.inr ⟨hz, rfl⟩
            · exact Or.inl rfl
      _ ≤ Pr{let z ← atPerm σ DF}[z.2 = true] + Pr{let z ← atPerm σ DF}[z.1.2 = true ∧ z.2 = false] :=
          prEvent_or_le _ _ _
      _ ≤ _ := by
          gcongr
          exact prEvent_le_of_relTriple (deployedGameF2_flags hU pre sel dec σ) fun z b h hz ↦ by
            rcases h hz.1 with h | h
            · exact h
            · rw [hz.2] at h; cases h
  have hD := Pr_run_eq_avg DF (fun z ↦ z.1.2 = true)
  have hS := Pr_run_eq_avg DF (fun z ↦ z.2 = true)
  have hF := Pr_run_eq_avg F (· = true)
  have hs0 := Rpm.Pr_nonneg (Rpm.run DF) (fun z ↦ z.2 = true)
  have hf0 := Rpm.Pr_nonneg (Rpm.run F) (· = true)
  have e1 : ENNReal.ofReal (Rpm.Pr (Rpm.run DF) (fun z ↦ z.1.2 = true) : ℝ) ≤
      ENNReal.ofReal ((Rpm.Pr (Rpm.run DF) (fun z ↦ z.2 = true) + Rpm.Pr (Rpm.run F) (· = true) : Rat) : ℝ) := by
    rw [← ofReal_add_rat hs0 hf0, hD, hS, hF]
    exact avg_le_add h1
  have r1 := (ENNReal.ofReal_le_ofReal_iff (by exact_mod_cast add_nonneg hs0 hf0)).1 e1
  exact_mod_cast r1

/-! ## The flags one by one -/

/-- The flagged run, or none for no pair. -/
noncomputable def flBase {γ : Type} (pre : Rpm.Comp γ) (sel : γ → Option (Statement × Witness)) :
    Rpm.Comp (Option KFlags) :=
  pre >>= fun c ↦ match sel c with
    | none => pure none
    | some (st, w) => some <$> maskedFlRpm st w

/-- A flag read from the flagged run. -/
def readFlag (i : KFlags → Bool) : Option KFlags → Bool
  | none => false
  | some f => i f

theorem flGame_eq_base {γ : Type} (pre : Rpm.Comp γ) (sel : γ → Option (Statement × Witness)) (i : KFlags → Bool) :
    flGame pre sel i = readFlag i <$> flBase pre sel := by
  simp only [flGame, flBase, map_bind]
  refine bind_congr fun c ↦ ?_
  rcases sel c with _ | ⟨st, w⟩
  · rfl
  · simp only [Functor.map_map]
    rfl

/-- **The flags' game within the five flags' games.** -/
theorem flGame_any_le {γ : Type} (pre : Rpm.Comp γ) (sel : γ → Option (Statement × Witness)) :
    Rpm.Pr (Rpm.run (flGame pre sel KFlags.any)) (· = true) ≤
      Rpm.Pr (Rpm.run (flGame pre sel KFlags.w1)) (· = true) +
        Rpm.Pr (Rpm.run (flGame pre sel KFlags.t1)) (· = true) +
        Rpm.Pr (Rpm.run (flGame pre sel KFlags.sn)) (· = true) +
        Rpm.Pr (Rpm.run (flGame pre sel KFlags.ws)) (· = true) +
        Rpm.Pr (Rpm.run (flGame pre sel KFlags.ts)) (· = true) := by
  simp only [flGame_eq_base, PcsUse.Pr_run_map]
  set G := flBase pre sel
  have hor : ∀ (a b : KFlags → Bool), Rpm.Pr (Rpm.run G) (fun o ↦ readFlag (fun f ↦ a f || b f) o = true) ≤
      Rpm.Pr (Rpm.run G) (fun o ↦ readFlag a o = true) + Rpm.Pr (Rpm.run G) (fun o ↦ readFlag b o = true) :=
    fun a b ↦ (PcsUse.Pr_run_mono G fun o h ↦ by
      rcases o with _ | f
      · cases h
      · simpa [readFlag] using h).trans (PcsUse.Pr_run_or_le _ _ _)
  have h4 := hor (fun f ↦ f.w1 || f.t1 || f.sn || f.ws) KFlags.ts
  have h3 := hor (fun f ↦ f.w1 || f.t1 || f.sn) KFlags.ws
  have h2 := hor (fun f ↦ f.w1 || f.t1) KFlags.sn
  have h1 := hor KFlags.w1 KFlags.t1
  have e : (fun o ↦ readFlag KFlags.any o = true) =
      fun o ↦ readFlag (fun f ↦ (f.w1 || f.t1 || f.sn || f.ws) || f.ts) o = true := rfl
  rw [e]
  linarith

/-! ## `DeployedBad` -/

/-- A resolved claim of a well-formed statement is `claimLen` bytes. -/
theorem resolvedClaim_length_wf {st : Statement} (h : st.wellFormed = true) :
    st.resolvedClaim.bytes.length = claimLen := by
  simp only [Statement.wellFormed, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hm, hk⟩, -⟩ := h
  simp [Statement.resolvedClaim, Spec.Frame.ResolvedClaim.bytes, hm, hk, claimLen, keyBytes, msgBytes]

/-- A first phase's budget before a continuation, any continuation. -/
theorem queryCostWithin_true {α : Type} {next : α → ℕ → Prop} :
    ∀ {c : Rpm.Comp α} {N : ℕ}, c.QueryCostWithin Rpm.permutationCallCost N next →
      c.QueryCostWithin Rpm.permutationCallCost N (fun _ _ ↦ True)
  | .pure _, _, _ => trivial
  | .query _ k, _, h => ⟨h.1, fun r ↦ queryCostWithin_true (c := k r) (h.2 r)⟩

/-- A first phase's budget before a continuation is its own. -/
theorem queryCostAtMost_of_within {α : Type} {next : α → ℕ → Prop} :
    ∀ {c : Rpm.Comp α} {N : ℕ}, c.QueryCostWithin Rpm.permutationCallCost N next →
      c.QueryCostAtMost Rpm.permutationCallCost N
  | .pure _, _, _ => trivial
  | .query _ k, _, h => ⟨h.1, fun r ↦ queryCostAtMost_of_within (c := k r) (h.2 r)⟩

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
/-- **The deployed prover's reported runs are rare**, charged once each, given the flags' coupling and `wiringCheck`. -/
theorem deployedBad_of_unif (hU : UnifFlags) (hW : Completeness.wiringCheck = true) : DeployedBad := by
  intro γ pre sel dec N hN hwf
  have hpre : pre.QueryCostAtMost Rpm.permutationCallCost N := queryCostAtMost_of_within hN
  have hT := queryCostWithin_true hN
  have h74 : ∀ c st w, sel c = some (st, w) → st.resolvedClaim.bytes.length ≤ claimLen := fun c st w h ↦
    (resolvedClaim_length_wf (hwf c st w h)).le
  have h80 : ∀ c st w, sel c = some (st, w) → st.resolvedClaim.bytes.length ≤ 2 ^ 80 := fun c st w h ↦
    (h74 c st w h).trans (by norm_num [claimLen, keyBytes, msgBytes])
  have hrep := report_le hU pre sel dec
  have hat := atBad_le hW pre sel dec N hN hwf
  have hany := flGame_any_le pre sel
  -- each flag's game, in the model, within its random-oracle bound and the transfer
  have tr : ∀ i, ENNReal.ofReal (Rpm.Pr (Rpm.run (flGame pre sel i)) (· = true)) ≤
      Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (embedZ (flGameZ pre sel i)))}[b = true] +
        ((N + 2 ^ 90 : ℕ) ^ 2 : ℝ≥0∞) / 2 ^ 508 := fun i ↦ (flGame_transfer pre sel i N hT h80).1
  have f1 := (tr KFlags.w1).trans (add_le_add_left (flag_w1_le sel hpre) _)
  have f2 := (tr KFlags.t1).trans (add_le_add_left (flag_t1_le hpre h74) _)
  have f3 := (tr KFlags.sn).trans (add_le_add_left (flag_sn_le hpre h74) _)
  have f4 := (tr KFlags.ws).trans (add_le_add_left (flag_ws_le hpre h74) _)
  have f5 := (tr KFlags.ts).trans (add_le_add_left (flag_ts_le hpre h74) _)
  have hsum := gapSum_le N
  -- in `ℝ≥0∞`
  have p0 := Rpm.Pr_nonneg (Rpm.run (deployedGameF2 pre sel dec)) (fun z ↦ z.2 = true)
  have pw := Rpm.Pr_nonneg (Rpm.run (flGame pre sel KFlags.w1)) (· = true)
  have pt := Rpm.Pr_nonneg (Rpm.run (flGame pre sel KFlags.t1)) (· = true)
  have ps := Rpm.Pr_nonneg (Rpm.run (flGame pre sel KFlags.sn)) (· = true)
  have pws := Rpm.Pr_nonneg (Rpm.run (flGame pre sel KFlags.ws)) (· = true)
  have pts := Rpm.Pr_nonneg (Rpm.run (flGame pre sel KFlags.ts)) (· = true)
  have key : ENNReal.ofReal ((Rpm.Pr (Rpm.run (deployedGameF pre sel dec)) (fun z ↦ z.2 = true) : Rat) : ℝ) ≤
      ENNReal.ofReal ((gapError N : Rat) : ℝ) := by
    refine le_trans ?_ hsum
    have hr : Rpm.Pr (Rpm.run (deployedGameF pre sel dec)) (fun z ↦ z.2 = true) ≤
        atError N + (Rpm.Pr (Rpm.run (flGame pre sel KFlags.w1)) (· = true) +
          Rpm.Pr (Rpm.run (flGame pre sel KFlags.t1)) (· = true) +
          Rpm.Pr (Rpm.run (flGame pre sel KFlags.sn)) (· = true) +
          Rpm.Pr (Rpm.run (flGame pre sel KFlags.ws)) (· = true) +
          Rpm.Pr (Rpm.run (flGame pre sel KFlags.ts)) (· = true)) := by linarith
    refine (ofReal_le_rat hr).trans ?_
    rw [← ofReal_add_rat (by unfold atError; positivity) (by positivity), ← ofReal_add_rat (by positivity) pts,
      ← ofReal_add_rat (by positivity) pws, ← ofReal_add_rat (by positivity) ps, ← ofReal_add_rat pw pt]
    unfold gapSum
    calc ENNReal.ofReal ((atError N : Rat) : ℝ) +
          (ENNReal.ofReal ((Rpm.Pr (Rpm.run (flGame pre sel KFlags.w1)) (· = true) : Rat) : ℝ) +
            ENNReal.ofReal ((Rpm.Pr (Rpm.run (flGame pre sel KFlags.t1)) (· = true) : Rat) : ℝ) +
            ENNReal.ofReal ((Rpm.Pr (Rpm.run (flGame pre sel KFlags.sn)) (· = true) : Rat) : ℝ) +
            ENNReal.ofReal ((Rpm.Pr (Rpm.run (flGame pre sel KFlags.ws)) (· = true) : Rat) : ℝ) +
            ENNReal.ofReal ((Rpm.Pr (Rpm.run (flGame pre sel KFlags.ts)) (· = true) : Rat) : ℝ))
        ≤ ENNReal.ofReal ((atError N : Rat) : ℝ) + (_ + _ + _ + _ + _) := add_le_add le_rfl
          (add_le_add (add_le_add (add_le_add (add_le_add f1 f2) f3) f4) f5)
      _ = _ := by ring
  have h := (ENNReal.ofReal_le_ofReal_iff (by exact_mod_cast gapError_nonneg N)).1 key
  exact_mod_cast h

end Membership.Zk.Compose

end
