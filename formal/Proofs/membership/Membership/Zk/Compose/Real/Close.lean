-- New here: membership's first zero-knowledge step, the real world to `hybW1`, from the deployed prover's step in the
-- random-permutation model and the transfer of leanPCS's hash.
module

public import Membership.Zk.Compose.Real.Masked
public import Membership.Completeness.Games

/-!
# The first step: the real world to `hybW1`

For a pre-proof distinguisher `pre` (`Security.Membership.ZeroKnowledgePre`):

| from | to | by |
| --- | --- | --- |
| `realWorldPre pre` | `deployedGame` (the deployed prover in the random-permutation model) | definition |
| `deployedGame` | `maskedGame` (`hybW1`'s masked prover, `maskedRpm`) | `DeployedClose`, within `gapError` |
| `maskedGame` | `maskedGameZ` (the transfer's oracles) in the random-permutation model | `toOracleComp_maskedGame` |
| that | `maskedGameZ` in the two-oracle random-oracle model | `transferZ`, within `(N + 2^90)²/2^508` |
| that | `hybW1With (startPre pre)` | `realGameE_envWWith` (a pair out of scope: both `false`) |

`DeployedClose` is stated generically, for any first phase `pre` of the random-permutation model, a choice `sel` of a
statement and witness (or none: `false`) and a decision `dec` on the proof, so that it applies to each proof of a
multi-proof game. **`realClosePre_of`**: `RealClosePre` from `DeployedClose` and the masked prover's calls
(`MaskedCost`).
-/

@[expose] public section

open Security

-- The layouts are instances of leanPCS's development, `[ZkLayout]`, with no parameter.

namespace Membership.Zk.Compose

open OracleComp OracleSpec OracleComp.ProgramLogic.Relational LeanPcs Spec.Field Spec.LeanIsa LeanPcs.Field
open LeanPcs LeanPcs.Zk.Masked Spec.Membership
open LeanPcs.Zk (ZSpec askZ embedZ embedZ_bind embedZ_pure lazyImpl liftZ liftZ_bind_cost liftZ_cost plainBase
    runRom toModel zCost)
open Membership.Zk.W (wZkLayout)
open Security.Membership (PreDistinguisher ZkChoice proofCalls)
open scoped ENNReal

/-! ## The games -/

section Games

variable {γ : Type} (pre : Rpm.Comp γ) (sel : γ → Option (Statement × Witness))
  (dec : γ → Option Proof → Rpm.Comp Bool)

/-- **The deployed prover after a first phase**, in the random-permutation model: the phase; for a chosen statement
and witness, the honest proof and the decision on it; `false` if none is chosen. -/
noncomputable def deployedGame : Rpm.Comp Bool :=
  pre >>= fun c ↦ match sel c with
    | none => pure false
    | some (st, w) => Security.Membership.honestProof st w >>= dec c

/-- **`hybW1`'s masked prover after a first phase**, in the random-permutation model (`maskedRpm`): `false` if a
masked commitment is refused at every attempt, otherwise the decision on its proof. -/
noncomputable def maskedGame : Rpm.Comp Bool :=
  pre >>= fun c ↦ match sel c with
    | none => pure false
    | some (st, w) => maskedRpm st w >>= orFalse (dec c)

/-- `maskedGame` in the transfer's oracles. -/
noncomputable def maskedGameZ : OracleComp ZSpec Bool :=
  liftZ pre >>= fun c ↦ match sel c with
    | none => pure false
    | some (st, w) => maskedZ st w >>= orFalse fun p ↦ liftZ (dec c p)

end Games

/-- **The error of the deployed prover's step**: its runs that differ from the masked prover's (a first attempt of
`W`'s or `T`'s commitment refused, an opening's point that does not hide the data, a fold challenge of level `0` in
`K`), each a challenge in a small set, at most `2^-122` a call. -/
def gapError (N : Nat) : Rat :=
  ((N : Rat) + Security.Membership.proofCalls) / 2 ^ 122 +
    ((N : Rat) + Security.Membership.proofCalls) ^ 2 / 2 ^ 198 + 1 / 2 ^ 126

/-- `gapError` is nonnegative. -/
theorem gapError_nonneg (N : Nat) : 0 ≤ gapError N := by unfold gapError; positivity

/-- **The deployed prover's step**, for any first phase of the random-permutation model: with at most `N` calls of
`π`, `π⁻¹` in the phase and the decision together, and well-formed statements, the deployed prover's game
and the masked prover's output `true` with probabilities within `gapError N`. -/
def DeployedClose : Prop :=
  ∀ {γ : Type} (pre : Rpm.Comp γ) (sel : γ → Option (Statement × Witness)) (dec : γ → Option Proof → Rpm.Comp Bool)
    (N : Nat),
    pre.QueryCostWithin Rpm.permutationCallCost N
        (fun c rest ↦ ∀ proof, (dec c proof).QueryCostAtMost Rpm.permutationCallCost rest) →
      (∀ c st w, sel c = some (st, w) → st.wellFormed = true) →
      Rpm.Pr (Rpm.run (deployedGame pre sel dec)) (· = true) -
          Rpm.Pr (Rpm.run (maskedGame pre sel dec)) (· = true) ≤ gapError N ∧
        Rpm.Pr (Rpm.run (maskedGame pre sel dec)) (· = true) -
          Rpm.Pr (Rpm.run (deployedGame pre sel dec)) (· = true) ≤ gapError N

/-- **The masked prover's calls**, in the transfer's oracles (a call of SHAKE256-320 by the blocks of its input): at
most `2^90`, for statements of at most `2^80` bytes. -/
def MaskedCost : Prop :=
  ∀ (st : Statement) (w : Witness), st.resolvedClaim.bytes.length ≤ 2 ^ 80 →
    Common.QueryCostAtMost (maskedZ st w) zCost (2 ^ 90)

/-! ## The model's game in the transfer's oracles -/

/-- A computation of the model, read in VCVio, is its lift to the transfer's oracles with SHAKE256-320 the sponge. -/
theorem toModel_liftZ {α : Type} (c : Rpm.Comp α) : simulateQ toModel (liftZ c) = Rpm.toOracleComp c := by
  rw [liftZ, Rpm.Free.map_interp askZ (m := OracleComp ZSpec) (n := OracleComp Common.RandomPermutationOracles)
    (fun x ↦ simulateQ toModel x) (fun _ ↦ simulateQ_pure _ _) (fun _ _ ↦ simulateQ_bind _ _ _), Rpm.toOracleComp]
  congr 1
  funext q
  rcases q with n | x | y <;> simp [askZ, toModel, Rpm.askOracle]

theorem toOracleComp_maskedGame {γ : Type} (pre : Rpm.Comp γ) (sel : γ → Option (Statement × Witness))
    (dec : γ → Option Proof → Rpm.Comp Bool) :
    Rpm.toOracleComp (maskedGame pre sel dec) = simulateQ toModel (maskedGameZ pre sel dec) := by
  simp only [maskedGame, maskedGameZ, Rpm.toOracleComp_bind, simulateQ_bind, toModel_liftZ]
  refine bind_congr fun c ↦ ?_
  rcases sel c with _ | ⟨st, w⟩
  · simp [Rpm.toOracleComp]
  · simp only [Rpm.toOracleComp_bind, simulateQ_bind, toOracleComp_maskedRpm]
    refine bind_congr fun r ↦ ?_
    rcases r with _ | p
    · simp [orFalse, Rpm.toOracleComp]
    · exact (toModel_liftZ _).symm

/-- The game in the transfer's oracles makes the phase's and the decision's calls and the masked prover's. -/
theorem maskedGameZ_cost (hc : MaskedCost) {γ : Type} (pre : Rpm.Comp γ) (sel : γ → Option (Statement × Witness))
    (dec : γ → Option Proof → Rpm.Comp Bool) (N : Nat)
    (hN : pre.QueryCostWithin Rpm.permutationCallCost N
      (fun c rest ↦ ∀ proof, (dec c proof).QueryCostAtMost Rpm.permutationCallCost rest))
    (hb : ∀ c st w, sel c = some (st, w) → st.resolvedClaim.bytes.length ≤ 2 ^ 80) :
    Common.QueryCostAtMost (maskedGameZ pre sel dec) zCost (N + 2 ^ 90) := by
  have _ : ZkLayout := wZkLayout
  refine liftZ_bind_cost pre N (2 ^ 90) _ hN _ fun c rest hrest ↦ ?_
  rcases h : sel c with _ | ⟨st, w⟩
  · exact Common.isWeightBound_pure _ _ _
  · refine LeanPcs.Zk.Calls.cost_bind (a := 2 ^ 90) (b := rest) (hc st w (hb c st w h)) (fun r ↦ ?_) (by omega)
    rcases r with _ | p
    · exact Common.isWeightBound_pure _ _ _
    · exact liftZ_cost _ _ (hrest p)

/-! ## The pre-proof phase -/

section Pre

variable (pre : PreDistinguisher)

open Classical in
/-- A choice's pair if it is in scope. -/
noncomputable def selOf (c : ZkChoice) : Option (Statement × Witness) :=
  if Relation c.statement c.witness ∧ Security.Membership.WellFormed c.statement then
    some (c.statement, c.witness)
  else none

theorem selOf_bounded (c : ZkChoice) (st : Statement) (w : Witness) (h : selOf c = some (st, w)) :
    st.resolvedClaim.bytes.length ≤ 2 ^ 80 := by
  classical
  unfold selOf at h
  split at h
  · rename_i hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact claimBounded _ _ hc.1 hc.2
  · exact absurd h (by simp)

/-- A choice's pair, if any, has a well-formed statement. -/
theorem selOf_wellFormed (c : ZkChoice) (st : Statement) (w : Witness) (h : selOf c = some (st, w)) :
    st.wellFormed = true := by
  classical
  unfold selOf at h
  split at h
  · rename_i hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact Completeness.wellFormed_of_valid (choice := ⟨c.statement, c.witness⟩) ⟨hc.1, hc.2⟩
  · exact absurd h (by simp)

/-- **The real world with a first phase is the deployed prover's game.** -/
theorem realWorldPre_eq :
    Security.Membership.realWorldPre pre = deployedGame pre selOf fun c ↦ c.distinguish := by
  classical
  unfold Security.Membership.realWorldPre deployedGame
  refine bind_congr fun c ↦ ?_
  by_cases h : Relation c.statement c.witness ∧ Security.Membership.WellFormed c.statement
  · simp only [selOf, h, and_self, ↓reduceIte]
  · rw [ite_eq_right h]
    simp only [selOf, ite_eq_right h]

/-- **In the game, `hybW1` after the pre-proof phase outputs as the transfer's game.** -/
theorem hybW1_pre_oeq :
    OEq (@realGameE wZkLayout (envWWith (Subtype.val <$> startPre pre)))
      (embedZ (maskedGameZ pre selOf fun c ↦ c.distinguish)) := by
  classical
  have _ : ZkLayout := wZkLayout
  rw [realGameE_envWWith]
  simp only [startPre, Functor.map_map, embedE_map, embedE_liftE', maskedGameZ, embedZ_bind, ← lazyOps_lift,
    bind_map_left]
  refine OEq.bind (REq.refl _) fun c ↦ ?_
  by_cases h : Relation c.statement c.witness ∧ Security.Membership.WellFormed c.statement
  · simp only [goodOf, dite_eq_left h, selOf, ite_eq_left h, embedZ_bind, embedZ_maskedZ]
    have e : (fun r ↦ embedZ (orFalse (fun p ↦ liftZ (c.distinguish p)) r)) =
        orFalse fun p ↦ embedE (liftE (c.distinguish p)) := by
      funext r
      rcases r with _ | p
      · exact embedZ_pure _
      · show embedZ (liftZ (c.distinguish p)) = embedE (liftE (c.distinguish p))
        rw [embedE_liftE', lazyOps_lift]
    rw [e]
    exact OEq.refl _
  · simp only [goodOf, dite_eq_right h, selOf, ite_eq_right h, embedZ_pure, embedE_pure', orFalse_false]
    exact OEq.then_false _

/-- `hybW1` after the pre-proof phase, read as the transfer's game in the random-oracle model. -/
theorem hybW1_pre_eq :
    Pr{let b ← hybW1With (Subtype.val <$> startPre pre)}[b = true] =
      Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (embedZ (maskedGameZ pre selOf fun c ↦ c.distinguish)))}[
        b = true] := by
  unfold hybW1With romWorldE
  rw [runRom_eq_runS, runRom_eq_runS]
  exact prEvent_eq_of_relTriple_eqRel (relTriple_map (hybW1_pre_oeq pre _ _)) fun b ↦ b = true

end Pre

/-! ## The step -/

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1100 in
/-- The deployed prover's step and the transfer fit in `realError`. -/
theorem gap_transfer_le (N : Nat) :
    gapError N + ((N : Rat) + 2 ^ 90) ^ 2 / 2 ^ 508 ≤ realError N := by
  unfold gapError realError
  have hQ : (0 : Rat) ≤ N := Nat.cast_nonneg N
  have hp : (proofCalls : Rat) = 2 ^ 33 := by norm_num [proofCalls]
  have h1 : ((N : Rat) + 2 ^ 90) ^ 2 / 2 ^ 508 ≤ ((N : Rat) + proofCalls) ^ 2 / 2 ^ 198 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : ((N : Rat) + 2 ^ 90) ≤ 2 ^ 57 * ((N : Rat) + proofCalls) := by rw [hp]; nlinarith
    have h3 : ((N : Rat) + 2 ^ 90) ^ 2 ≤ 2 ^ 114 * ((N : Rat) + proofCalls) ^ 2 := by rw [hp] at h2 ⊢; nlinarith
    nlinarith
  have h4 : ((N : Rat) + proofCalls) / 2 ^ 122 * 2 = ((N : Rat) + proofCalls) / 2 ^ 121 := by ring
  have h5 : ((N : Rat) + proofCalls) ^ 2 / 2 ^ 198 * 2 = ((N : Rat) + proofCalls) ^ 2 / 2 ^ 197 := by ring
  have h6 : (1 : Rat) / 2 ^ 126 * 2 = 1 / 2 ^ 125 := by norm_num
  have h7 : 0 ≤ ((N : Rat) + proofCalls) / 2 ^ 122 := by positivity
  have h8 : 0 ≤ ((N : Rat) + proofCalls) ^ 2 / 2 ^ 198 := by positivity
  nlinarith

/-- The two bounds of the step from the deployed prover's step and the transfer. -/
theorem step_bounds {d mk T g R : Rat} {P : ℝ≥0∞} (hd0 : 0 ≤ d) (hm0 : 0 ≤ mk) (ht : 0 ≤ T) (hg : 0 ≤ g)
    (h1 : d - mk ≤ g ∧ mk - d ≤ g) (h2 : ENNReal.ofReal (mk : ℝ) ≤ P + ENNReal.ofReal (T : ℝ))
    (h3 : P ≤ ENNReal.ofReal (mk : ℝ) + ENNReal.ofReal (T : ℝ)) (hle : g + T ≤ R) :
    ENNReal.ofReal (d : ℝ) ≤ P + ENNReal.ofReal (R : ℝ) ∧ P ≤ ENNReal.ofReal (d : ℝ) + ENNReal.ofReal (R : ℝ) := by
  constructor
  · calc ENNReal.ofReal (d : ℝ) ≤ ENNReal.ofReal ((mk + g : Rat) : ℝ) := ofReal_le_rat (by linarith [h1.1])
      _ = ENNReal.ofReal (mk : ℝ) + ENNReal.ofReal (g : ℝ) := (ofReal_add_rat hm0 hg).symm
      _ ≤ (P + ENNReal.ofReal (T : ℝ)) + ENNReal.ofReal (g : ℝ) := add_le_add h2 le_rfl
      _ = P + ENNReal.ofReal ((T + g : Rat) : ℝ) := by rw [add_assoc, ofReal_add_rat ht hg]
      _ ≤ P + ENNReal.ofReal (R : ℝ) := add_le_add le_rfl (ofReal_le_rat (by linarith))
  · calc P ≤ ENNReal.ofReal (mk : ℝ) + ENNReal.ofReal (T : ℝ) := h3
      _ ≤ ENNReal.ofReal ((d + g : Rat) : ℝ) + ENNReal.ofReal (T : ℝ) :=
          add_le_add (ofReal_le_rat (by linarith [h1.2])) le_rfl
      _ = ENNReal.ofReal (d : ℝ) + ENNReal.ofReal ((g + T : Rat) : ℝ) := by
          rw [← ofReal_add_rat hd0 hg, add_assoc, ofReal_add_rat hg ht]
      _ ≤ ENNReal.ofReal (d : ℝ) + ENNReal.ofReal (R : ℝ) := add_le_add le_rfl (ofReal_le_rat hle)

/-- **The first step, from the deployed prover's step**: `RealClosePre`, given `DeployedClose` and the masked
prover's calls. -/
theorem realClosePre_of (hd : DeployedClose) (hc : MaskedCost) : RealClosePre := by
  intro pre N hN
  have hb := selOf_bounded
  have h1 := hd pre selOf (fun c ↦ c.distinguish) N hN selOf_wellFormed
  obtain ⟨h2, h3⟩ := transferZ (maskedGameZ pre selOf fun c ↦ c.distinguish)
    (maskedGameZ_cost hc pre selOf (fun c ↦ c.distinguish) N hN fun c st w h ↦ hb c st w h)
  rw [← hybW1_pre_eq] at h2 h3
  have hm : ENNReal.ofReal (Rpm.Pr (Rpm.run (maskedGame pre selOf fun c ↦ c.distinguish)) (· = true)) =
      Pr{let b ← Common.runWithRandomPermutation (simulateQ toModel
        (maskedGameZ pre selOf fun c ↦ c.distinguish))}[b = true] := by
    rw [Rpm.Pr_run, toOracleComp_maskedGame]
  rw [← hm] at h2 h3
  rw [realWorldPre_eq]
  have hT : ((N + 2 ^ 90 : ℕ) ^ 2 : ℝ≥0∞) / 2 ^ 508 =
      ENNReal.ofReal ((((N : Rat) + 2 ^ 90) ^ 2 / 2 ^ 508 : Rat) : ℝ) := by
    rw [Rpm.ofReal_ratCast_div_two_pow, Rpm.ofReal_ratCast_pow _ (by positivity),
      Rpm.ofReal_ratCast_add (by positivity) (by positivity), Rpm.ofReal_ratCast_natCast,
      Rpm.ofReal_ratCast_pow _ (by positivity), Rpm.ofReal_ratCast_ofNat, div_eq_mul_inv,
      ENNReal.inv_pow, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  rw [hT] at h2 h3
  exact step_bounds (Rpm.Pr_nonneg _ _) (Rpm.Pr_nonneg _ _) (by positivity) (gapError_nonneg N) h1 h2 h3
    (gap_transfer_le N)

end Membership.Zk.Compose

end
