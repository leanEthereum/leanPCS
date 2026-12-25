-- New here: the masked prover's flags as a game, in the model, in the transfer's oracles, and its transfer.
module

public import Membership.Zk.Compose.Real.Flags
public import Membership.Zk.Compose.Real.Close
public import Membership.Zk.Compose.Real.Cost
public import Membership.Zk.Compose.Real.Report
public import LeanPcs.Sound.Rpm.Det

/-!
# The flagged game

The masked prover's run with its flags (`maskedFl`, `Flags.lean`) after a first phase, a flag `i` read from it: in the
random-permutation model (`flGame`, SHAKE256-320 over `π`) and in the transfer's oracles (`flGameZ`).

* `maskedFl_natural`: a monad morphism commutes with `maskedFl` (with `prefixG_natural`, `indexOpenG_natural`);
* `toOracleComp_flGame`: the model's game, read in VCVio, is the transfer's with SHAKE256-320 the sponge;
* `flGameZ_cost`: the first phase's calls and the masked prover's, at most `2^90` (as `maskedCost_holds`);
* **`flGame_transfer`**: the game in the model and in the two-oracle random-oracle model within `(N + 2^90)² / 2^508`;
* `atPerm_maskedFlRpm`: at a fixed permutation, `maskedFl` with its oracles functions.
-/

@[expose] public section

open Security

namespace Membership.Zk.Compose

open OracleComp OracleSpec LeanPcs Spec.LeanPcs Security.LeanPcs Spec.Keccak Spec.Field Spec.LeanIsa LeanPcs.Field
open LeanPcs LeanPcs.Zk.Masked Spec.LeanPcs.Prover LeanPcs.Prover Spec.Membership
open LeanPcs.Zk (ZSpec askZ callH callPi embedZ hashCost_zCost lazyImpl length_of_mem_support_draws liftZ
  liftZ_bind_cost liftZ_liftCoins_bind_cost plainBase runRom toModel zCost)
open LeanPcs.Zk.Calls (HashCost blocks cost_bind cost_pure)
open Spec.Prover (grindTries)
open Membership.Zk.W (wZkLayout wHides)
open Membership.Zk.T (tZkLayout)
open scoped ENNReal

-- The deployed index is a large computation: never unfold it.
attribute [local irreducible] deployedIndex

/-! ## Through a monad morphism -/

section Natural

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (H : List UInt8 → m Digest320) (π : KeccakState → m KeccakState) (lift : ∀ {α : Type}, Rpm.Comp α → m α)
  (index : Index)

include hpure hbind

/-- A monad morphism commutes with a map. -/
theorem natural_map {α β : Type} (f : α → β) (x : m α) : φ (f <$> x) = f <$> φ x := by
  rw [map_eq_bind_pure_comp, hbind, map_eq_bind_pure_comp]
  simp only [Function.comp_apply, hpure]
  rfl

theorem prefixG_natural (cells : Array K) :
    φ (prefixG H π lift index cells) =
      prefixG (fun x ↦ φ (H x)) (fun x ↦ φ (π x)) (fun c ↦ φ (lift c)) index cells := by
  simp only [prefixG, hbind, hpure, LeanPcs.Prover.commitH_natural φ hpure hbind]

theorem indexOpenG_natural (idx : Option (Prover.Committed ⟨index.vars, Spec.Frame.logInvRate⟩))
    (r : Option (Commitments × Claims)) :
    φ (indexOpenG H π index idx r) = indexOpenG (fun x ↦ φ (H x)) (fun x ↦ φ (π x)) index idx r := by
  unfold indexOpenG
  split
  · exact LeanPcs.Prover.proveH_natural φ hpure hbind _ _ _ _ _
  · exact hpure _

/-- **A monad morphism commutes with the masked prover's flagged run.** -/
theorem maskedFl_natural (statement : Statement) (cells : Array K) :
    φ (maskedFl H π lift index statement cells) =
      maskedFl (fun x ↦ φ (H x)) (fun x ↦ φ (π x)) (fun c ↦ φ (lift c)) index statement cells := by
  have hW : ∀ data masks, φ (maskedCommitHF wZkLayout H π (n := wDataVars) Spec.Frame.logInvRate data masks) =
      maskedCommitHF wZkLayout (fun x ↦ φ (H x)) (fun x ↦ φ (π x)) (n := wDataVars) Spec.Frame.logInvRate data
        masks :=
    fun data masks ↦ maskedCommitHF_natural (L := wZkLayout) φ hpure hbind H π _ data masks
  have hT : ∀ data masks, φ (maskedCommitHF tZkLayout H π (n := tDataVars) Spec.Frame.logInvRate data masks) =
      maskedCommitHF tZkLayout (fun x ↦ φ (H x)) (fun x ↦ φ (π x)) (n := tDataVars) Spec.Frame.logInvRate data
        masks :=
    fun data masks ↦ maskedCommitHF_natural (L := tZkLayout) φ hpure hbind H π _ data masks
  have hWo : ∀ (c : Prover.Committed ⟨wDataVars + 2, Spec.Frame.logInvRate⟩) p,
      φ (zkProveStopH wZkLayout H π c p grindTries) =
        zkProveStopH wZkLayout (fun x ↦ φ (H x)) (fun x ↦ φ (π x)) c p grindTries :=
    fun c p ↦ zkProveStopH_natural (L := wZkLayout) φ hpure hbind H π c p _
  have hTo : ∀ (c : Prover.Committed ⟨tDataVars + 2, Spec.Frame.logInvRate⟩) p,
      φ (zkProveStopH tZkLayout H π c p grindTries) =
        zkProveStopH tZkLayout (fun x ↦ φ (H x)) (fun x ↦ φ (π x)) c p grindTries :=
    fun c p ↦ zkProveStopH_natural (L := tZkLayout) φ hpure hbind H π c p _
  unfold maskedFl tailFl
  simp only [hbind, prefixG_natural φ hpure hbind, hW]
  refine bind_congr fun x ↦ bind_congr fun wm ↦ bind_congr fun c ↦ ?_
  obtain ⟨wres, w1⟩ := c
  rw [natural_map φ hpure hbind]
  congr 1
  rcases wres with _ | wC
  · exact hpure _
  simp only [hbind, alphaWith_natural φ hpure hbind, hT]
  refine bind_congr fun a ↦ bind_congr fun tm ↦ bind_congr fun c ↦ ?_
  obtain ⟨tres, t1⟩ := c
  rw [natural_map φ hpure hbind]
  congr 1
  rcases tres with _ | tC
  · exact hpure _
  simp only [hbind, Membership.Completeness.sampleWith_natural φ hpure hbind]
  refine bind_congr fun sc ↦ ?_
  rw [Membership.Completeness.verifyWith_natural φ hpure hbind]
  refine bind_congr fun r ↦ ?_
  rw [natural_map φ hpure hbind]
  congr 1
  rcases r with _ | ⟨cm, claims⟩
  · exact hpure _
  simp only [hbind, hpure, hWo, hTo, indexOpenG_natural φ hpure hbind]

end Natural

/-! ## The model and the transfer's oracles -/

/-- **The masked prover's flagged run in the random-permutation model**, SHAKE256-320 the sponge over `π`. -/
noncomputable def maskedFlRpm (st : Statement) (w : Witness) : Rpm.Comp KFlags :=
  maskedFl (Spec.LeanPcs.shake256_320With Rpm.queryPermutation) Rpm.queryPermutation (fun c ↦ c) (deployedIndex ())
    st (cells (deployedIndex ()).circuit w)

/-- **The masked prover's flagged run in the transfer's oracles.** -/
noncomputable def maskedFlZ (st : Statement) (w : Witness) : OracleComp ZSpec KFlags :=
  maskedFl callH callPi liftZ (deployedIndex ()) st (cells (deployedIndex ()).circuit w)

section Games

variable {γ : Type} (pre : Rpm.Comp γ) (sel : γ → Option (Statement × Witness)) (i : KFlags → Bool)

/-- **The flagged game**: the first phase, the flagged run, the flag `i` (`false` for no pair). -/
noncomputable def flGame : Rpm.Comp Bool :=
  pre >>= fun c ↦ match sel c with
    | none => pure false
    | some (st, w) => i <$> maskedFlRpm st w

/-- `flGame` in the transfer's oracles. -/
noncomputable def flGameZ : OracleComp ZSpec Bool :=
  liftZ pre >>= fun c ↦ match sel c with
    | none => pure false
    | some (st, w) => i <$> maskedFlZ st w

end Games

/-- **The model's flagged run, read in VCVio, is the transfer's with SHAKE256-320 the sponge.** -/
theorem toOracleComp_maskedFlRpm (st : Statement) (w : Witness) :
    Rpm.toOracleComp (maskedFlRpm st w) = simulateQ toModel (maskedFlZ st w) := by
  rw [maskedFlRpm, maskedFlZ, maskedFl_natural (fun x ↦ Rpm.toOracleComp x) (fun _ ↦ rfl) Rpm.toOracleComp_bind,
    maskedFl_natural (fun x ↦ simulateQ toModel x) (fun _ ↦ simulateQ_pure _ _) (fun _ _ ↦ simulateQ_bind _ _ _)]
  have hL : (fun {α : Type} (c : Rpm.Comp α) ↦ simulateQ toModel (liftZ c)) =
      fun {α : Type} (c : Rpm.Comp α) ↦ Rpm.toOracleComp c := by
    funext α c
    exact toModel_liftZ c
  have hH : (fun x ↦ simulateQ toModel (callH x)) = Spec.LeanPcs.shake256_320With Common.queryPermutation := by
    funext x; simp [callH, toModel]
  have hF : (fun x ↦ simulateQ toModel (callPi x)) = Common.queryPermutation := by
    funext x; simp [callPi, toModel, Common.queryPermutation]
  have hS : (fun x ↦ Rpm.toOracleComp (Spec.LeanPcs.shake256_320With Rpm.queryPermutation x)) =
      Spec.LeanPcs.shake256_320With Common.queryPermutation := by
    funext x
    rw [LeanPcs.Natural.shake256_320With_natural (fun x ↦ Rpm.toOracleComp x) (fun _ ↦ rfl)
      Rpm.toOracleComp_bind]
    simp only [Rpm.toOracleComp_queryPermutation]
  rw [hL, hH, hF, hS]
  simp only [Rpm.toOracleComp_queryPermutation]

/-- **The model's flagged game, read in VCVio, is the transfer's.** -/
theorem toOracleComp_flGame {γ : Type} (pre : Rpm.Comp γ) (sel : γ → Option (Statement × Witness))
    (i : KFlags → Bool) : Rpm.toOracleComp (flGame pre sel i) = simulateQ toModel (flGameZ pre sel i) := by
  simp only [flGame, flGameZ, Rpm.toOracleComp_bind, simulateQ_bind, toModel_liftZ]
  refine bind_congr fun c ↦ ?_
  rcases sel c with _ | ⟨st, w⟩
  · simp [Rpm.toOracleComp]
  · simp only [Rpm.toOracleComp_map, simulateQ_map, toOracleComp_maskedFlRpm]

/-! ## The calls -/

/-- The flagged run's own calls, as the masked prover's (`maskedOwn_le`). -/
theorem flOwn_le : commitCalls + (tCommitCalls + ((labelCalls + 2) + (tCommitCalls + (2 + ((labelCalls + 8) +
    ((openCalls + foldsCalls) + (openCalls + (openCalls + foldsCalls)))))))) ≤ 2 ^ 90 := by
  simp only [commitCalls, tCommitCalls, labelCalls, openCalls, foldsCalls, LeanPcs.Zk.Calls.levelCost,
    LeanPcs.Zk.Calls.proverCosts, LeanPcs.Zk.Calls.verifierCosts, blocks, grindTries]
  norm_num

/-- **The index's commitment and the padding** at an index of a valid shape, then a continuation, in the transfer's
oracles. -/
theorem prefixGZ_bind_cost {β : Type} (index : Index)
    (hv : (⟨index.vars, Spec.Frame.logInvRate⟩ : Spec.LeanPcs.Shape).Valid) (cells : Array K)
    (f : Option (Prover.Committed ⟨index.vars, Spec.Frame.logInvRate⟩) × Columns → OracleComp ZSpec β)
    (E : Nat) (hf : ∀ x, Common.QueryCostAtMost (f x) zCost E) :
    Common.QueryCostAtMost (prefixG callH callPi liftZ index cells >>= f) zCost (commitCalls + E) := by
  unfold prefixG
  rw [bind_assoc]
  refine cost_bind (a := 2 ^ 54 * 5 + 32) (b := E) (LeanPcs.Zk.Calls.commitH_cost hashCost_zCost hv _)
    (fun idx ↦ ?_) (Nat.le_refl _)
  rw [bind_assoc]
  generalize 3 * (2 ^ index.circuit.logRows - index.circuit.usedRows) = k
  rw [show Security.Membership.uniformDraw Spec.Chacha.streamPadding k =
    Rpm.liftCoins (Security.LeanPcs.draws k Security.LeanPcs.uniformWord) from rfl]
  exact liftZ_liftCoins_bind_cost (α := List K) _ _ E fun _ _ ↦ by rw [pure_bind]; exact hf _

/-- **The flagged run's openings** cost at most the three openings', for openings given as functions. -/
theorem flTail_cost {B₁ B₂ B₃ : Nat}
    (wOpen : Vector E wDataVars → OracleComp ZSpec (Option Spec.Verifier.Compile.Proof))
    (iOpen : Option (Commitments × Claims) → OracleComp ZSpec (Option Spec.Bytes))
    (tOpen : Vector E tDataVars → OracleComp ZSpec (Option Spec.Verifier.Compile.Proof))
    (hw : ∀ p, Common.QueryCostAtMost (wOpen p) zCost B₁) (hi : ∀ r, Common.QueryCostAtMost (iOpen r) zCost B₂)
    (ht : ∀ p, Common.QueryCostAtMost (tOpen p) zCost B₃) (r : Option (Commitments × Claims)) :
    Common.QueryCostAtMost (match r with
      | none => pure KFlags.none
      | some (cm, claims) => do
        let wO ← wOpen (wPointOf claims.witness.point)
        let _ ← iOpen (some (cm, claims))
        let tO ← tOpen (tPointOf claims.copy.point)
        pure (⟨false, false, false, wHides (wPointOf claims.witness.point) && wO.isNone,
          wHides (tPointOf claims.copy.point) && tO.isNone⟩ : KFlags))
      zCost (B₁ + (B₂ + B₃)) := by
  rcases r with _ | ⟨cm, claims⟩
  · exact (cost_pure _ _).mono (Nat.zero_le _)
  refine cost_bind (hw _) (fun _ ↦ ?_) le_rfl
  refine cost_bind (hi _) (fun _ ↦ ?_) le_rfl
  exact (cost_bind (ht _) (fun _ ↦ cost_pure _ 0) le_rfl).mono (by omega)

/-- **The masked prover's flagged run at an index of a valid shape makes at most `2^90` calls** in the transfer's
oracles, for a statement of at most `2^80` bytes. -/
theorem maskedFlG_cost (index : Index) (hv : (⟨index.vars, Spec.Frame.logInvRate⟩ : Spec.LeanPcs.Shape).Valid)
    (st : Statement) (cells : Array K) (hst : st.resolvedClaim.bytes.length ≤ 2 ^ 80) :
    Common.QueryCostAtMost (maskedFl callH callPi liftZ index st cells) zCost (2 ^ 90) := by
  have hl : ∀ index, blocks (label index st).length ≤ labelCalls := blocks_label_le hst
  have hown := flOwn_le
  unfold maskedFl tailFl
  refine (prefixGZ_bind_cost index hv _ _ _ fun x ↦ ?_).mono hown
  obtain ⟨idx, cols⟩ := x
  dsimp only
  refine liftZ_liftCoins_bind_cost _ _ _ fun wm hwm ↦ ?_
  refine cost_bind (a := tCommitCalls) ((LeanPcs.queryCostAtMost_map_iff _ Prod.fst _ _).mp (by
    rw [fst_maskedCommitHF]; exact wCommitZ_cost _ wm (length_of_mem_support_draws _ _ wm hwm))) (fun c ↦ ?_) le_rfl
  obtain ⟨wres, w1⟩ := c
  refine (LeanPcs.queryCostAtMost_map_iff _ _ _ _).mpr ?_
  rcases wres with _ | wC
  · exact cost_pure _ _
  refine LeanPcs.Zk.Calls.cost_bind_of_support (a := labelCalls + 2) ((alphaWithG_cost hashCost_zCost _ _ _).mono
    (Nat.add_le_add_right (hl _) 2)) fun a ha ↦ ?_
  obtain ⟨h1, h2⟩ := mem_support_alphaWithG ha
  refine liftZ_liftCoins_bind_cost _ _ _ fun tm htm ↦ ?_
  refine cost_bind (a := tCommitCalls) ((LeanPcs.queryCostAtMost_map_iff _ Prod.fst _ _).mp (by
    rw [fst_maskedCommitHF]; exact tCommitZ_cost _ tm (length_of_mem_support_draws _ _ tm htm))) (fun c ↦ ?_) le_rfl
  obtain ⟨tres, t1⟩ := c
  refine (LeanPcs.queryCostAtMost_map_iff _ _ _ _).mpr ?_
  rcases tres with _ | tC
  · exact (cost_pure _ _).mono (Nat.zero_le _)
  refine cost_bind (a := 2) (sampleWithG_cost hashCost_zCost (chainOk_absorbAll h1 h2 (by simp))) (fun sc ↦ ?_)
    le_rfl
  refine cost_bind (a := labelCalls + 8) ((verifyWithG_cost hashCost_zCost _ _ _ _).mono
    (Nat.add_le_add_right (hl _) 8)) (fun r ↦ ?_) le_rfl
  refine (LeanPcs.queryCostAtMost_map_iff _ _ _ _).mpr ?_
  exact flTail_cost (fun p ↦ zkProveStopH wZkLayout callH callPi wC p grindTries)
    (fun r ↦ indexOpenG callH callPi index idx r) (fun p ↦ zkProveStopH tZkLayout callH callPi tC p grindTries)
    (fun p ↦ wOpenZ_cost _ p) (fun r ↦ by
      unfold indexOpenG
      split
      · exact proveHG_cost hashCost_zCost hv _ _
      · exact cost_pure _ _) (fun p ↦ tOpenZ_cost _ p) r

/-- **The masked prover's flagged run makes at most `2^90` calls** in the transfer's oracles, for a statement of at
most `2^80` bytes. -/
theorem maskedFlZ_cost (st : Statement) (w : Witness) (hst : st.resolvedClaim.bytes.length ≤ 2 ^ 80) :
    Common.QueryCostAtMost (maskedFlZ st w) zCost (2 ^ 90) :=
  maskedFlG_cost (deployedIndex ()) indexShapeD_valid st _ hst

/-- **The flagged game in the transfer's oracles** makes the first phase's calls and the masked prover's. -/
theorem flGameZ_cost {γ : Type} (pre : Rpm.Comp γ) (sel : γ → Option (Statement × Witness)) (i : KFlags → Bool)
    (N : Nat) (hN : pre.QueryCostWithin Rpm.permutationCallCost N (fun _ _ ↦ True))
    (hb : ∀ c st w, sel c = some (st, w) → st.resolvedClaim.bytes.length ≤ 2 ^ 80) :
    Common.QueryCostAtMost (flGameZ pre sel i) zCost (N + 2 ^ 90) := by
  refine liftZ_bind_cost pre N (2 ^ 90) _ hN _ fun c rest _ ↦ ?_
  rcases h : sel c with _ | ⟨st, w⟩
  · exact Common.isWeightBound_pure _ _ _
  · exact ((LeanPcs.queryCostAtMost_map_iff _ _ _ _).mpr (maskedFlZ_cost st w (hb c st w h))).mono (by omega)

/-! ## The transfer -/

/-- **The flagged game in the model and in the two-oracle random-oracle model**, within `(N + 2^90)² / 2^508`, both
ways. -/
theorem flGame_transfer {γ : Type} (pre : Rpm.Comp γ) (sel : γ → Option (Statement × Witness)) (i : KFlags → Bool)
    (N : Nat) (hN : pre.QueryCostWithin Rpm.permutationCallCost N (fun _ _ ↦ True))
    (hb : ∀ c st w, sel c = some (st, w) → st.resolvedClaim.bytes.length ≤ 2 ^ 80) :
    ENNReal.ofReal (Rpm.Pr (Rpm.run (flGame pre sel i)) (· = true)) ≤
        Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (embedZ (flGameZ pre sel i)))}[b = true] +
          ((N + 2 ^ 90 : ℕ) ^ 2 : ℝ≥0∞) / 2 ^ 508 ∧
      Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (embedZ (flGameZ pre sel i)))}[b = true] ≤
        ENNReal.ofReal (Rpm.Pr (Rpm.run (flGame pre sel i)) (· = true)) +
          ((N + 2 ^ 90 : ℕ) ^ 2 : ℝ≥0∞) / 2 ^ 508 := by
  have hm : ENNReal.ofReal (Rpm.Pr (Rpm.run (flGame pre sel i)) (· = true)) =
      Pr{let b ← Common.runWithRandomPermutation (simulateQ toModel (flGameZ pre sel i))}[b = true] := by
    rw [Rpm.Pr_run, toOracleComp_flGame]
  rw [hm]
  exact transferZ (flGameZ pre sel i) (flGameZ_cost pre sel i N hN hb)

/-! ## At a fixed permutation -/

/-- **At a fixed permutation, the masked prover's flagged run** is `maskedFl` with its oracles functions (`pure`). -/
theorem atPerm_maskedFlRpm (σ : Equiv.Perm KeccakState) (st : Statement) (w : Witness) :
    atPerm σ (maskedFlRpm st w) =
      maskedFl (fun x ↦ pure (Spec.LeanPcs.shake256_320With (M := Id) (fun y ↦ σ y) x).run) (fun x ↦ pure (σ x))
        (fun c ↦ atPerm σ c) (deployedIndex ()) st (cells (deployedIndex ()).circuit w) := by
  rw [maskedFlRpm, maskedFl_natural (fun x ↦ atPerm σ x) (fun a ↦ atPerm_pure σ a)
    (fun x f ↦ atPerm_bind σ x f), funext (atPerm_shake σ), funext (atPerm_queryPermutation σ)]

end Membership.Zk.Compose

end
