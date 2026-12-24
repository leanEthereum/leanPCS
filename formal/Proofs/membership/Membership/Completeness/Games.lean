-- New here: membership's completeness experiment guarded by the statement's form, and its three honest openings
-- each a `openingGame`.
module

public import Membership.Completeness.Costs

/-!
# The guarded experiment and its openings

**`expG`**: the staged experiment (`expS`) that runs the honest prover only on a well-formed statement (every choice
in scope has one, `wellFormed_of_valid`), so that its calls are bounded: at most `Q + 2^33` (`expG_cost`: the setup's
and the prover's commitments at `commitCost`, its openings at `openCost`, the chain's and the frame's; about `2^32.4`
besides the adversary's, `honestCalls_le`). An event of a choice in scope is no likelier in `expI` than in `expG`
(`Pr_expI_le`).

`expG` is a game with one honest opening (`openingGame`) three ways, one for each opening: `W`'s (`expG_eqW`), the
index's (`expG_eqI`) and `T`'s (`expG_eqT`). So each opening is refused with probability at most leanPCS's
`completenessBound (Q + 2^33)` (`Pr_wProve_le`, `Pr_iProve_le`, `Pr_tProve_le`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Membership.Completeness

open PcsUse.Honest

attribute [local irreducible] Spec.Membership.deployedIndex Spec.Membership.membership
  Spec.Membership.membershipBuilder

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol Spec Spec.Membership
open PcsUse (Always)
open PcsUse.Chain (cost_bind cost_pure cost_map cost_mono)
open LeanPcs.Zk.Masked.Calls (commitCost openCost)
open LeanVM.Prover (grindTries)

/-! ## The guarded experiment -/

/-- **The guarded experiment**: the honest run of a well-formed statement only. -/
def expG (adversary : Security.Membership.CompletenessAdversary) : ExceptT IOut Rpm.Comp IOut := do
  let b ← stage0 adversary
  if b.2.statement.wellFormed then
    let proof ← proveOf b.2
    frameS b.1 b.2 proof
  else throw (failOut b.2 .scope)

/-- **A choice in scope has a well-formed statement.** -/
theorem wellFormed_of_valid {choice : Security.Membership.CompletenessChoice} (h : choice.Valid) :
    choice.statement.wellFormed = true := by
  obtain ⟨hrel, a, hal, -, hkey⟩ := h
  have hy : choice.statement.y.length = 32 := by rw [hrel.2.2.2.2.1]; exact pair_length _ _
  have hr : choice.statement.root.length = 32 := by rw [hrel.2.2.2.2.2]; exact root_length _
  have h20 : (20 : ℕ) = a.length := by rw [hal]; rfl
  simp only [Statement.wellFormed, hy, hr, hkey, Frame.emptyKey, List.length_append, hal, List.length_replicate,
    Frame.piopBytes, beq_self_eq_true, Bool.true_and]
  rw [h20, List.drop_left]
  simp

/-- A staged run's outcomes, stops and values. -/
theorem alwaysM_bind {α : Type} {x : ExceptT IOut Rpm.Comp α} {f : α → ExceptT IOut Rpm.Comp IOut} {Q : IOut → Prop}
    (hx : AlwaysE x Q) (hf : ∀ a, Always (f a).run fun r ↦ Q (mergeE r)) :
    Always (x >>= f).run fun r ↦ Q (mergeE r) := by
  rw [ExceptT.run_bind]
  refine PcsUse.always_bind hx fun r hr ↦ ?_
  rcases r with e | a
  · exact hr e rfl
  · exact hf a

/-- `frameS` keeps the choice and records no prover stop. -/
theorem always_frameS (index : LeanPcs.Commitment) (choice : Security.Membership.CompletenessChoice) (proof : Proof) :
    Always (frameS index choice proof).run fun r ↦ (mergeE r).choice = choice ∧ (mergeE r).fail = none := by
  unfold frameS
  simp only [run_lift_bind, ExceptT.run_pure]
  exact PcsUse.always_bind (PcsUse.Chain.always_true _) fun _ _ ↦
    PcsUse.always_bind (PcsUse.Chain.always_true _) fun _ _ ↦ ⟨rfl, rfl⟩

/-- Proving and checking the frame keeps the choice. -/
theorem always_choice (index : LeanPcs.Commitment) (choice : Security.Membership.CompletenessChoice) :
    Always (proveOf choice >>= frameS index choice).run fun r ↦ (mergeE r).choice = choice :=
  alwaysM_bind (Q := fun z ↦ z.choice = choice) ((alwaysE_proveAll (failOut choice) Security.Membership.uniformDraw _ _ _).mono
    fun _ ⟨_, he⟩ ↦ by rw [he]; rfl) fun proof ↦ (always_frameS index choice proof).mono fun _ h ↦ h.1

/-- **An event of a choice in scope is no likelier in `expI` than in the guarded experiment.** -/
theorem Pr_expI_le (adversary : Security.Membership.CompletenessAdversary) (p : IOut → Prop) :
    Rpm.Pr (Rpm.run (expI adversary)) (fun o ↦ o.choice.Valid ∧ p o) ≤
      Rpm.Pr (Rpm.run (mergeE <$> (expG adversary).run)) (fun o ↦ o.choice.Valid ∧ p o) := by
  refine PcsUse.Pr_run_le_of_runFrom _ _ _ _ ?_
  unfold expI expS expG
  rw [ExceptT.run_bind, ExceptT.run_bind, map_bind, map_bind]
  refine PcsUse.Pr_runFrom_bind_mono _ _ _ _ _ (fun r E ↦ ?_) []
  rcases r with z | b
  · exact le_rfl
  · dsimp only
    by_cases hwf : b.2.statement.wellFormed = true
    · simp only [hwf, ↓reduceIte]
      exact le_rfl
    · refine le_of_eq_of_le ?_ zero_le
      rw [PcsUse.Pr_runFrom_map]
      exact Pr_runFrom_eq_zero_of_always (always_choice b.1 b.2) _
        (fun r hr h ↦ hwf (hr ▸ wellFormed_of_valid h.1)) E

/-! ## The guarded experiment's calls -/

/-- The index commitment's shape is valid. -/
theorem validI : LeanPcs.Shape.Valid ⟨deployedIndex.vars, Frame.logInvRate⟩ := by rw [deployedIndex_vars]; decide

/-- The shape of `W`'s commitment is valid. -/
theorem validW : LeanPcs.Shape.Valid ⟨deployedIndex.vars + 2, Frame.logInvRate⟩ := by rw [deployedIndex_vars]; decide

/-- The shape of `T`'s commitment is valid. -/
theorem validT : LeanPcs.Shape.Valid ⟨deployedIndex.vars + 4, Frame.logInvRate⟩ := by rw [deployedIndex_vars]; decide

/-- **The setup's commitment's calls** (`PcsUse.commit_cost'`): the index, `2^24` words. -/
def setupCost : ℕ := commitCost indexShape

/-- The index's commitment's calls. -/
def indexCommitCost : ℕ := commitCost ⟨deployedIndex.vars, Frame.logInvRate⟩

/-- `W`'s commitment's calls (`2^26` words). -/
def wCommitCost : ℕ := commitCost ⟨deployedIndex.vars + 2, Frame.logInvRate⟩

/-- `T`'s commitment's calls (`2^28` words). -/
def tCommitCost : ℕ := commitCost ⟨deployedIndex.vars + 4, Frame.logInvRate⟩

/-- The index's opening's calls (`PcsUse.prove_cost'`). -/
def indexOpenCost : ℕ := openCost grindTries ⟨deployedIndex.vars, Frame.logInvRate⟩

/-- `W`'s opening's calls. -/
def wOpenCost : ℕ := openCost grindTries ⟨deployedIndex.vars + 2, Frame.logInvRate⟩

/-- `T`'s opening's calls. -/
def tOpenCost : ℕ := openCost grindTries ⟨deployedIndex.vars + 4, Frame.logInvRate⟩

/-- **The deployed prover's calls**: its three commitments, the chain's `11`, its three openings. -/
def proverCalls : ℕ :=
  indexCommitCost + wCommitCost + tCommitCost + 11 + wOpenCost + indexOpenCost + tOpenCost

/-- **The honest run's calls besides the adversary's**: the setup's commitment, the prover's, the frame check's: at most
`2^33` (about `2^32.4`, the openings' grinds nearly all of it). -/
theorem honestCalls_le : setupCost + proverCalls + (2 ^ 8 + 2 ^ 20) ≤ 2 ^ 33 := by
  unfold proverCalls setupCost indexCommitCost wCommitCost tCommitCost indexOpenCost wOpenCost tOpenCost
  rw [deployedIndex_vars]
  decide +kernel

/-- The setup costs at most `setupCost`. -/
theorem setupF_cost : (embed setupF).QueryCostAtMost Rpm.permutationCallCost setupCost := by
  rw [embed_setupF, map_eq_bind_pure_comp, Security.Membership.setup, Security.Frame.honestCommitment]
  refine PcsUse.queryCostAtMost_mono _ (PcsUse.queryCostAtMost_bind _ (a := setupCost) (b := 0)
    (PcsUse.queryCostAtMost_recorded ?_)
    (fun _ ↦ (trivial : Rpm.Free.QueryCostAtMost _ (Rpm.Free.pure _) 0))) (by omega)
  rw [map_eq_bind_pure_comp]
  exact PcsUse.queryCostAtMost_mono _ (PcsUse.queryCostAtMost_bind _ (b := 0) (PcsUse.commit_cost' _ indexWords)
    (fun _ ↦ (trivial : Rpm.Free.QueryCostAtMost _ (Rpm.Free.pure _) 0))) (by rw [setupCost, Nat.add_zero])

theorem stage0_cost {adversary : Security.Membership.CompletenessAdversary} {Q : ℕ}
    (hQ : ∀ index, (adversary index).QueryCostAtMost Rpm.permutationCallCost Q) :
    CostE (stage0 adversary) (setupCost + Q) := by
  unfold stage0
  refine costE_bind (costE_lift setupF_cost) fun i ↦ ?_
  rcases i with _ | index
  · rw [← Nat.add_zero Q]
    exact costE_bind (costE_lift (hQ _)) fun _ ↦ costE_throw _ _
  · rw [← Nat.add_zero Q]
    exact costE_bind (costE_lift (hQ _)) fun _ ↦ costE_pure _ _

/-- **The deployed prover of a well-formed statement makes at most `proverCalls` calls.** -/
theorem proveAll_cost {ε : Type} (err : Fail → ε) {st : Statement} (hwf : st.wellFormed = true) (cells : Array K) :
    CostE (proveAll Rpm.queryPermutation Security.Membership.uniformDraw err deployedIndex st cells) proverCalls := by
  have h : CostE (proveAll Rpm.queryPermutation Security.Membership.uniformDraw err deployedIndex st cells)
      (indexCommitCost + (0 + (wCommitCost + (3 + (tCommitCost + (8 + (wOpenCost + (indexOpenCost +
        (tOpenCost + 0))))))))) := by
    unfold proveAll
    refine costE_bind (commitS_cost _ _ _ _) fun ic ↦ ?_
    refine costE_bind (costE_lift (drawsW_cost _)) fun d ↦ ?_
    refine costE_bind (commitS_cost _ _ _ _) fun wc ↦ ?_
    refine costE_bind_always (stageA_cost _ _ hwf _ _ _ _) (alwaysOk_stageA _ _ _ _ _ _ _) fun a ha ↦ ?_
    refine costE_bind (commitS_cost _ _ _ _) fun tc ↦ ?_
    refine costE_bind (stageS_cost _ _ logRows_circuit _ _ _ _ _ ha _) fun v ↦ ?_
    refine costE_bind (proveS_cost _ validW _ _ _) fun _ ↦ costE_bind (proveS_cost _ validI _ _ _) fun _ ↦ ?_
    exact costE_bind (proveS_cost _ validT _ _ _) fun _ ↦ costE_pure _ _
  exact costE_mono h (by unfold proverCalls; omega)

set_option maxRecDepth 100000 in
theorem proveOf_cost {choice : Security.Membership.CompletenessChoice} (hwf : choice.statement.wellFormed = true) :
    CostE (proveOf choice) proverCalls :=
  proveAll_cost _ hwf _

/-- **The guarded experiment makes at most `Q + 2^33` calls.** -/
theorem expG_cost {adversary : Security.Membership.CompletenessAdversary} {Q : ℕ}
    (hQ : ∀ index, (adversary index).QueryCostAtMost Rpm.permutationCallCost Q) :
    CostE (expG adversary) (Q + 2 ^ 33) := by
  have hle : setupCost + Q + (proverCalls + (2 ^ 8 + 2 ^ 20)) ≤ Q + 2 ^ 33 :=
    le_of_eq_of_le (by ring) (Nat.add_le_add_left honestCalls_le Q)
  have h : CostE (expG adversary) (setupCost + Q + (proverCalls + (2 ^ 8 + 2 ^ 20))) := by
    unfold expG
    refine costE_bind (stage0_cost hQ) fun b ↦ ?_
    split
    · rename_i hwf
      exact costE_bind_always (proveOf_cost hwf)
        (alwaysOk_proveAll _ _ _ logRows_circuit _ _) fun proof hp ↦ frameS_cost _ _ hp
    · exact costE_throw _ _
  exact costE_mono h hle

/-! ## Stops -/

/-- A stop at `f` is not a stop at `g ≠ f`. -/
theorem failOut_ne {choice : Security.Membership.CompletenessChoice} {f g : Fail} (h : f ≠ g) :
    (failOut choice f).fail ≠ some g :=
  fun h' ↦ h (Option.some.inj h')

theorem alwaysE_stage0 (adversary : Security.Membership.CompletenessAdversary) {g : Fail} (hg : Fail.setup ≠ g) :
    AlwaysE (stage0 adversary) fun z ↦ z.fail ≠ some g := by
  unfold stage0
  refine alwaysE_bind (alwaysE_lift _ _) fun i ↦ ?_
  rcases i with _ | index
  · exact alwaysE_bind (alwaysE_lift _ _) fun _ ↦ alwaysE_throw (failOut_ne hg)
  · exact alwaysE_bind (alwaysE_lift _ _) fun _ ↦ alwaysE_pure _ _

theorem alwaysE_commitS' {choice : Security.Membership.CompletenessChoice} (shape : LeanPcs.Shape)
    (w : Vector K (2 ^ shape.n)) {f g : Fail} (h : f ≠ g) :
    AlwaysE (commitS Rpm.queryPermutation (failOut choice) shape w f) fun z ↦ z.fail ≠ some g :=
  (alwaysE_commitS _ _ _ _).mono fun _ he ↦ he ▸ failOut_ne h

theorem alwaysE_proveS' {choice : Security.Membership.CompletenessChoice} {shape : LeanPcs.Shape}
    (c : LeanPcs.Prover.Committed shape) (z : Vector E shape.n) {f g : Fail} (h : f ≠ g) :
    AlwaysE (proveS Rpm.queryPermutation (failOut choice) c z f) fun z ↦ z.fail ≠ some g :=
  (alwaysE_proveS _ _ _ _).mono fun _ he ↦ he ▸ failOut_ne h

theorem always_frameS' (index : LeanPcs.Commitment) (choice : Security.Membership.CompletenessChoice) (proof : Proof)
    (g : Fail) : Always (frameS index choice proof).run fun r ↦ (mergeE r).fail ≠ some g :=
  (always_frameS index choice proof).mono fun _ h h' ↦ by rw [h.2] at h'; cases h'

/-! ## `W`'s opening -/

/-- The setup, the choice, the index's commitment, the coins before `W`. -/
abbrev BW : Type := (LeanPcs.Commitment × Security.Membership.CompletenessChoice) ×
  LeanPcs.Prover.Committed ⟨deployedIndex.vars, Frame.logInvRate⟩ × (List K × Array (Array K) × Array (Array K))

/-- **Before `W`'s commitment.** -/
def preW (adversary : Security.Membership.CompletenessAdversary) : ExceptT IOut Rpm.Comp BW := do
  let b ← stage0 adversary
  if b.2.statement.wellFormed then
    let ic ← commitS Rpm.queryPermutation (failOut b.2) ⟨deployedIndex.vars, Frame.logInvRate⟩
      (toWords deployedIndex.vars deployedIndex.table) .commit
    let d ← (drawsW Security.Membership.uniformDraw deployedIndex : Rpm.Comp _)
    pure (b, ic, d)
  else throw (failOut b.2 .scope)

/-- `W`'s words. -/
abbrev wordsW (x : BW) : Vector K (2 ^ (deployedIndex.vars + 2)) :=
  toWords (deployedIndex.vars + 2) (wTableOf deployedIndex (cells deployedIndex.circuit x.1.2.witness) x.2.2.1
    x.2.2.2.1 x.2.2.2.2)

/-- After `W`: `T`'s data, its commitment, the verifier's claims. -/
abbrev GW : Type := (Chain × TData × Array (Array K)) × LeanPcs.Prover.Committed ⟨deployedIndex.vars + 4, Frame.logInvRate⟩ ×
  (List E × Commitments × Claims)

/-- **From `W`'s commitment to its point.** -/
def midW (x : BW) (wcom : LeanPcs.Commitment) : ExceptT IOut Rpm.Comp (GW × Vector E (deployedIndex.vars + 2)) := do
  let a ← stageA Rpm.queryPermutation Security.Membership.uniformDraw (failOut x.1.2) deployedIndex x.1.2.statement
    (cells deployedIndex.circuit x.1.2.witness) x.2.1.commitment x.2.2.1 wcom
  let tc ← commitS Rpm.queryPermutation (failOut x.1.2) ⟨deployedIndex.vars + 4, Frame.logInvRate⟩
    (toWords (deployedIndex.vars + 4) (tTable deployedIndex.vars a.2.1 (tMaskOf deployedIndex a.2.2))) .commit
  let v ← stageS Rpm.queryPermutation (failOut x.1.2) deployedIndex x.1.2.statement
    (cells deployedIndex.circuit x.1.2.witness) x.2.2.1 x.2.1.commitment wcom a.1 tc.commitment
  pure ((a, tc, v), toPoint (deployedIndex.vars + 2) v.2.2.witness.point)

/-- **After `W`'s opening.** -/
def restW (x : BW) (wc : LeanPcs.Prover.Committed ⟨deployedIndex.vars + 2, Frame.logInvRate⟩)
    (p : GW × Vector E (deployedIndex.vars + 2)) (ow : Bytes) : ExceptT IOut Rpm.Comp IOut := do
  let oi ← proveS Rpm.queryPermutation (failOut x.1.2) x.2.1 (toPoint deployedIndex.vars p.1.2.2.2.2.wiring.point)
    .iProve
  let ot ← proveS Rpm.queryPermutation (failOut x.1.2) p.1.2.1
    (toPoint (deployedIndex.vars + 4) p.1.2.2.2.2.copy.point) .tProve
  frameS x.1.1 x.1.2 (proofAt x.2.1.commitment wc.commitment p.1.2.1.commitment p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 ow oi ot)

/-- **The guarded experiment as a game with `W`'s opening.** -/
theorem expG_eqW (adversary : Security.Membership.CompletenessAdversary) :
    expG adversary = openingGame ⟨deployedIndex.vars + 2, Frame.logInvRate⟩ (preW adversary) wordsW midW
      (fun x ↦ failOut x.1.2 .commit) (fun x _ ↦ failOut x.1.2 .wProve) restW := by
  unfold expG openingGame preW midW restW proveOf proveAll commitS proveS
  simp only [bind_assoc]
  refine bind_congr fun b ↦ ?_
  by_cases hwf : b.2.statement.wellFormed = true
  · simp only [hwf, ↓reduceIte, bind_assoc, pure_bind]
  · simp only [hwf, Bool.false_eq_true, ↓reduceIte, throw_bind']

/-! ## The index's opening -/

/-- **Before the index's commitment**: the setup and the choice. -/
def preI (adversary : Security.Membership.CompletenessAdversary) :
    ExceptT IOut Rpm.Comp (LeanPcs.Commitment × Security.Membership.CompletenessChoice) := do
  let b ← stage0 adversary
  if b.2.statement.wellFormed then pure b else throw (failOut b.2 .scope)

/-- What the honest run computes between the index's commitment and its point. -/
structure MidI (index : Index) where
  d : List K × Array (Array K) × Array (Array K)
  wc : LeanPcs.Prover.Committed ⟨index.vars + 2, Frame.logInvRate⟩
  a : Chain × TData × Array (Array K)
  tc : LeanPcs.Prover.Committed ⟨index.vars + 4, Frame.logInvRate⟩
  v : List E × Commitments × Claims
  ow : Bytes

/-- **From the index's commitment to its point.** -/
def midI (index : Index) (b : LeanPcs.Commitment × Security.Membership.CompletenessChoice) (icom : LeanPcs.Commitment) :
    ExceptT IOut Rpm.Comp (MidI index × Vector E index.vars) := do
  let d ← (drawsW Security.Membership.uniformDraw index : Rpm.Comp _)
  let wc ← commitS Rpm.queryPermutation (failOut b.2) ⟨index.vars + 2, Frame.logInvRate⟩
    (toWords (index.vars + 2) (wTableOf index (cells index.circuit b.2.witness) d.1 d.2.1 d.2.2)) .commit
  let a ← stageA Rpm.queryPermutation Security.Membership.uniformDraw (failOut b.2) index b.2.statement
    (cells index.circuit b.2.witness) icom d.1 wc.commitment
  let tc ← commitS Rpm.queryPermutation (failOut b.2) ⟨index.vars + 4, Frame.logInvRate⟩
    (toWords (index.vars + 4) (tTable index.vars a.2.1 (tMaskOf index a.2.2))) .commit
  let v ← stageS Rpm.queryPermutation (failOut b.2) index b.2.statement
    (cells index.circuit b.2.witness) d.1 icom wc.commitment a.1 tc.commitment
  let ow ← proveS Rpm.queryPermutation (failOut b.2) wc (toPoint (index.vars + 2) v.2.2.witness.point) .wProve
  pure (⟨d, wc, a, tc, v, ow⟩, toPoint index.vars v.2.2.wiring.point)

/-- **After the index's opening.** -/
def restI (index : Index) (b : LeanPcs.Commitment × Security.Membership.CompletenessChoice)
    (ic : LeanPcs.Prover.Committed ⟨index.vars, Frame.logInvRate⟩) (p : MidI index × Vector E index.vars)
    (oi : Bytes) : ExceptT IOut Rpm.Comp IOut := do
  let ot ← proveS Rpm.queryPermutation (failOut b.2) p.1.tc (toPoint (index.vars + 4) p.1.v.2.2.copy.point) .tProve
  frameS b.1 b.2 (proofAt ic.commitment p.1.wc.commitment p.1.tc.commitment p.1.v.1 p.1.v.2.1 p.1.v.2.2 p.1.ow oi ot)

/-- **The guarded experiment as a game with the index's opening.** -/
theorem expG_eqI (adversary : Security.Membership.CompletenessAdversary) :
    expG adversary = openingGame ⟨deployedIndex.vars, Frame.logInvRate⟩ (preI adversary)
      (fun _ ↦ toWords deployedIndex.vars deployedIndex.table) (midI deployedIndex) (fun b ↦ failOut b.2 .commit)
      (fun b _ ↦ failOut b.2 .iProve) (restI deployedIndex) := by
  unfold expG openingGame preI midI restI proveOf proveAll commitS proveS
  simp only [bind_assoc]
  refine bind_congr fun b ↦ ?_
  by_cases hwf : b.2.statement.wellFormed = true
  · simp only [hwf, ↓reduceIte, bind_assoc, pure_bind]
  · simp only [hwf, Bool.false_eq_true, ↓reduceIte, throw_bind']

/-! ## `T`'s opening -/

/-- What the honest run computes before `T`'s commitment. -/
structure PreT (index : Index) where
  b : LeanPcs.Commitment × Security.Membership.CompletenessChoice
  ic : LeanPcs.Prover.Committed ⟨index.vars, Frame.logInvRate⟩
  d : List K × Array (Array K) × Array (Array K)
  wc : LeanPcs.Prover.Committed ⟨index.vars + 2, Frame.logInvRate⟩
  a : Chain × TData × Array (Array K)

/-- **Before `T`'s commitment.** -/
def preT (index : Index) (adversary : Security.Membership.CompletenessAdversary) :
    ExceptT IOut Rpm.Comp (PreT index) := do
  let b ← stage0 adversary
  if b.2.statement.wellFormed then
    let ic ← commitS Rpm.queryPermutation (failOut b.2) ⟨index.vars, Frame.logInvRate⟩
      (toWords index.vars index.table) .commit
    let d ← (drawsW Security.Membership.uniformDraw index : Rpm.Comp _)
    let wc ← commitS Rpm.queryPermutation (failOut b.2) ⟨index.vars + 2, Frame.logInvRate⟩
      (toWords (index.vars + 2) (wTableOf index (cells index.circuit b.2.witness) d.1 d.2.1 d.2.2)) .commit
    let a ← stageA Rpm.queryPermutation Security.Membership.uniformDraw (failOut b.2) index b.2.statement
      (cells index.circuit b.2.witness) ic.commitment d.1 wc.commitment
    pure ⟨b, ic, d, wc, a⟩
  else throw (failOut b.2 .scope)

/-- What the honest run computes between `T`'s commitment and its point. -/
structure MidT where
  v : List E × Commitments × Claims
  ow : Bytes
  oi : Bytes

/-- **From `T`'s commitment to its point.** -/
def midT (index : Index) (x : PreT index) (tcom : LeanPcs.Commitment) :
    ExceptT IOut Rpm.Comp (MidT × Vector E (index.vars + 4)) := do
  let v ← stageS Rpm.queryPermutation (failOut x.b.2) index x.b.2.statement
    (cells index.circuit x.b.2.witness) x.d.1 x.ic.commitment x.wc.commitment x.a.1 tcom
  let ow ← proveS Rpm.queryPermutation (failOut x.b.2) x.wc (toPoint (index.vars + 2) v.2.2.witness.point) .wProve
  let oi ← proveS Rpm.queryPermutation (failOut x.b.2) x.ic (toPoint index.vars v.2.2.wiring.point) .iProve
  pure (⟨v, ow, oi⟩, toPoint (index.vars + 4) v.2.2.copy.point)

/-- **After `T`'s opening**: the frame checked. -/
def restT (index : Index) (x : PreT index) (tc : LeanPcs.Prover.Committed ⟨index.vars + 4, Frame.logInvRate⟩)
    (p : MidT × Vector E (index.vars + 4)) (ot : Bytes) : ExceptT IOut Rpm.Comp IOut :=
  frameS x.b.1 x.b.2 (proofAt x.ic.commitment x.wc.commitment tc.commitment p.1.v.1 p.1.v.2.1 p.1.v.2.2 p.1.ow p.1.oi
    ot)

/-- **The guarded experiment as a game with `T`'s opening.** -/
theorem expG_eqT (adversary : Security.Membership.CompletenessAdversary) :
    expG adversary = openingGame ⟨deployedIndex.vars + 4, Frame.logInvRate⟩ (preT deployedIndex adversary)
      (fun x ↦ toWords (deployedIndex.vars + 4) (tTable deployedIndex.vars x.a.2.1 (tMaskOf deployedIndex x.a.2.2)))
      (midT deployedIndex) (fun x ↦ failOut x.b.2 .commit) (fun x _ ↦ failOut x.b.2 .tProve) (restT deployedIndex) := by
  unfold expG openingGame preT midT restT proveOf proveAll commitS proveS
  simp only [bind_assoc]
  refine bind_congr fun b ↦ ?_
  by_cases hwf : b.2.statement.wellFormed = true
  · simp only [hwf, ↓reduceIte, bind_assoc, pure_bind]
  · simp only [hwf, Bool.false_eq_true, ↓reduceIte, throw_bind']

/-! ## The three openings' bounds -/

theorem completenessBound_mono {a b : ℕ} (h : a ≤ b) : LeanPcs.completenessBound a ≤ LeanPcs.completenessBound b := by
  unfold LeanPcs.completenessBound
  have : (a : ℚ) ≤ b := by exact_mod_cast h
  gcongr

theorem lt_two_pow_250 {Q a : ℕ} (hQ : Q < 2 ^ 200) (ha : a ≤ Q + 2 ^ 33) : a < 2 ^ 250 :=
  calc a < 2 ^ 200 + 2 ^ 33 := by omega
    _ ≤ 2 ^ 250 := by norm_num

theorem bound_mono {Q a : ℕ} (ha : a ≤ Q + 2 ^ 33) :
    LeanPcs.completenessBound a ≤ LeanPcs.completenessBound (Q + 2 ^ 33) :=
  completenessBound_mono ha

section Bounds

variable (adversary : Security.Membership.CompletenessAdversary) {Q : ℕ}
  (hQ : ∀ index, (adversary index).QueryCostAtMost Rpm.permutationCallCost Q) (hQs : Q < 2 ^ 200)

include hQ hQs

set_option maxRecDepth 100000 in
/-- **`W`'s opening is refused** with probability at most leanPCS's `completenessBound (Q + 2^33)`. -/
theorem Pr_wProve_le :
    Rpm.Pr (Rpm.run (mergeE <$> (expG adversary).run)) (fun o ↦ o.fail = some .wProve) ≤
      LeanPcs.completenessBound (Q + 2 ^ 33) := by
  rw [expG_eqW]
  have cpre : CostE (preW adversary) (setupCost + Q +
      (indexCommitCost + (0 + 0))) := by
    unfold preW
    refine costE_bind (stage0_cost hQ) fun b ↦ ?_
    split
    · exact costE_bind (commitS_cost _ _ _ _) fun _ ↦ costE_bind (costE_lift (drawsW_cost _)) fun _ ↦ costE_pure _ _
    · exact costE_throw _ _
  have cmid : ∀ x : BW, x.1.2.statement.wellFormed = true → ∀ c,
      CostE (midW x c) (3 + (tCommitCost + (8 + 0))) := by
    intro x hx c
    unfold midW
    have hl := logRows_circuit
    refine costE_bind_always (stageA_cost _ _ hx _ _ _ _) (alwaysOk_stageA _ _ _ _ _ _ _) fun a ha ↦ ?_
    exact costE_bind (commitS_cost _ _ _ _) fun _ ↦
      costE_bind (stageS_cost _ _ hl _ _ _ _ _ ha _) fun _ ↦ costE_pure _ _
  have calls : setupCost + Q + (indexCommitCost + (0 + 0)) +
      (3 + (tCommitCost + (8 + 0))) ≤ Q + 2 ^ 33 := by
    have := honestCalls_le
    unfold proverCalls at this
    omega
  refine (openingGame_le ⟨deployedIndex.vars + 2, Frame.logInvRate⟩ (preW adversary) wordsW midW
    (fun x ↦ failOut x.1.2 .commit) (fun x _ ↦ failOut x.1.2 .wProve) restW validW (fun o ↦ o.fail = some .wProve)
    (fun x ↦ x.1.2.statement.wellFormed = true) ?_ ?_
    (fun _ ↦ failOut_ne (by decide)) (fun x c ↦ ?_) (fun x c p o ↦ ?_) cpre cmid
    (lt_two_pow_250 hQs calls)).trans (bound_mono calls)
  · unfold preW
    refine alwaysE_bind (alwaysE_stage0 _ (by decide)) fun b ↦ ?_
    split
    · exact alwaysE_bind (alwaysE_commitS' _ _ (by decide)) fun _ ↦ alwaysE_bind (alwaysE_lift _ _) fun _ ↦
        alwaysE_pure _ _
    · exact alwaysE_throw (failOut_ne (by decide))
  · show AlwaysOk _ _
    unfold preW
    refine alwaysOk_bind (alwaysOk_true _) fun b _ ↦ ?_
    split
    · rename_i hwf
      exact alwaysOk_bind (alwaysOk_true _) fun _ _ ↦ alwaysOk_bind (alwaysOk_true _) fun _ _ ↦ alwaysOk_pure hwf
    · exact alwaysOk_throw _ _
  · unfold midW
    refine alwaysE_bind ((alwaysE_stageA _ _ _ _ _ _ _ _).mono fun _ he ↦ he ▸ failOut_ne (by decide)) fun _ ↦ ?_
    refine alwaysE_bind (alwaysE_commitS' _ _ (by decide)) fun _ ↦ ?_
    exact alwaysE_bind ((alwaysE_stageS _ _ _ _ _ _ _ _ _).mono fun _ he ↦ he ▸ failOut_ne (by decide)) fun _ ↦
      alwaysE_pure _ _
  · unfold restW
    exact alwaysM_bind (Q := fun z ↦ z.fail ≠ some .wProve) (alwaysE_proveS' _ _ (by decide)) fun _ ↦
      alwaysM_bind (alwaysE_proveS' _ _ (by decide)) fun _ ↦ always_frameS' _ _ _ _

set_option maxRecDepth 100000 in
/-- **The index's opening is refused** with probability at most leanPCS's `completenessBound (Q + 2^33)`. -/
theorem Pr_iProve_le :
    Rpm.Pr (Rpm.run (mergeE <$> (expG adversary).run)) (fun o ↦ o.fail = some .iProve) ≤
      LeanPcs.completenessBound (Q + 2 ^ 33) := by
  rw [expG_eqI]
  have cpre : CostE (preI adversary) (setupCost + Q + 0) := by
    unfold preI
    refine costE_bind (stage0_cost hQ) fun b ↦ ?_
    split
    · exact costE_pure _ _
    · exact costE_throw _ _
  have cmid : ∀ b : LeanPcs.Commitment × Security.Membership.CompletenessChoice, b.2.statement.wellFormed = true →
      ∀ c, CostE (midI deployedIndex b c) (0 + (wCommitCost + (3 +
        (tCommitCost + (8 + (wOpenCost + 0)))))) := by
    intro b hb c
    unfold midI
    have hl := logRows_circuit
    refine costE_bind (costE_lift (drawsW_cost _)) fun _ ↦ costE_bind (commitS_cost _ _ _ _) fun _ ↦ ?_
    refine costE_bind_always (stageA_cost _ _ hb _ _ _ _) (alwaysOk_stageA _ _ _ _ _ _ _) fun a ha ↦ ?_
    exact costE_bind (commitS_cost _ _ _ _) fun _ ↦ costE_bind (stageS_cost _ _ hl _ _ _ _ _ ha _)
      fun _ ↦ costE_bind (proveS_cost _ validW _ _ _) fun _ ↦ costE_pure _ _
  have calls : setupCost + Q + 0 + (0 + (wCommitCost + (3 +
      (tCommitCost + (8 + (wOpenCost + 0)))))) ≤ Q + 2 ^ 33 := by
    have := honestCalls_le
    unfold proverCalls at this
    omega
  refine (openingGame_le ⟨deployedIndex.vars, Frame.logInvRate⟩ (preI adversary)
    (fun _ ↦ toWords deployedIndex.vars deployedIndex.table) (midI deployedIndex) (fun b ↦ failOut b.2 .commit)
    (fun b _ ↦ failOut b.2 .iProve) (restI deployedIndex) validI (fun o ↦ o.fail = some .iProve)
    (fun b ↦ b.2.statement.wellFormed = true) ?_ ?_
    (fun _ ↦ failOut_ne (by decide)) (fun b c ↦ ?_) (fun b c p o ↦ ?_) cpre cmid
    (lt_two_pow_250 hQs calls)).trans (bound_mono calls)
  · unfold preI
    refine alwaysE_bind (alwaysE_stage0 _ (by decide)) fun b ↦ ?_
    split
    · exact alwaysE_pure _ _
    · exact alwaysE_throw (failOut_ne (by decide))
  · show AlwaysOk _ _
    unfold preI
    refine alwaysOk_bind (alwaysOk_true _) fun b _ ↦ ?_
    split
    · rename_i hwf
      exact alwaysOk_pure hwf
    · exact alwaysOk_throw _ _
  · unfold midI
    refine alwaysE_bind (alwaysE_lift _ _) fun _ ↦ alwaysE_bind (alwaysE_commitS' _ _ (by decide)) fun _ ↦ ?_
    refine alwaysE_bind ((alwaysE_stageA _ _ _ _ _ _ _ _).mono fun _ he ↦ he ▸ failOut_ne (by decide)) fun _ ↦ ?_
    refine alwaysE_bind (alwaysE_commitS' _ _ (by decide)) fun _ ↦ ?_
    refine alwaysE_bind ((alwaysE_stageS _ _ _ _ _ _ _ _ _).mono fun _ he ↦ he ▸ failOut_ne (by decide)) fun _ ↦ ?_
    exact alwaysE_bind (alwaysE_proveS' _ _ (by decide)) fun _ ↦ alwaysE_pure _ _
  · unfold restI
    exact alwaysM_bind (Q := fun z ↦ z.fail ≠ some .iProve) (alwaysE_proveS' _ _ (by decide)) fun _ ↦
      always_frameS' _ _ _ _

set_option maxRecDepth 100000 in
/-- **`T`'s opening is refused** with probability at most leanPCS's `completenessBound (Q + 2^33)`. -/
theorem Pr_tProve_le :
    Rpm.Pr (Rpm.run (mergeE <$> (expG adversary).run)) (fun o ↦ o.fail = some .tProve) ≤
      LeanPcs.completenessBound (Q + 2 ^ 33) := by
  rw [expG_eqT]
  have cpre : CostE (preT deployedIndex adversary) (setupCost + Q +
      (indexCommitCost + (0 + (wCommitCost + (3 + 0))))) := by
    unfold preT
    refine costE_bind (stage0_cost hQ) fun b ↦ ?_
    split
    · rename_i hwf
      exact costE_bind (commitS_cost _ _ _ _) fun _ ↦ costE_bind (costE_lift (drawsW_cost _)) fun _ ↦
        costE_bind (commitS_cost _ _ _ _) fun _ ↦ costE_bind (stageA_cost _ _ hwf _ _ _ _) fun _ ↦ costE_pure _ _
    · exact costE_throw _ _
  have cmid : ∀ x : PreT deployedIndex, freshChain x.a.1 → ∀ c,
      CostE (midT deployedIndex x c) (8 + (wOpenCost + (indexOpenCost + 0))) := by
    intro x hx c
    unfold midT
    have hl := logRows_circuit
    exact costE_bind (stageS_cost _ _ hl _ _ _ _ _ hx _) fun _ ↦
      costE_bind (proveS_cost _ validW _ _ _) fun _ ↦ costE_bind (proveS_cost _ validI _ _ _) fun _ ↦ costE_pure _ _
  have calls : setupCost + Q + (indexCommitCost + (0 + (wCommitCost + (3 + 0)))) +
      (8 + (wOpenCost + (indexOpenCost + 0))) ≤ Q + 2 ^ 33 := by
    have := honestCalls_le
    unfold proverCalls at this
    omega
  refine (openingGame_le ⟨deployedIndex.vars + 4, Frame.logInvRate⟩ (preT deployedIndex adversary)
    (fun x ↦ toWords (deployedIndex.vars + 4) (tTable deployedIndex.vars x.a.2.1 (tMaskOf deployedIndex x.a.2.2)))
    (midT deployedIndex) (fun x ↦ failOut x.b.2 .commit) (fun x _ ↦ failOut x.b.2 .tProve) (restT deployedIndex) validT
    (fun o ↦ o.fail = some .tProve) (fun x ↦ freshChain x.a.1) ?_ ?_
    (fun _ ↦ failOut_ne (by decide)) (fun x c ↦ ?_) (fun x c p o ↦ ?_) cpre cmid
    (lt_two_pow_250 hQs calls)).trans (bound_mono calls)
  · unfold preT
    refine alwaysE_bind (alwaysE_stage0 _ (by decide)) fun b ↦ ?_
    split
    · refine alwaysE_bind (alwaysE_commitS' _ _ (by decide)) fun _ ↦ alwaysE_bind (alwaysE_lift _ _) fun _ ↦ ?_
      refine alwaysE_bind (alwaysE_commitS' _ _ (by decide)) fun _ ↦ ?_
      exact alwaysE_bind ((alwaysE_stageA _ _ _ _ _ _ _ _).mono fun _ he ↦ he ▸ failOut_ne (by decide)) fun _ ↦
        alwaysE_pure _ _
    · exact alwaysE_throw (failOut_ne (by decide))
  · show AlwaysOk _ _
    unfold preT
    refine alwaysOk_bind (alwaysOk_true _) fun b _ ↦ ?_
    split
    · refine alwaysOk_bind (alwaysOk_true _) fun _ _ ↦ alwaysOk_bind (alwaysOk_true _) fun _ _ ↦ ?_
      refine alwaysOk_bind (alwaysOk_true _) fun _ _ ↦ ?_
      exact alwaysOk_bind (alwaysOk_stageA _ _ _ _ _ _ _) fun _ ha ↦ alwaysOk_pure ha
    · exact alwaysOk_throw _ _
  · unfold midT
    refine alwaysE_bind ((alwaysE_stageS _ _ _ _ _ _ _ _ _).mono fun _ he ↦ he ▸ failOut_ne (by decide)) fun _ ↦ ?_
    exact alwaysE_bind (alwaysE_proveS' _ _ (by decide)) fun _ ↦ alwaysE_bind (alwaysE_proveS' _ _ (by decide))
      fun _ ↦ alwaysE_pure _ _
  · exact always_frameS' _ _ _ _

end Bounds

end Membership.Completeness

/-- info: 'Membership.Completeness.Pr_expI_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.Pr_expI_le

/-- info: 'Membership.Completeness.expG_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.expG_cost

/-- info: 'Membership.Completeness.Pr_wProve_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.Pr_wProve_le

/-- info: 'Membership.Completeness.Pr_iProve_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.Pr_iProve_le

/-- info: 'Membership.Completeness.Pr_tProve_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.Pr_tProve_le

end
