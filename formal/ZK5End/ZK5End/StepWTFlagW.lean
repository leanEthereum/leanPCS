-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `FlagW2`): `W`'s bad opening, `T` simulated, bounded, as `StepWTFlagT` for `T`. The coins'
-- independence: `EndToEnd/ZK/PcsCoins.lean` (`StateIndep`), `ZK5End.AdaptGlueT` (`run_swap`), `E2ECompleteness`
-- (`run_lazy_of_coinsOnly`); WP-Q's honest algebra (`honestClaims5_end`).
import ZK5End.StepWTFlagWRom
import ZK5End.StepReveal

/-!
# `FlagW2`, discharged

`W`'s bad opening in the world `false, true` (`flagW2`): `T`'s commitment is simulated (`simCommit`: fresh chain
answers `ys`, the levels over their digests, the out-of-domain point). **`flagW2_le_phiW`**: it is at most the flag
of `phiW` (the coins, the chain answers drawn first (`run_swap`), then `psiWG`), and `psiWG` for given coins is the
two-call run `flagRunW` (`psiWG_flagRunW`), so **`flagW2_goodW`**: `FlagW2 goodW δT` given `WiringCheck5`.
-/

open OracleComp OracleSpec
open LeanVM LeanVM.Rpm LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
open LeanVM.Prover (Tree levelsWithHash levelsM)
open PcsQuotient PcsQuotient.Domain PcsQuotient.Transcript PcsQuotient5 V5zCore
open E2ECompleteness.Pcs (startWithH squeezeWithH commitmentWithH simulateQ_commitmentWithH oodPointWithH in3)
open PcsQuotient.EndToEnd (StateIndep)
open Common (RandomPermutationOracles queryPermutation runWithRandomPermutation lazyRandomPermutationOracles)
open scoped ENNReal

set_option autoImplicit false

attribute [local irreducible] PcsQuotient.membershipBuilder

namespace V5z.StepWT

noncomputable section

/-! ### The run after the coins, generic -/

section Generic

variable (good : List E → Prop) (c : HalfCircuit) (stmt : Statement) (cells₀ : Array K) (rc : RunCoins)
  (Wt : Array K) (tdF : E → Option MaskKer.TData) (Tt : MaskKer.TData → Array K) (vF : E → (Fin 4 → E) × E × E)
  (ys : Array (Array KeccakState))

/-- **`W`'s flag run after the coins**, Keccak-256 a call, `T`'s commitment simulated over `ys`. -/
def psiWGH : OracleComp KeccakCalls Bool := do
  let (_, idx) ← commitmentWithH callKeccak256 c.cellVars c.wiringTable5
  let cells := padCells c cells₀ rc
  let (uC, vC) := columnCoeffs c cells
  let (_, wCom) ← commitmentWithH callKeccak256 (c.cellVars + 2) (witnessTable5 uC vC rc)
  let e ← preTH callKeccak256 c stmt idx cells uC vC wCom
  match e with
  | none => pure false
  | some (pt, dt) => do
    let levels ← levelsWithHash callKeccak256 (height tLayout.n) (tDigests ys)
    let root : Digest := (levels.toArray.getD (height tLayout.n) #[]).getD 0 default
    let z ← oodPointWithH callKeccak256 tLayout.n root
    let e₁ ← midTH callKeccak256 c stmt idx uC vC wCom pt ⟨root, tableEval (Tt dt) z⟩
    match e₁ with
    | none => pure false
    | some (_, rd) => pure (badW good (witnessTable5 uC vC rc) wCom rd.commitments.witness rd.claims.witness)

/-- The part before `T`'s commitment, packed. -/
def preWX : OracleComp RandomPermutationOracles
    (Option (Commitment × Array K × Array K × Commitment × PreT × MaskKer.TData)) := do
  let (_, idx) ← commitmentWith queryPermutation c.cellVars c.wiringTable5
  let cells := padCells c cells₀ rc
  let (uC, vC) := columnCoeffs c cells
  let (_, wCom) ← commitmentWith queryPermutation (c.cellVars + 2) (witnessTable5 uC vC rc)
  let e ← preT queryPermutation c stmt idx cells uC vC wCom
  match e with
  | none => pure none
  | some (pt, dt) => pure (some (idx, uC, vC, wCom, pt, dt))

/-- The part from `T`'s simulated commitment. -/
def tailWX (v : Commitment × Array K × Array K × Commitment × PreT × MaskKer.TData) :
    OracleComp RandomPermutationOracles Bool := do
  let levels ← levelsM queryPermutation (height tLayout.n) (tDigests ys)
  let root : Digest := (levels.toArray.getD (height tLayout.n) #[]).getD 0 default
  let z ← oodPointWith queryPermutation tLayout.n root
  let e₁ ← midT queryPermutation c stmt v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 ⟨root, tableEval (Tt v.2.2.2.2.2) z⟩
  match e₁ with
  | none => pure false
  | some (_, rd) => pure (badW good (witnessTable5 v.2.1 v.2.2.1 rc) v.2.2.2.1 rd.commitments.witness
      rd.claims.witness)

/-- **`W`'s flag run after the coins over `π`.** -/
def psiWG : OracleComp RandomPermutationOracles Bool :=
  preWX c stmt cells₀ rc >>= fun o ↦ match o with
    | none => pure false
    | some v => tailWX good c stmt rc Tt ys v

theorem psiWG_eq_simulateQ :
    psiWG good c stmt cells₀ rc Tt ys = simulateQ keccakCallsOverQueryPermutation (psiWGH good c stmt cells₀ rc Tt ys) := by
  unfold psiWG preWX psiWGH
  simp only [bind_assoc, simulateQ_bind, simulateQ_commitmentWithH,
    E2ECompleteness.Pcs.implH_keccakCallsOverQueryPermutation, E2ECompleteness.Pcs.commitmentWith_eqH]
  refine bind_congr fun x ↦ ?_
  rcases x with ⟨it, idx⟩
  dsimp only
  try simp only [bind_assoc, simulateQ_bind, simulateQ_commitmentWithH,
    E2ECompleteness.Pcs.implH_keccakCallsOverQueryPermutation]
  refine bind_congr fun y ↦ ?_
  rcases y with ⟨wt, wc⟩
  dsimp only
  try simp only [bind_assoc, simulateQ_bind]
  rw [simulateQ_preTH, E2ECompleteness.Pcs.implH_keccakCallsOverQueryPermutation, preT_eqH]
  refine bind_congr fun e ↦ ?_
  rcases e with _ | ⟨pt, dt⟩
  · simp only [pure_bind, simulateQ_pure]
  · simp only [pure_bind, tailWX, simulateQ_bind, LeanVM.Protocol.Compile.simulateQ_levelsM,
      E2ECompleteness.Pcs.simulateQ_oodPointWithH, E2ECompleteness.Pcs.implH_keccakCallsOverQueryPermutation,
      LeanVM.Prover.levelsM_eq_withHash, E2ECompleteness.Pcs.oodPointWith_eqH]
    refine bind_congr fun lv ↦ bind_congr fun z ↦ ?_
    rw [simulateQ_midTH, E2ECompleteness.Pcs.implH_keccakCallsOverQueryPermutation, midT_eqH]
    refine bind_congr fun o ↦ ?_
    rcases o with _ | ⟨_, rd⟩ <;> simp only [simulateQ_pure]

theorem psiWGH_eq
    (hW : witnessTable5 (columnCoeffs c (padCells c cells₀ rc)).1 (columnCoeffs c (padCells c cells₀ rc)).2 rc = Wt)
    (htd : ∀ α : E, tableData (2 ^ (c.cellVars - 1))
      (quotientRaw c stmt (padCells c cells₀ rc) (columnCoeffs c (padCells c cells₀ rc)).1
        (columnCoeffs c (padCells c cells₀ rc)).2 (hCoeffs c (padCells c cells₀ rc) α) α).1
      (quotientRaw c stmt (padCells c cells₀ rc) (columnCoeffs c (padCells c cells₀ rc)).1
        (columnCoeffs c (padCells c cells₀ rc)).2 (hCoeffs c (padCells c cells₀ rc) α) α).2
      (hCoeffs c (padCells c cells₀ rc) α)
      (c.sigmaCoeffs.1.getD (2 ^ (c.cellVars - 1) - 1) 0 * c.sigmaCoeffs.2.getD (2 ^ (c.cellVars - 1) - 1) 0) =
        tdF α)
    (hV : ∀ s, valuesAt5 c (columnCoeffs c (padCells c cells₀ rc)).1 (columnCoeffs c (padCells c cells₀ rc)).2 s =
      vF s) :
    psiWGH good c stmt cells₀ rc Tt ys = (·.1) <$> flagRunWG good c stmt Wt tdF Tt vF ys := by
  simp only [psiWGH, flagRunWG, stagedV, stageAG', stageBWG, stageBW0, flagCWG, proofOfW, preTH, midTH,
    startWithH, squeezeWithH, bind_assoc, pure_bind, map_bind, hW, htd, hV]
  simp only [in3, Chain.absorbCommitment, Chain.absorb, CommitmentScalars.stream, List.nil_append,
    List.cons_append]
  refine bind_congr fun _ ↦ bind_congr fun _ ↦ bind_congr fun _ ↦ bind_congr fun s₁ ↦ ?_
  rcases tdF (challengeOf s₁) with _ | dt
  · simp
  simp only [bind_assoc, pure_bind, map_bind, map_pure, Option.map_some]
  refine bind_congr fun _ ↦ bind_congr fun _ ↦ bind_congr fun _ ↦ bind_congr fun o ↦ ?_
  rcases o with _ | r <;> simp

end Generic

/-! ### The chain answers' independence -/

theorem indep_coinState :
    StateIndep (liftSim coinState) (simulateQ PcsQuotient.EndToEnd.coinsOf coinState) := by
  simp only [liftSim, coinState, simulateQ_bind, simulateQ_list_mapM, simulateQ_pure]
  exact (StateIndep.mapM' _ _ (fun _ ↦ PcsQuotient.EndToEnd.indep_coinWord progOracle prog_coin) _).bind'
    fun _ ↦ StateIndep.pure' _

theorem indep_sampleYs (N : ℕ) :
    StateIndep (liftSim (sampleYs N)) (simulateQ PcsQuotient.EndToEnd.coinsOf (sampleYs N)) := by
  have h := indep_coinState
  simp only [liftSim, coinState] at h
  simp only [liftSim, sampleYs, simulateQ_bind, simulateQ_list_mapM, simulateQ_pure]
  exact (StateIndep.mapM' _ _ (fun _ ↦ StateIndep.mapM' _ _ (fun _ ↦ by
    simp only [coinState, simulateQ_bind, simulateQ_list_mapM, simulateQ_pure]; exact h) _) _).bind'
    fun _ ↦ StateIndep.pure' _

/-! ### `W`'s flag in the hybrid world -/

/-- The number of `T`'s simulated leaves. -/
def nT : ℕ := 2 ^ height tLayout.n

/-- The run's coins in the hybrid world, as `psiWG` takes them. -/
abbrev rcW (pad : Fin padRows → K × K × K) (mW : Fin wLayout.maskDim → K) (mT : Fin tLayout.maskDim → K) :
    RunCoins := RunCoins.ofCoins5 ⟨pad, mW, mT⟩

/-- `T`'s table of its data at the run's coins. -/
abbrev ttW (rc : RunCoins) : MaskKer.TData → Array K := fun dt ↦ MaskKer.embed circuit5.cellVars dt rc

/-- **`W`'s flag run over `π`, the chain answers drawn where `T` is committed.** -/
def phiWmid (good : List E → Prop) (stmt : Statement) (w : Secret) : OracleComp RandomPermutationOracles Bool :=
  preW₀ >>= fun pad ↦ sampleWords wLayout.maskDim >>= fun mW ↦ sampleWords tLayout.maskDim >>= fun mT ↦
    preWX circuit5 stmt (cells5 w) (rcW pad mW mT) >>= fun o ↦ match o with
      | none => pure false
      | some v => sampleYs (2 ^ height tLayout.n) >>= fun ys ↦ tailWX good circuit5 stmt (rcW pad mW mT) (ttW (rcW pad mW mT)) ys v

/-- **`W`'s flag run over `π`, the chain answers drawn with the coins.** -/
def phiW (good : List E → Prop) (stmt : Statement) (w : Secret) : OracleComp RandomPermutationOracles Bool :=
  preW₀ >>= fun pad ↦ sampleWords wLayout.maskDim >>= fun mW ↦ sampleWords tLayout.maskDim >>= fun mT ↦
    sampleYs (2 ^ height tLayout.n) >>= fun ys ↦ psiWG good circuit5 stmt (cells5 w) (rcW pad mW mT) (ttW (rcW pad mW mT)) ys

set_option maxRecDepth 8000 in
/-- **`W`'s bad opening is at most the flag of `phiWmid`.** -/
theorem flagW2_le_mid (good : List E → Prop) (stmt : Statement) (w : Secret) (D : Distinguisher5) :
    Pr{let b ← flagW2 good stmt w D}[b = true] ≤
      Pr{let b ← (simulateQ progOracle (phiWmid good stmt w)).run' simS₀}[b = true] := by
  unfold flagW2 flagExpW2 phiWmid
  simp only [hybPcs_commit_oneW, hybPcs_commit_oneT, liftSim, simulateQ_bind]
  refine prT_mono _ _ _ (fun pad s ↦ ?_) _
  refine prT_mono _ _ _ (fun mW s ↦ ?_) _
  unfold preW₁ preWX
  simp only [simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]
  refine prT_mono _ _ _ (fun mT s ↦ ?_) _
  rw [show simulateQ progOracle (commitmentWith queryPermutation circuit5.cellVars circuit5.wiringTable5) = _ from
    commitmentWith_hom (simHom progOracle) queryPermutation _ _]
  refine prT_mono _ _ _ (fun x s ↦ ?_) _
  rcases x with ⟨it, idx⟩
  dsimp only
  rw [padCells_coins pad 0 mW mT, ← witnessTable5_eq _ _ (size_columnCoeffs _) pad mW mT, oneCommit_false,
    bind_map_left, show circuit5.cellVars + 2 = wLayout.n from rfl,
    show simulateQ progOracle (commitmentWith queryPermutation wLayout.n _) = _ from
      commitmentWith_hom (simHom progOracle) queryPermutation _ _]
  refine prT_mono _ _ _ (fun y s ↦ ?_) _
  rcases y with ⟨wt, wc⟩
  dsimp only
  rw [liftSim_midW₁, show simulateQ progOracle (preT queryPermutation circuit5 stmt _ _ _ _ wc) = _ from
    preT_hom queryPermutation (simHom progOracle) _ _ _ _ _ _ _]
  simp only [bind_assoc]
  refine prT_mono _ _ _ (fun e s ↦ ?_) _
  rcases e with _ | ⟨pt, dt⟩
  · simp only [bind_assoc, pure_bind, simulateQ_pure]
    exact (prT_bind_le _ _ (fun _ s ↦ (prT_pure_false s).le) s).trans zero_le
  · simp only [pure_bind, simulateQ_bind, tailWX]
    rw [embed_coinsW _ dt pad 0 mW mT]
    simp only [oneCommit, if_true, simCommit, bind_assoc, liftSim, pure_bind, simulateQ_pure, simulateQ_bind,
      tDigests]
    generalize 2 ^ height tLayout.n = N
    refine prT_mono _ _ _ (fun ys s ↦ ?_) _
    rw [show simulateQ progOracle (levelsM queryPermutation (height tLayout.n) _) = _ from
      levelsM_hom (simHom progOracle) queryPermutation _ _]
    refine prT_mono _ _ _ (fun lv s ↦ ?_) _
    rw [show simulateQ progOracle (oodPointWith queryPermutation tLayout.n _) = _ from
      oodPointWith_hom (simHom progOracle) queryPermutation _ _]
    refine prT_mono _ _ _ (fun z s ↦ ?_) _
    try simp only [pure_bind]
    rw [liftSim_midW₂, show simulateQ progOracle (midT queryPermutation circuit5 stmt _ _ _ _ _ _) = _ from
      midT_hom queryPermutation (simHom progOracle) _ _ _ _ _ _ _ _]
    simp only [bind_assoc]
    refine prT_mono _ _ _ (fun o s ↦ ?_) _
    rcases o with _ | ⟨proof, rd⟩
    · simp only [bind_assoc, pure_bind, simulateQ_pure]
      exact (prT_bind_le _ _ (fun _ s ↦ (prT_pure_false s).le) s).trans zero_le
    · simp only [pure_bind, simulateQ_pure]
      exact le_rfl

/-- **The chain answers drawn first**: `T`'s simulated commitment's coins are independent of the run before it
(`run_swap`). -/
theorem mid_le_phiW (good : List E → Prop) (stmt : Statement) (w : Secret) :
    Pr{let b ← (simulateQ progOracle (phiWmid good stmt w)).run' simS₀}[b = true] ≤
      Pr{let b ← (simulateQ progOracle (phiW good stmt w)).run' simS₀}[b = true] := by
  unfold phiWmid phiW psiWG
  simp only [simulateQ_bind]
  refine prT_mono _ _ _ (fun pad s ↦ ?_) _
  refine prT_mono _ _ _ (fun mW s ↦ ?_) _
  refine prT_mono _ _ _ (fun mT s ↦ ?_) _
  generalize 2 ^ height tLayout.n = N
  refine le_trans (prT_mono _ _ (fun o ↦ simulateQ progOracle (sampleYs N) >>= fun ys ↦
      simulateQ progOracle (match o with
        | none => pure false
        | some v => tailWX good circuit5 stmt (rcW pad mW mT) (ttW (rcW pad mW mT)) ys v)) (fun o s ↦ ?_) s) ?_
  · rcases o with _ | v
    · simp only [simulateQ_pure]
      exact (prT_pure_false s).le.trans zero_le
    · simp only [simulateQ_bind]
      exact le_rfl
  · have hi : StateIndep (simulateQ progOracle (sampleYs N))
        (simulateQ PcsQuotient.EndToEnd.coinsOf (sampleYs N)) := indep_sampleYs N
    have h := run_swap hi (simulateQ progOracle (preWX circuit5 stmt (cells5 w) (rcW pad mW mT)))
      (fun ys o ↦ simulateQ progOracle (match o with
        | none => pure false
        | some v => tailWX good circuit5 stmt (rcW pad mW mT) (ttW (rcW pad mW mT)) ys v)) s
    rw [StateT.run'_eq, StateT.run'_eq, prEvent_map, prEvent_map, ← h.prEvent_eq]

/-- The coins of `W`'s flag run, the chain answers included. -/
def coinsW : OracleComp RandomPermutationOracles
    (((Fin padRows → K × K × K) × (Fin wLayout.maskDim → K) × (Fin tLayout.maskDim → K)) ×
      Array (Array KeccakState)) := do
  let x ← sampleWords padRows
  let y ← sampleWords padRows
  let c ← sampleWords padRows
  let mW ← sampleWords wLayout.maskDim
  let mT ← sampleWords tLayout.maskDim
  let ys ← sampleYs (2 ^ height tLayout.n)
  return ((fun k ↦ (x k, y k, c k), mW, mT), ys)

attribute [irreducible] coinsW

theorem coinsOnly_coinState : E2ECompleteness.Pcs.CoinsOnly coinState := by
  unfold coinState
  exact E2ECompleteness.Pcs.CoinsOnly.bind
    (E2ECompleteness.Pcs.coinsOnly_mapM _ (fun _ ↦ E2ECompleteness.Pcs.coinsOnly_coinWord) _)
    fun _ ↦ E2ECompleteness.Pcs.coinsOnly_pure _

theorem coinsOnly_sampleYs (N : ℕ) : E2ECompleteness.Pcs.CoinsOnly (sampleYs N) := by
  unfold sampleYs
  exact E2ECompleteness.Pcs.CoinsOnly.bind
    (E2ECompleteness.Pcs.coinsOnly_mapM _ (fun _ ↦ E2ECompleteness.Pcs.coinsOnly_mapM _
      (fun _ ↦ coinsOnly_coinState) _) _)
    fun _ ↦ E2ECompleteness.Pcs.coinsOnly_pure _

theorem coinsOnly_coinsW : E2ECompleteness.Pcs.CoinsOnly coinsW := by
  unfold coinsW
  generalize padRows = n
  generalize wLayout.maskDim = m
  generalize tLayout.maskDim = l
  generalize 2 ^ height tLayout.n = N
  exact .bind (coinsOnly_sampleWords _) fun _ ↦ .bind (coinsOnly_sampleWords _) fun _ ↦
    .bind (coinsOnly_sampleWords _) fun _ ↦ .bind (coinsOnly_sampleWords _) fun _ ↦
      .bind (coinsOnly_sampleWords _) fun _ ↦ .bind (coinsOnly_sampleYs _) fun _ ↦
        E2ECompleteness.Pcs.coinsOnly_pure _

theorem phiW_eq (good : List E → Prop) (stmt : Statement) (w : Secret) :
    phiW good stmt w = coinsW >>= fun cy ↦
      psiWG good circuit5 stmt (cells5 w) (rcW cy.1.1 cy.1.2.1 cy.1.2.2) (ttW (rcW cy.1.1 cy.1.2.1 cy.1.2.2)) cy.2 := by
  unfold phiW coinsW preW₀
  simp only [bind_assoc, pure_bind]

theorem runWithRandomPermutation_phiW (good : List E → Prop) (stmt : Statement) (w : Secret) :
    runWithRandomPermutation (phiW good stmt w) = runWithRandomPermutation coinsW >>= fun cy ↦
      runWithRandomPermutation (psiWG good circuit5 stmt (cells5 w) (rcW cy.1.1 cy.1.2.1 cy.1.2.2)
        (ttW (rcW cy.1.1 cy.1.2.1 cy.1.2.2)) cy.2) := by
  rw [phiW_eq]
  unfold runWithRandomPermutation
  rw [simulateQ_bind, StateT.run'_eq, StateT.run_bind,
    E2ECompleteness.Pcs.run_lazy_of_coinsOnly _ coinsOnly_coinsW [], bind_map_left, map_bind]
  rfl

theorem psiWG_flagRunW (good : List E → Prop) (stmt : Statement) (w : Secret) (pad : Fin padRows → K × K × K)
    (mW : Fin wLayout.maskDim → K) (mT : Fin tLayout.maskDim → K) (ys : Array (Array KeccakState)) :
    psiWG good circuit5 stmt (cells5 w) (rcW pad mW mT) (ttW (rcW pad mW mT)) ys =
      simulateQ keccakCallsOverQueryPermutation ((·.1) <$> flagRunW good stmt w ⟨pad, mW, mT⟩ ys) := by
  rw [show circuit5 = hc5 from rfl, psiWG_eq_simulateQ]
  congr 1
  refine (psiWGH_eq good hc5 stmt (cells5 w) _ (honestW w ⟨pad, mW, mT⟩) (honestTData stmt w ⟨pad, mW, mT⟩) _
    (honestVals w ⟨pad, mW, mT⟩) ys rfl (fun α ↦ ?_) (fun s ↦ rfl)).trans rfl
  rw [Accept5.hc5_cellVars]
  rfl

/-! ### `FlagW2` -/

/-- **`FlagW2 good δT`**, for every `good` met at `W`'s claim off `s ∈ K`, given WP-Q's evaluated check. -/
theorem flagW2_of_goodW (hW : C5.WiringCheck5) {good : List E → Prop} (hG : GoodW good) : FlagW2 good δT := by
  intro stmt w hrel D
  refine ((flagW2_le_mid good stmt w D).trans (mid_le_phiW good stmt w)).trans ?_
  rw [← runWithRandomPermutation_eq, runWithRandomPermutation_phiW]
  refine prEvent_bind_le_of_forall_le _ _ _ fun cy ↦ ?_
  rw [psiWG_flagRunW]
  unfold runWithRandomPermutation
  rw [simulateQ_map, simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map,
    simulateQ_lazy_keccakCallsOverQueryPermutation, prEvent_map]
  have hb := prEvent_flagRunW_le (honestClaims5_end hW) C5.card_badS_le hG hrel ⟨cy.1.1, cy.1.2.1, cy.1.2.2⟩ cy.2
  rw [StateT.run'_eq, prEvent_map] at hb
  refine hb.trans ?_
  unfold δT
  gcongr
  exact_mod_cast C5.card_alphaBad_le hW

/-- **`good` at the deployed `goodW`** (`claims_good`). -/
theorem goodW_goodW : GoodW goodW := by
  intro stmt α s c0 c23 r vals nU nV cl h hs
  rw [Accept5.hc5_logRows] at h
  exact (claims_good (stmt := stmt) h hs).1

/-- **`FlagW2 goodW δT`**, given WP-Q's evaluated check `WiringCheck5`. -/
theorem flagW2_goodW (hW : C5.WiringCheck5) : FlagW2 goodW δT := flagW2_of_goodW hW goodW_goodW

end

end V5z.StepWT
