-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here: `W`'s environment carrying `T`'s bad opening, in the world `true, true`, as the hybrid's challenge
-- phase (`phaseProg5`, after `StepRevealProg.hybrid_prove_eq` and `StepWTW2.hyb5_body_eqW2`) then `flagFinH`.
import ZK5End.PreFlagH
import ZK5End.PrePhase

/-!
# The flag of the world `true, true` as the hybrid's phase

* **`flagWF_eq`**: `flagWF goodW' goodT' simW A D` is the pre-proof phase's run, then `bodyWF` at its output.
* **`bodyWF_le`**: in the world `true, true`, inside the relation, `bodyWF`'s flag is at most that of the hybrid's
  challenge phase (`phaseProg5`, the reveal queries answered by the prover's scalars `revG5`), then `flagFinH`: the
  same calls in the same order (the coins, the index, `W`'s simulated commitment and its table's answer, `α`, `T`'s
  data, `T`'s simulated commitment and answer, `s`, the values, the reduction); where the prover stops the
  environment calls the distinguisher and returns `false`.
-/

open OracleComp OracleSpec Common
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient.Transcript PcsQuotient5 V5zCore
open PcsQuotient.EndToEnd (StateIndep RProg)
open scoped ENNReal

set_option autoImplicit false

attribute [local irreducible] PcsQuotient.membershipBuilder

namespace V5z.StepWT

noncomputable section

variable {σ : Type}

/-- **`flagWF`'s run after the pre-proof phase**, at its output `x`. -/
def bodyWF (goodW' goodT' : List E → Prop) (simW : Bool) (D : σ → Distinguisher5) (x : PX σ) :
    StateT SimState ProbComp Bool := do
  let pad ← liftSim preW₀
  let r ← liftSim (sampleWords wLayout.maskDim)
  let e ← liftSim (preWP₁ (x, pad))
  match e with
  | .inl _ => pure false
  | .inr (st₁, Dw) => do
    let table := (wLayout.table Dw r).toArray
    let pW ← (hybPcs simW true).commit wLayout.n table
    let e₁ ← liftSim (midWF₁ D st₁ pW.2)
    match e₁ with
    | .inl _ => pure false
    | .inr (st₂, tt) => do
      let pT ← (hybPcs simW true).commit tLayout.n tt
      let e₂ ← liftSim (midWF₂ goodT' D st₂ pT.2)
      match e₂ with
      | .inl _ => pure false
      | .inr (_, cW, clW) => pure (BadOpen goodW' table pW.2 cW clW)

theorem flagWF_eq (goodW' goodT' : List E → Prop) (simW : Bool) (A : PreAdv5 σ) (D : σ → Distinguisher5) :
    flagWF goodW' goodT' simW A D = (liftSim A >>= bodyWF goodW' goodT' simW D).run' simS₀ := by
  unfold flagWF flagExpW2 bodyWF preWP₀
  refine congrArg (fun y : StateT SimState ProbComp Bool ↦ y.run' simS₀) ?_
  simp only [liftSim, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]
  refine bind_congr fun x ↦ bind_congr fun pad ↦ bind_congr fun r ↦ bind_congr fun e ↦ ?_
  rcases e with b | ⟨st₁, Dw⟩
  · rfl
  refine bind_congr fun pW ↦ bind_congr fun e₁ ↦ ?_
  rcases e₁ with b | ⟨st₂, tt⟩
  · rfl
  refine bind_congr fun pT ↦ bind_congr fun e₂ ↦ ?_
  rcases e₂ with b | ⟨st₃, cW, clW⟩ <;> rfl

/-- The hybrid's phase, then the flag, from the coins. -/
def phaseFlag (goodW' goodT' : List E → Prop) (stmt : Statement) (w : Secret) : StateT SimState ProbComp Bool :=
  liftSim sampleCoins5 >>= fun coins ↦
    RProg.interp (fun q ↦ (pure (revG5 stmt w coins q) : StateT SimState ProbComp E)) (phaseProg5 circuit5 stmt) >>=
      flagFinH goodW' goodT' stmt w coins

theorem revG5_oodW (stmt : Statement) (w : Secret) (coins : Coins5) (z : List E) :
    revG5 stmt w coins (.oodW z) =
      tableEval (witnessTable5 (colsOf circuit5 (cells5 w) (RunCoins.ofCoins5 coins)).1
        (colsOf circuit5 (cells5 w) (RunCoins.ofCoins5 coins)).2 (RunCoins.ofCoins5 coins)) z := rfl

/-- `W`'s table's answer is the prover's revealed scalar. -/
theorem tableEval_W (stmt : Statement) (w : Secret) (pad : Fin padRows → K × K × K) (mW : Fin wLayout.maskDim → K)
    (mT : Fin tLayout.maskDim → K) (z : List E) :
    tableEval (wLayout.table (dataW (columnCoeffs circuit5 (padCells circuit5 (cells5 w)
      (RunCoins.ofCoins5 ⟨pad, 0, mT⟩))).1 (columnCoeffs circuit5 (padCells circuit5 (cells5 w)
      (RunCoins.ofCoins5 ⟨pad, 0, mT⟩))).2) mW).toArray z = revG5 stmt w ⟨pad, mW, mT⟩ (.oodW z) := by
  rw [revG5_oodW, padCells_coins pad 0 mW mT, ← witnessTable5_eq _ _ (size_columnCoeffs _) pad mW mT]
  rfl

/-- **The hybrid's phase with pure answers, unfolded** (a free circuit `c`, nothing of the deployed one unfolded). -/
theorem interp_phase_pure (c : HalfCircuit) (stmt : Statement) (g : Rev5 → E) :
    RProg.interp (fun q ↦ (pure (g q) : StateT SimState ProbComp E)) (phaseProg5 c stmt) = (do
      let ix ← commitmentWith simPerm c.cellVars c.wiringTable5
      let pW ← simCommitPre (c.cellVars + 2)
      let ch ← Chain.startWith simPerm (label5 ix.2 stmt)
      let pα ← (ch.absorbCommitment (CommitmentScalars.of ⟨pW.root, g (.oodW pW.z)⟩)).squeezeWith simPerm
      if denom5 c stmt pα.1 = 0 then pure ⟨ix.1, ix.2, pW, g (.oodW pW.z), pα.1, none⟩ else do
        let pT ← simCommitPre (c.cellVars + 4)
        let ps ← (pα.2.absorbCommitment (CommitmentScalars.of ⟨pT.root, g (.oodT pα.1 pT.z)⟩)).squeezeWith simPerm
        pure ⟨ix.1, ix.2, pW, g (.oodW pW.z), pα.1, some (pT, g (.oodT pα.1 pT.z), ps.1,
          ![g (.value 0 ps.1), g (.value 1 ps.1), g (.value 2 ps.1), g (.value 3 ps.1)])⟩) := by
  simp only [phaseProg5, RProg.interp, interp_ite, pure_bind]

/-- `T`'s data at `α` from the prover's arrays (`preT`'s, `revAns5`'s). -/
def tDataC (c : HalfCircuit) (stmt : Statement) (cells uC vC : Array K) (α : E) : Option MaskKer.TData :=
  tableData (2 ^ (c.cellVars - 1)) (quotientRaw c stmt cells uC vC (hCoeffs c cells α) α).1
    (quotientRaw c stmt cells uC vC (hCoeffs c cells α) α).2 (hCoeffs c cells α) (bTop c)

/-- **`preT` over the simulator's `π`, unfolded** (a free circuit). -/
theorem preT_eq (c : HalfCircuit) (stmt : Statement) (index : Commitment) (cells uC vC : Array K)
    (wCom : Commitment) :
    preT simPerm c stmt index cells uC vC wCom =
      Chain.startWith simPerm (label5 index stmt) >>= fun ch ↦
        (ch.absorbCommitment (CommitmentScalars.of wCom)).squeezeWith simPerm >>= fun pα ↦
          pure ((tDataC c stmt cells uC vC pα.1).map fun dt ↦ ((⟨pα.2, pα.1⟩ : PreT), dt)) := by
  unfold preT tDataC bTop
  refine bind_congr fun ch ↦ bind_congr fun pα ↦ ?_
  rcases pα with ⟨α, ch'⟩
  dsimp only
  split
  next dt hdt => rw [hdt]; rfl
  next hn =>
    rw [Option.eq_none_iff_forall_ne_some.2 hn]
    rfl

/-- **`midT` over the simulator's `π`, unfolded** (a free circuit). -/
theorem midT_eq (c : HalfCircuit) (stmt : Statement) (index : Commitment) (uC vC : Array K) (wCom : Commitment)
    (st : PreT) (tCom : Commitment) :
    midT simPerm c stmt index uC vC wCom st tCom =
      ((⟨st.ch.state, []⟩ : Chain).absorbCommitment (CommitmentScalars.of tCom)).squeezeWith simPerm >>= fun ps ↦
        reduceWith5 simPerm c.logRows index stmt ⟨CommitmentScalars.of wCom, CommitmentScalars.of tCom,
          (valuesAt5 c uC vC ps.1).1, (valuesAt5 c uC vC ps.1).2.1, (valuesAt5 c uC vC ps.1).2.2⟩ >>= fun r ↦
          pure (r.map fun r ↦ ((⟨CommitmentScalars.of wCom, CommitmentScalars.of tCom,
            (valuesAt5 c uC vC ps.1).1, (valuesAt5 c uC vC ps.1).2.1, (valuesAt5 c uC vC ps.1).2.2⟩ :
              V5zCore.ReductionProof5), r)) := by
  unfold midT
  refine bind_congr fun ps ↦ ?_
  rcases ps with ⟨s, ch⟩
  dsimp only
  refine bind_congr fun r ↦ ?_
  rcases r with _ | r <;> rfl

theorem revAns5_oodT (c : HalfCircuit) (stmt : Statement) (cells₀ : Array K) (coins : RunCoins) (α : E)
    (z : List E) :
    revAns5 c stmt cells₀ coins (.oodT α z) =
      ((tDataC c stmt (padCells c cells₀ coins) (colsOf c cells₀ coins).1 (colsOf c cells₀ coins).2 α).elim 0
        fun dt ↦ tableEval (MaskKer.embed c.cellVars dt coins) z) := by
  unfold revAns5 tDataC
  dsimp only
  split
  next dt hdt => rw [hdt]; rfl
  next hn => rw [hn]; rfl

theorem revG5_oodT (stmt : Statement) (w : Secret) (coins : Coins5) (α : E) (z : List E) :
    revG5 stmt w coins (.oodT α z) =
      ((tDataC circuit5 stmt (padCells circuit5 (cells5 w) (RunCoins.ofCoins5 coins))
          (colsOf circuit5 (cells5 w) (RunCoins.ofCoins5 coins)).1
          (colsOf circuit5 (cells5 w) (RunCoins.ofCoins5 coins)).2 α).elim 0
        fun dt ↦ tableEval (MaskKer.embed circuit5.cellVars dt (RunCoins.ofCoins5 coins)) z) :=
  revAns5_oodT circuit5 stmt (cells5 w) (RunCoins.ofCoins5 coins) α z

/-- `T`'s table's answer is the prover's revealed scalar, where `T`'s data exists. -/
theorem tableEval_T (stmt : Statement) (w : Secret) (pad : Fin padRows → K × K × K) (mW : Fin wLayout.maskDim → K)
    (mT : Fin tLayout.maskDim → K) (α : E) (z : List E) {dt : MaskKer.TData}
    (hdt : tDataC circuit5 stmt (padCells circuit5 (cells5 w) (RunCoins.ofCoins5 ⟨pad, 0, mT⟩))
      (columnCoeffs circuit5 (padCells circuit5 (cells5 w) (RunCoins.ofCoins5 ⟨pad, 0, mT⟩))).1
      (columnCoeffs circuit5 (padCells circuit5 (cells5 w) (RunCoins.ofCoins5 ⟨pad, 0, mT⟩))).2 α = some dt) :
    tableEval (MaskKer.embed circuit5.cellVars dt (RunCoins.ofCoins5 ⟨pad, 0, mT⟩)) z =
      revG5 stmt w ⟨pad, mW, mT⟩ (.oodT α z) := by
  rw [revG5_oodT, show colsOf circuit5 (cells5 w) (RunCoins.ofCoins5 ⟨pad, mW, mT⟩) =
    columnCoeffs circuit5 (padCells circuit5 (cells5 w) (RunCoins.ofCoins5 ⟨pad, mW, mT⟩)) from rfl,
    padCells_coins pad mW 0 mT, hdt, Option.elim_some, embed_coinsW _ dt pad mW 0 mT]

theorem revAns5_value (c : HalfCircuit) (stmt : Statement) (cells₀ : Array K) (coins : RunCoins) (j : Fin 4)
    (s : E) : revAns5 c stmt cells₀ coins (.value j s) = (valuesAt5 c (colsOf c cells₀ coins).1
      (colsOf c cells₀ coins).2 s).1 j := rfl

/-- The values at `s` are the prover's revealed scalars. -/
theorem vals_W (stmt : Statement) (w : Secret) (pad : Fin padRows → K × K × K) (mW : Fin wLayout.maskDim → K)
    (mT : Fin tLayout.maskDim → K) (s : E) :
    (valuesAt5 circuit5 (columnCoeffs circuit5 (padCells circuit5 (cells5 w) (RunCoins.ofCoins5 ⟨pad, 0, mT⟩))).1
      (columnCoeffs circuit5 (padCells circuit5 (cells5 w) (RunCoins.ofCoins5 ⟨pad, 0, mT⟩))).2 s).1 =
      ![revG5 stmt w ⟨pad, mW, mT⟩ (.value 0 s), revG5 stmt w ⟨pad, mW, mT⟩ (.value 1 s),
        revG5 stmt w ⟨pad, mW, mT⟩ (.value 2 s), revG5 stmt w ⟨pad, mW, mT⟩ (.value 3 s)] := by
  have h : ∀ j, revG5 stmt w ⟨pad, mW, mT⟩ (.value j s) =
      (valuesAt5 circuit5 (columnCoeffs circuit5 (padCells circuit5 (cells5 w) (RunCoins.ofCoins5 ⟨pad, 0, mT⟩))).1
        (columnCoeffs circuit5 (padCells circuit5 (cells5 w) (RunCoins.ofCoins5 ⟨pad, 0, mT⟩))).2 s).1 j := by
    intro j
    rw [show revG5 stmt w ⟨pad, mW, mT⟩ (.value j s) = revAns5 circuit5 stmt (cells5 w)
      (RunCoins.ofCoins5 ⟨pad, mW, mT⟩) (.value j s) from rfl, revAns5_value,
      show colsOf circuit5 (cells5 w) (RunCoins.ofCoins5 ⟨pad, mW, mT⟩) =
        columnCoeffs circuit5 (padCells circuit5 (cells5 w) (RunCoins.ofCoins5 ⟨pad, mW, mT⟩)) from rfl,
      padCells_coins pad mW 0 mT]
  rw [h 0, h 1, h 2, h 3]
  exact (vals_eta _).symm

/-- `tDataH` is `tDataC` at the coins. -/
theorem tDataH_eqC (stmt : Statement) (w : Secret) (pad : Fin padRows → K × K × K) (mW : Fin wLayout.maskDim → K)
    (mT : Fin tLayout.maskDim → K) (α : E) :
    tDataH stmt w ⟨pad, mW, mT⟩ α = tDataC circuit5 stmt (padCells circuit5 (cells5 w)
      (RunCoins.ofCoins5 ⟨pad, 0, mT⟩))
      (columnCoeffs circuit5 (padCells circuit5 (cells5 w) (RunCoins.ofCoins5 ⟨pad, 0, mT⟩))).1
      (columnCoeffs circuit5 (padCells circuit5 (cells5 w) (RunCoins.ofCoins5 ⟨pad, 0, mT⟩))).2 α := by
  unfold tDataH tDataC uvH cellsH
  rw [padCells_coins pad mW 0 mT]

theorem wTabH_W (w : Secret) (pad : Fin padRows → K × K × K) (mW : Fin wLayout.maskDim → K)
    (mT : Fin tLayout.maskDim → K) :
    wTabH w ⟨pad, mW, mT⟩ = (wLayout.table (dataW (columnCoeffs circuit5 (padCells circuit5 (cells5 w)
      (RunCoins.ofCoins5 ⟨pad, 0, mT⟩))).1 (columnCoeffs circuit5 (padCells circuit5 (cells5 w)
      (RunCoins.ofCoins5 ⟨pad, 0, mT⟩))).2) mW).toArray := by
  unfold wTabH uvH cellsH
  rw [padCells_coins pad mW 0 mT, witnessTable5_eq _ _ (size_columnCoeffs _) pad mW mT]

/-- **In the world `true, true`, inside the relation, `bodyWF`'s flag is at most the hybrid phase's.** -/
theorem bodyWF_le (goodW' goodT' : List E → Prop) (D : σ → Distinguisher5) (x : PX σ)
    (hR : Relation x.2.1 x.2.2) (s : SimState) :
    Pr{let b ← (bodyWF goodW' goodT' true D x).run' s}[b = true] ≤
      Pr{let b ← (phaseFlag goodW' goodT' x.2.1 x.2.2).run' s}[b = true] := by
  unfold bodyWF phaseFlag preWP₁
  simp only [hR, ↓reduceIte, interp_phase_pure]
  rw [sampleCoins5_eq]
  simp only [liftSim, simulateQ_bind, simulateQ_pure, simulateQ_map, bind_assoc, pure_bind]
  refine prT_mono _ _ _ (fun pad s ↦ ?_) _
  refine prT_mono _ _ _ (fun mW s ↦ ?_) _
  unfold preW₁
  simp only [simulateQ_bind, simulateQ_pure, map_bind, map_pure, bind_assoc, pure_bind, Sum.map_inr]
  refine prT_mono _ _ _ (fun mT s ↦ ?_) _
  rw [show simulateQ progOracle (commitmentWith queryPermutation circuit5.cellVars circuit5.wiringTable5) =
    commitmentWith simPerm circuit5.cellVars circuit5.wiringTable5 from
      commitmentWith_hom (simHom progOracle) queryPermutation _ _]
  refine prT_mono _ _ _ (fun ix s ↦ ?_) _
  rw [hybPcs_commit_oneW, show simCommitPre (circuit5.cellVars + 2) = simCommitPre wLayout.n by
    rw [cellVars_circuit5]; rfl]
  simp only [oneCommit, ↓reduceIte]
  rw [simCommit_eq]
  simp only [bind_assoc, pure_bind]
  refine prT_mono _ _ _ (fun pW s ↦ ?_) _
  rw [tableEval_W x.2.1 x.2.2 pad mW mT pW.z]
  unfold midWF₁
  rw [simulateQ_map, liftSim_midW₁, preT_eq]
  simp only [map_bind, bind_assoc, pure_bind]
  refine prT_mono _ _ _ (fun ch s ↦ ?_) _
  conv => rhs; rw [squeezeWith_bind_norm simPerm]
  refine prT_mono _ _ _ (fun pα s ↦ ?_) _
  dsimp only
  rcases hdt : tDataC circuit5 x.2.1 (padCells circuit5 (cells5 x.2.2) (RunCoins.ofCoins5 ⟨pad, 0, mT⟩))
      (columnCoeffs circuit5 (padCells circuit5 (cells5 x.2.2) (RunCoins.ofCoins5 ⟨pad, 0, mT⟩))).1
      (columnCoeffs circuit5 (padCells circuit5 (cells5 x.2.2) (RunCoins.ofCoins5 ⟨pad, 0, mT⟩))).2 pα.1 with
    _ | dt
  · -- the prover stops: the environment's verdict is `false`
    simp only [Option.map_none, map_bind, map_pure, Sum.map_inl, bind_assoc, pure_bind]
    exact (prT_bind_le _ _ (c := 0) (fun _ s ↦ (prT_pure_false s).le) s).trans zero_le
  have hd : ¬ denom5 circuit5 x.2.1 pα.1 = 0 := by
    intro h
    rw [← tableData_none_iff_denom5 circuit5 x.2.1
      (padCells circuit5 (cells5 x.2.2) (RunCoins.ofCoins5 ⟨pad, 0, mT⟩))
      (columnCoeffs circuit5 (padCells circuit5 (cells5 x.2.2) (RunCoins.ofCoins5 ⟨pad, 0, mT⟩))).1
      (columnCoeffs circuit5 (padCells circuit5 (cells5 x.2.2) (RunCoins.ofCoins5 ⟨pad, 0, mT⟩))).2
      (hCoeffs circuit5 (padCells circuit5 (cells5 x.2.2) (RunCoins.ofCoins5 ⟨pad, 0, mT⟩)) pα.1) pα.1] at h
    unfold tDataC bTop at hdt
    rw [h] at hdt
    cases hdt
  simp only [hd, ↓reduceIte, Option.map_some, map_pure, Sum.map_inr, pure_bind, bind_assoc]
  rw [hybPcs_commit_oneT, show simCommitPre (circuit5.cellVars + 4) = simCommitPre tLayout.n by
    rw [cellVars_circuit5]; rfl]
  simp only [oneCommit, ↓reduceIte]
  rw [simCommit_eq]
  simp only [bind_assoc, pure_bind]
  refine prT_mono _ _ _ (fun pT s ↦ ?_) _
  rw [tableEval_T x.2.1 x.2.2 pad mW mT pα.1 pT.z hdt]
  unfold midWF₂
  rw [simulateQ_map, liftSim_midW₂, midT_eq]
  simp only [map_bind, bind_assoc, pure_bind]
  try dsimp only
  refine prT_mono _ _ _ (fun ps s ↦ ?_) _
  rw [vals_W x.2.1 x.2.2 pad mW mT ps.1, valuesAt5_snd]
  unfold flagFinH
  try dsimp only
  rw [Option.elim_some]
  refine prT_mono _ _ _ (fun ro s ↦ ?_) _
  rcases ro with _ | r
  · simp only [Option.map_none, map_bind, map_pure, Sum.map_inl, bind_assoc, pure_bind]
    exact (prT_bind_le _ _ (c := 0) (fun _ s ↦ (prT_pure_false s).le) s).trans zero_le
  simp only [Option.map_some, map_pure, Sum.map_inr, pure_bind, Option.elim_some]
  refine le_of_eq (congrArg (fun b ↦ Pr{let y ← (pure b : StateT SimState ProbComp Bool).run' s}[y = true]) ?_)
  unfold badWT
  rw [tDataH_eqC, hdt, Option.elim_some, wTabH_W, embed_coinsW _ dt pad mW 0 mT]

end

end V5z.StepWT
