-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` §2(e), WP-P, `StepReveal`). The program with reveal queries is
-- `formal/EndToEnd/ZK/PcsTrace.lean`'s (`RProg`), as `ZK/PcsProc.lean` and `ZK/PcsEnd.lean` use it for the current
-- protocol; the model is leanerVM `mumbai`'s (6175f1a0, MIT OR Apache-2.0).
import ZK5End.Defs
import ZK.PcsCoins

/-!
# `StepReveal`, the program: the hybrid and the simulator as one program with six reveal queries

With both tables simulated (`hyb5 true true`), the honest prover's run differs from the simulator's only in six
scalars, **the revealed scalars**: `W`'s out-of-domain answer at `z_W`, `T`'s at `z_T` (its table built at `α`),
and `X, C, Y, V` at `s`. Everything else (the index, the simulated roots, the chain, the claims, the simulated
openings, the distinguisher) is the same computation of the transcript.

* **`fullProg5 stmt D`**: that computation as a program (`RProg`) with the six scalars as reveal queries (`Rev5`).
* **`hyb5_eq`**: the hybrid is the mixture over `Coins5` of the program answered by the prover's scalars
  (`revAns5`: the tables' answers and `valuesAt5`, functions of the coins and the witness).
* **`ideal5_eq`**: the simulator's experiment is the program answered by uniform draws.

**The `b` correction's denominator.** The prover stops (`none`) where `T`'s correction `b` has a vanishing
denominator (`tableData`), `(D_u D_v)_{n'} + c_u c_v`, a function of `α` and the public wiring alone
(`denom5`, `quotientRaw_snd`), never otherwise (`tableData_isSome`). The simulator must stop there too: `simulator5`
(`ZK5End.Defs`) checks `denom5` after drawing `α`.
-/

namespace V5z

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Prover
open PcsQuotient PcsQuotient.Transcript PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open PcsQuotient.EndToEnd (RProg)
open scoped ENNReal

noncomputable section

/-! ### The `b` correction's denominator is public -/

theorem cellVars_circuit5 : circuit5.cellVars = 24 := rfl

/-- `D_u D_v`'s coefficients do not read the witness. -/
theorem quotientRaw_snd (c : HalfCircuit) (stmt : Statement) (cells uC vC : Array K) (hC : Array E) (α : E) :
    (quotientRaw c stmt cells uC vC hC α).2 = (quotientRaw c stmt #[] #[] #[] #[] α).2 := by
  simp only [quotientRaw, Array.map_ofFn, Function.comp_def]

/-- **`tableData` stops exactly where the denominator vanishes**: elsewhere the corrected `q`'s high half starts
with `q_{n'} + b ((D_u D_v)_{n'} + c_u c_v) = 0`. -/
theorem tableData_eq_none_iff {np : ℕ} (hnp : 0 < np) (qC ddC hC : Array E) (top : K) :
    tableData np qC ddC hC top = none ↔ ddC.getD np 0 + ofK top = 0 := by
  unfold tableData
  simp only
  split_ifs with h1 h2
  · simp only [h1]
  · exfalso
    apply h2
    have hlt : np < 2 * np := by omega
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hnp, hlt, Nat.add_zero,
      ite_true, dite_true, Option.getD_some] at *
    have h2E : (2 : E) = 0 := CharTwo.two_eq_zero
    field_simp
    linear_combination (qC[np]?.getD 0 * ddC[np]?.getD 0 + qC[np]?.getD 0 * ofK top) * h2E
  · simp only [h1]

/-! ### The program -/

/-- **A revealed scalar, as a query**: `W`'s out-of-domain answer at `z`; `T`'s (its table built at `α`) at `z`; the
value `j` of `X, C, Y, V` at `s`. -/
inductive Rev5 where
  | oodW (z : List E)
  | oodT (α : E) (z : List E)
  | value (j : Fin 4) (s : E)

/-- A simulated commitment before its answer: its chain answers, levels, root and out-of-domain point. -/
structure SimPre where
  ys : Array (Array KeccakState)
  levels : List (Array Digest)
  root : Digest
  z : List E

/-- **`simCommit` before its answer.** -/
def simCommitPre (μ : ℕ) : StateT SimState ProbComp SimPre := do
  let ys ← liftSim (sampleYs (2 ^ height μ))
  let digests : Array Digest := ys.map fun y ↦ MerkleHide.KeccakLeaf.keccakChain.out (y.getD 3 default)
  let levels ← levelsM simPerm (height μ) digests
  let root : Digest := (levels.toArray.getD (height μ) #[]).getD 0 default
  let z ← oodPointWith simPerm μ root
  return ⟨ys, levels, root, z⟩

theorem simCommit_eq (μ : ℕ) (ans : List E → StateT SimState ProbComp E) :
    simCommit μ ans = simCommitPre μ >>= fun p ↦ ans p.z >>= fun o ↦
      pure (Hd5.sim μ p.ys p.levels p.z, (⟨p.root, o⟩ : Commitment)) := by
  simp only [simCommit, simCommitPre, bind_assoc, pure_bind]

/-- **The claims and the openings** (the simulator's and the hybrid's alike): the reduction (`reduceWith5`), `W`'s
and `T`'s openings simulated (`simOpen`), the index's real. -/
def openings5 (c : HalfCircuit) (stmt : Statement) (indexTree : Tree) (index : Commitment) (hW hT : Hd5)
    (proof : ReductionProof5) : StateT SimState ProbComp (Option Proof5) := do
  let some r ← reduceWith5 simPerm c.logRows index stmt proof | return none
  let some oW ← simOpen hW r.commitments.witness r.claims.witness | return none
  let some oσ ← proveClaimWith simPerm nonceFuel indexTree c.wiringTable5 index r.claims.wiring | return none
  let some oT ← simOpen hT r.commitments.table r.claims.copy | return none
  return some ⟨proof, ⟨oW, oσ, oT⟩⟩

/-- **The phase's output**: the index, `W`'s simulated commitment and answer, `α` and the chain; then, unless the
prover stops at `α` (`denom5 α = 0`), `T`'s simulated commitment and answer, `s` and `X, C, Y, V`. -/
structure PhaseOut5 where
  indexTree : Tree
  index : Commitment
  pW : SimPre
  oW : E
  α : E
  rest : Option (SimPre × E × E × (Fin 4 → E))

/-- **The challenge phase as a program**: the simulator's steps, the six revealed scalars as reveal queries. -/
def phaseProg5 (c : HalfCircuit) (stmt : Statement) : RProg SimState Rev5 E PhaseOut5 :=
  let mv := c.cellVars
  .step (commitmentWith simPerm mv c.wiringTable5) fun ix ↦
  .step (simCommitPre (mv + 2)) fun pW ↦
  .rev (.oodW pW.z) fun oW ↦
  .step (Chain.startWith simPerm (label5 ix.2 stmt)) fun ch ↦
  .step ((ch.absorbCommitment (CommitmentScalars.of ⟨pW.root, oW⟩)).squeezeWith simPerm) fun pα ↦
  if denom5 c stmt pα.1 = 0 then .ret ⟨ix.1, ix.2, pW, oW, pα.1, none⟩ else
  .step (simCommitPre (mv + 4)) fun pT ↦
  .rev (.oodT pα.1 pT.z) fun oT ↦
  .step ((pα.2.absorbCommitment (CommitmentScalars.of ⟨pT.root, oT⟩)).squeezeWith simPerm) fun ps ↦
  .rev (.value 0 ps.1) fun x ↦
  .rev (.value 1 ps.1) fun cc ↦
  .rev (.value 2 ps.1) fun y ↦
  .rev (.value 3 ps.1) fun v ↦
  .ret ⟨ix.1, ix.2, pW, oW, pα.1, some (pT, oT, ps.1, ![x, cc, y, v])⟩

/-- **The rest of the proof** from the phase's output: the claims and the openings (`openings5`), or `none` if the
prover stopped at `α`. -/
def finish5 (c : HalfCircuit) (stmt : Statement) (o : PhaseOut5) : StateT SimState ProbComp (Option Proof5) :=
  let mv := c.cellVars
  match o.rest with
  | none => pure none
  | some (pT, oT, s, vals) =>
    openings5 c stmt o.indexTree o.index (.sim (mv + 2) o.pW.ys o.pW.levels o.pW.z)
      (.sim (mv + 4) pT.ys pT.levels pT.z)
      ⟨CommitmentScalars.of ⟨o.pW.root, o.oW⟩, CommitmentScalars.of ⟨pT.root, oT⟩, vals,
        (valuesAt5 c #[] #[] s).2.1, (valuesAt5 c #[] #[] s).2.2⟩

/-- **The full program**: the phase, then the proof's rest and the distinguisher, one black-box step. -/
def fullProg5 (c : HalfCircuit) (stmt : Statement) (D : Distinguisher5) : RProg SimState Rev5 E Bool :=
  (phaseProg5 c stmt).bind fun o ↦ .step (finish5 c stmt o >>= fun p ↦ simulateQ progOracle (D p)) .ret

/-! ### The ideal experiment is the program with uniform answers -/

/-- The simulator's answers: uniform draws. -/
def uniAns5 (_ : Rev5) : StateT SimState ProbComp E := simCoinE

theorem ite_bind' {σ β γ : Type} (p : Prop) [Decidable p] (x y : StateT σ ProbComp β)
    (f : β → StateT σ ProbComp γ) : (if p then x else y) >>= f = if p then x >>= f else y >>= f := by
  split_ifs <;> rfl

theorem interp_ite {σ Q R β : Type} (ans : Q → StateT σ ProbComp R) (p : Prop) [Decidable p]
    (x y : RProg σ Q R β) : RProg.interp ans (if p then x else y) =
      if p then RProg.interp ans x else RProg.interp ans y := by
  split_ifs <;> rfl

theorem simulator5_eq (c : HalfCircuit) (stmt : Statement) :
    simulator5Of c stmt = RProg.interp uniAns5 (phaseProg5 c stmt) >>= finish5 c stmt := by
  simp only [simulator5Of, phaseProg5, RProg.interp, uniAns5, simCommit_eq, bind_assoc, pure_bind, interp_ite,
    ite_bind', finish5, openings5]
  rfl

/-! ### The hybrid is the program with the prover's answers -/

/-- The columns' coefficients, the padding rows filled from the coins. -/
def colsOf (c : HalfCircuit) (cells₀ : Array K) (coins : RunCoins) : Array K × Array K :=
  columnCoeffs c (padCells c cells₀ coins)

/-- **The prover's revealed scalars**, functions of the witness's cells and the coins: `W`'s table's answer at `z`;
`T`'s table (built at `α`) at `z`, `0` where the prover stops; `X, C, Y, V` at `s` (`valuesAt5`). -/
def revAns5 (c : HalfCircuit) (stmt : Statement) (cells₀ : Array K) (coins : RunCoins) : Rev5 → E
  | .oodW z => tableEval (witnessTable5 (colsOf c cells₀ coins).1 (colsOf c cells₀ coins).2 coins) z
  | .oodT α z =>
    match tableData (2 ^ (c.cellVars - 1))
        (quotientRaw c stmt (padCells c cells₀ coins) (colsOf c cells₀ coins).1 (colsOf c cells₀ coins).2
          (hCoeffs c (padCells c cells₀ coins) α) α).1
        (quotientRaw c stmt (padCells c cells₀ coins) (colsOf c cells₀ coins).1 (colsOf c cells₀ coins).2
          (hCoeffs c (padCells c cells₀ coins) α) α).2
        (hCoeffs c (padCells c cells₀ coins) α) (bTop c) with
    | some dt => tableEval (MaskKer.embed c.cellVars dt coins) z
    | none => 0
  | .value j s => (valuesAt5 c (colsOf c cells₀ coins).1 (colsOf c cells₀ coins).2 s).1 j

theorem wLayout_n : wLayout.n = 26 := rfl
theorem tLayout_n : tLayout.n = 28 := rfl

theorem hybPcs_commit_W (c : HalfCircuit) (hc : c.cellVars = 24) (table : Array K) :
    (hybPcs true true).commit (c.cellVars + 2) table =
      simCommit (c.cellVars + 2) fun z ↦ pure (tableEval table z) := by
  simp [hybPcs, hc, wLayout_n]

theorem hybPcs_commit_T (c : HalfCircuit) (hc : c.cellVars = 24) (table : Array K) :
    (hybPcs true true).commit (c.cellVars + 4) table =
      simCommit (c.cellVars + 4) fun z ↦ pure (tableEval table z) := by
  simp [hybPcs, hc, tLayout_n]

theorem hybPcs_open (a b : Bool) : (hybPcs a b).openClaim = simOpen := rfl

theorem vals_eta (f : Fin 4 → E) : ![f 0, f 1, f 2, f 3] = f := by
  funext i
  fin_cases i <;> rfl

theorem valuesAt5_snd (c : HalfCircuit) (uC vC : Array K) (s : E) :
    (valuesAt5 c uC vC s).2 = (valuesAt5 c #[] #[] s).2 := by
  simp only [valuesAt5]

/-- `tableData` at the prover's arrays stops exactly where `denom5` vanishes. -/
theorem tableData_none_iff_denom5 (c : HalfCircuit) (stmt : Statement) (cells uC vC : Array K) (hC : Array E)
    (α : E) :
    tableData (2 ^ (c.cellVars - 1)) (quotientRaw c stmt cells uC vC hC α).1 (quotientRaw c stmt cells uC vC hC α).2
        hC (c.sigmaCoeffs.1.getD (2 ^ (c.cellVars - 1) - 1) 0 * c.sigmaCoeffs.2.getD (2 ^ (c.cellVars - 1) - 1) 0)
        = none ↔ denom5 c stmt α = 0 := by
  rw [tableData_eq_none_iff (by positivity), quotientRaw_snd]
  rfl

theorem hybrid_prove_eq (c : HalfCircuit) (hc : c.cellVars = 24) (stmt : Statement) (cells₀ : Array K)
    (coins : RunCoins) :
    proveWithPcs5 simPerm (hybPcs true true) nonceFuel c stmt cells₀ coins =
      RProg.interp (fun q ↦ pure (revAns5 c stmt cells₀ coins q)) (phaseProg5 c stmt) >>= finish5 c stmt := by
  simp only [proveWithPcs5, phaseProg5, RProg.interp, hybPcs_commit_W c hc, hybPcs_commit_T c hc, hybPcs_open,
    simCommit_eq, bind_assoc, pure_bind, interp_ite, ite_bind', finish5, openings5, revAns5, colsOf, bTop]
  refine congrArg (_ >>= ·) (funext fun ix ↦ ?_)
  refine congrArg (_ >>= ·) (funext fun pW ↦ ?_)
  refine congrArg (_ >>= ·) (funext fun ch ↦ ?_)
  refine congrArg (_ >>= ·) (funext fun pα ↦ ?_)
  split
  · rename_i dt heq
    have hd : ¬ denom5 c stmt pα.1 = 0 := fun h ↦ by
      rw [← tableData_none_iff_denom5, heq] at h
      cases h
    simp only [hd, ↓reduceIte, heq, vals_eta, valuesAt5_snd]
    rfl
  · rename_i heq
    have hn : tableData _ _ _ _ _ = none := Option.eq_none_iff_forall_ne_some.2 fun dt h ↦ heq dt h
    simp only [(tableData_none_iff_denom5 _ _ _ _ _ _ _).1 hn, ↓reduceIte]

end

end V5z
