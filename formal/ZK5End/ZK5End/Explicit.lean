-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` §2(e), WP-P): the simulator is explicit (an adversarial review's point: an
-- unbounded simulator could choose the witness, so the theorem's content rests on the simulator's body).
import ZK5End.Defs

/-!
# The simulator is explicit: no witness-dependent choice

`ZeroKnowledgeWith5` bounds no simulator, and the witness is essentially determined by the statement: a simulator
that *chose* its fake data among all data with the claim's value could choose the witness. So the content of
`V5z.zeroKnowledge_plain` rests on `simulator5`'s body. Here:

* **The two solves meet their specifications.** `fakeData_spec`: the fake data's table (zero mask) has the claim's
  value whenever some data has it; `maskShift_spec`, `fixMask_spec`: the shifted mask gives the committed answer
  whenever some mask shift does (always, when the mask's answer map is onto: `fixMask_spec_of_surjective`).
  `fakeData_of_not`, `maskShift_of_not`: zero when there is none (the old definitions' meaning).
* **They are explicit.** `fakeData_eq`, `maskShift_eq`: each is `Solve.solveLin` of the explicit linear map
  (`Solve.tabEvalLin` after the layout's `dataOf`, `maskOf`): the greedy scan of the coordinates' weights (at most
  three kept, `Solve.card_greedy_le`) and the unique solution on the kept ones (`fakeData_unique`,
  `maskShift_unique`, from `Solve.solveK_unique`). No `Classical.choose` among solutions: the value is pinned down by
  the layout, the point and the value.
* **The simulator factors through the statement and these two functions.** `simulator5With fd ms` is the simulator
  with the fake-data and mask-shift functions as parameters, a function of the statement only (its type); every
  other step is the honest prover's and verifier's code (`commitmentWith`, `levelsM`, `oodPointWith`,
  `Chain.squeezeWith`, `reduceWith5`, `proveClaimWith`) on the statement, the public index and the model's coins,
  and the opened leaves read off the simulated proof (`revOpen`), whose chains it programs after the proof.
  **`simulator5_eq_with`**: `simulator5 = simulator5With fakeData maskShift` (definitionally).
-/

namespace V5z

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Prover
open PcsQuotient PcsQuotient.Transcript PcsQuotient5 V5zCore
open OracleComp OracleSpec Common

noncomputable section

/-! ### The specifications -/

theorem table_zero (L : V5zCore.Layout) (D : Fin L.dataDim → K) : L.table D 0 = L.dataOf D := by
  simp [Layout.table]

theorem dataEval_eq (L : V5zCore.Layout) (pt : List E) (D : Fin L.dataDim → K) :
    tableEval (L.table D 0).toArray pt = ((Solve.tabEvalLin L.n pt).comp L.dataOf) D := by
  rw [table_zero]
  rfl

theorem maskEval_eq (L : V5zCore.Layout) (z : List E) (ρ : Fin L.maskDim → K) :
    tableEval (L.maskOf ρ).toArray z = ((Solve.tabEvalLin L.n z).comp L.maskOf) ρ := rfl

/-- **`fakeData` is the explicit solve** of the data's value map. -/
theorem fakeData_eq (L : V5zCore.Layout) (pt : List E) (v : E) :
    fakeData L pt v = Solve.solveLin ((Solve.tabEvalLin L.n pt).comp L.dataOf) v := rfl

/-- **`maskShift` is the explicit solve** of the mask's answer map. -/
theorem maskShift_eq (L : V5zCore.Layout) (z : List E) (t : E) :
    maskShift L z t = Solve.solveLin ((Solve.tabEvalLin L.n z).comp L.maskOf) t := rfl

/-- **The fake data has the claim's value** whenever some data does. -/
theorem fakeData_spec (L : V5zCore.Layout) (pt : List E) (v : E)
    (h : ∃ D : Fin L.dataDim → K, tableEval (L.table D 0).toArray pt = v) :
    tableEval (L.table (fakeData L pt v) 0).toArray pt = v := by
  obtain ⟨D, hD⟩ := h
  rw [dataEval_eq, fakeData_eq]
  exact Solve.solveLin_spec _ ⟨D, by rw [← dataEval_eq]; exact hD⟩

/-- `fakeData` is zero when no data has the value. -/
theorem fakeData_of_not (L : V5zCore.Layout) (pt : List E) (v : E)
    (h : ¬ ∃ D : Fin L.dataDim → K, tableEval (L.table D 0).toArray pt = v) : fakeData L pt v = 0 :=
  Solve.solveLin_of_not _ fun ⟨D, hD⟩ ↦ h ⟨D, by rw [dataEval_eq]; exact hD⟩

/-- **`fakeData` is the unique solution on the greedy coordinates**: data supported there with value `v` is
`fakeData L pt v`. -/
theorem fakeData_unique (L : V5zCore.Layout) (pt : List E) (D : Fin L.dataDim → K)
    (hD : ∀ i ∉ Solve.greedy (Solve.weights ((Solve.tabEvalLin L.n pt).comp L.dataOf)), D i = 0) :
    fakeData L pt (tableEval (L.table D 0).toArray pt) = D := by
  rw [dataEval_eq, fakeData_eq]
  exact Solve.solveLin_unique _ D hD

/-- **The mask shift has the answer `t`** whenever some mask does. -/
theorem maskShift_spec (L : V5zCore.Layout) (z : List E) (t : E)
    (h : ∃ ρ : Fin L.maskDim → K, tableEval (L.maskOf ρ).toArray z = t) :
    tableEval (L.maskOf (maskShift L z t)).toArray z = t :=
  Solve.solveLin_spec ((Solve.tabEvalLin L.n z).comp L.maskOf) h

/-- `maskShift` is zero when no mask has the answer. -/
theorem maskShift_of_not (L : V5zCore.Layout) (z : List E) (t : E)
    (h : ¬ ∃ ρ : Fin L.maskDim → K, tableEval (L.maskOf ρ).toArray z = t) : maskShift L z t = 0 :=
  Solve.solveLin_of_not _ h

/-- **`maskShift` is the unique solution on the greedy coordinates.** -/
theorem maskShift_unique (L : V5zCore.Layout) (z : List E) (ρ : Fin L.maskDim → K)
    (hρ : ∀ i ∉ Solve.greedy (Solve.weights ((Solve.tabEvalLin L.n z).comp L.maskOf)), ρ i = 0) :
    maskShift L z (tableEval (L.maskOf ρ).toArray z) = ρ :=
  Solve.solveLin_unique _ ρ hρ

/-- **The moved mask gives the answer `o`** whenever some mask shift does. -/
theorem fixMask_spec (L : V5zCore.Layout) (D : Fin L.dataDim → K) (z : List E) (o : E) (r : Fin L.maskDim → K)
    (h : ∃ ρ : Fin L.maskDim → K, tableEval (L.maskOf ρ).toArray z = o - tableEval (L.table D r).toArray z) :
    tableEval (L.table D (fixMask L D z o r)).toArray z = o := by
  have hs := maskShift_spec L z _ h
  have e : L.table D (fixMask L D z o r) =
      L.table D r + L.maskOf (maskShift L z (o - tableEval (L.table D r).toArray z)) := by
    simp only [fixMask, Layout.table, map_add]
    abel
  rw [e, Solve.tableEval_add, hs, add_sub_cancel]

/-- **The moved mask gives every answer** when the mask's answer map at `z` is onto `E`. -/
theorem fixMask_spec_of_surjective (L : V5zCore.Layout) (D : Fin L.dataDim → K) (z : List E) (o : E)
    (r : Fin L.maskDim → K) (hon : Function.Surjective fun ρ : Fin L.maskDim → K ↦ tableEval (L.maskOf ρ).toArray z) :
    tableEval (L.table D (fixMask L D z o r)).toArray z = o :=
  fixMask_spec L D z o r (hon _)

/-! ### The simulator as a template in the two solves -/

/-- The fake-data functions: a layout, a point, a value to data of the layout. -/
abbrev FakeDataFn : Type := (L : V5zCore.Layout) → List E → E → Fin L.dataDim → K

/-- The mask-shift functions: a layout, a point, an answer to mask coordinates of the layout. -/
abbrev MaskShiftFn : Type := (L : V5zCore.Layout) → List E → E → Fin L.maskDim → K

/-- `fakeTable` with the two functions as parameters. -/
def fakeTableWith (fd : FakeDataFn) (ms : MaskShiftFn) (L : V5zCore.Layout) (claim : Claim) (z : List E) (o : E) :
    OracleComp RandomPermutationOracles (Array K) := do
  let r ← sampleWords L.maskDim
  let D := fd L claim.point claim.value
  return (L.table D (r + ms L z (o - tableEval (L.table D r).toArray z))).toArray

/-- `simOpen` with the two functions as parameters. -/
def simOpenWith (fd : FakeDataFn) (ms : MaskShiftFn) (h : Hd5) (c : Commitment) (claim : Claim) :
    StateT SimState ProbComp (Option Compile.Proof) :=
  match h with
  | .real tree table => proveClaimWith simPerm nonceFuel tree table c claim
  | .sim μ ys levels z => do
    let table ← liftSim (fakeTableWith fd ms (layoutOf μ) claim z c.ood)
    let word := stackWordFast μ logInvRate table
    let o ← proveClaimWith simPerm nonceFuel ⟨height μ, word, levels.toArray⟩ table c claim
    programOpened word ys (revList (layoutOf μ) (revOpen (layoutOf μ) levels.toArray (c, claim) o))
    return o

/-- **The simulator template**: `simulator5`'s body with the fake-data and mask-shift functions as parameters. A
function of the statement only; every step but the two functions is the honest prover's or verifier's code on the
statement, the public index and the model's coins. -/
def simulator5With (fd : FakeDataFn) (ms : MaskShiftFn) (stmt : Statement) :
    StateT SimState ProbComp (Option Proof5) := do
  let c := circuit5
  let mv := c.cellVars
  let sigmaHat := c.wiringTable5
  let (indexTree, index) ← commitmentWith simPerm mv sigmaHat
  let (hW, wCom) ← simCommit (mv + 2) fun _ ↦ simCoinE
  let ch ← Chain.startWith simPerm (label5 index stmt)
  let wS := CommitmentScalars.of wCom
  let ch := ch.absorbCommitment wS
  let (α, ch) ← ch.squeezeWith simPerm
  if denom5 c stmt α = 0 then return none
  let (hT, tCom) ← simCommit (mv + 4) fun _ ↦ simCoinE
  let tS := CommitmentScalars.of tCom
  let ch := ch.absorbCommitment tS
  let (s, _) ← ch.squeezeWith simPerm
  let x ← simCoinE
  let cc ← simCoinE
  let y ← simCoinE
  let v ← simCoinE
  let (_, nextU, nextV) := valuesAt5 c #[] #[] s
  let proof : ReductionProof5 := ⟨wS, tS, ![x, cc, y, v], nextU, nextV⟩
  let some r ← reduceWith5 simPerm c.logRows index stmt proof | return none
  let some oW ← simOpenWith fd ms hW r.commitments.witness r.claims.witness | return none
  let some oσ ← proveClaimWith simPerm nonceFuel indexTree sigmaHat index r.claims.wiring | return none
  let some oT ← simOpenWith fd ms hT r.commitments.table r.claims.copy | return none
  return some ⟨proof, ⟨oW, oσ, oT⟩⟩

theorem fakeTable_eq_with : fakeTable = fakeTableWith fakeData maskShift := rfl

theorem simOpen_eq_with : simOpen = simOpenWith fakeData maskShift := rfl

/-- **`simulator5` factors through the statement and the two explicit solves**: it is the template at `fakeData`
and `maskShift`, which are `Solve.solveLin` of explicit linear maps (`fakeData_eq`, `maskShift_eq`), each the unique
solution on its greedy coordinates (`fakeData_unique`, `maskShift_unique`). -/
theorem simulator5_eq_with : simulator5 = simulator5With fakeData maskShift := rfl

end

end V5z

/-- info: 'V5z.simulator5_eq_with' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.simulator5_eq_with

/-- info: 'V5z.fakeData_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.fakeData_spec

/-- info: 'V5z.fakeData_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.fakeData_unique

/-- info: 'V5z.maskShift_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.maskShift_spec

/-- info: 'V5z.maskShift_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.maskShift_unique

/-- info: 'V5z.fixMask_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.fixMask_spec
