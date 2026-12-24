module

public import Test.Fast.Pi2Verifier
public import Test.Fast.Membership
public import Spec.Pi2.Prover
public import Spec.Pi2.Data.Setup
public import Spec.Recursion
import Fast.Copy

/-!
# π2 and the recursion compiled with the fast forms

π2's prover and the recursion's deployments, copied after `Test/Fast/Pi2Verifier.lean` and
`Test/Fast/Membership.lean` (`Test/Fast/Base.lean` says how); `h` and `q` on `V_m` and `D`, their entries computed by
tasks (`Test/Fast/Par.lean`), copied by hand.
-/

@[expose] public section

fast_copy_modules Spec holding Spec.Pi2.hValues Spec.Pi2.qValues Spec.Pi2.limbwise Spec.Pi2.streamWith

namespace Test.Fast

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier Spec Spec.Pi2

/-- `Spec.Pi2.hValues`, its entries computed by tasks. -/
def hValuesPar (c : Circuit) (w : Array K) (alpha : E) (gammas : Nat → E) : Array E :=
  let pairAt := pairCover c
  let kappa := kappaValues c
  parOfFn (n := 2 ^ c.logN) fun i ↦
    let x := kE (point i.val)
    let sigma := kE (point (c.sigma.getD i.val 0))
    let p := pushAt c pairAt w gammas i.val + kE (kappa.getD i.val 0)
    let wi := kE (w.getD i.val 0)
    (wi * (alpha + sigma) + p * (alpha + x)) * ((alpha + x) * (alpha + sigma))⁻¹

@[csimp] theorem hValues_eq : @Spec.Pi2.hValues = @hValuesPar := by
  funext c w alpha gammas
  simp only [Spec.Pi2.hValues, hValuesPar, parOfFn_eq]

/-- A linear form with its coefficients evaluated at `γ`'s powers. -/
structure LinE where
  terms : List (E × Nat)
  constant : E

/-- `l`'s coefficients evaluated. -/
def preLin (l : Lin) (gammas : Nat → E) : LinE :=
  ⟨l.terms.map (fun (c, i) ↦ (c.eval gammas, i)), match l.constant with | none => 0 | some c => c.eval gammas⟩

/-- `Lin.eval` with the coefficients evaluated. -/
def LinE.eval (l : LinE) (cell : Nat → E) : E := l.terms.foldl (fun acc (c, i) ↦ acc + c * cell i) l.constant

theorem eval_preLin (l : Lin) (gammas cell : Nat → E) : (preLin l gammas).eval cell = l.eval cell gammas := by
  obtain ⟨terms, constant⟩ := l
  cases constant <;> simp only [preLin, LinE.eval, Lin.eval, List.foldl_map]

/-- A formula with its coefficients evaluated at `γ`'s powers. -/
structure FormulaE where
  lin : LinE
  products : List (E × LinE × LinE)

/-- `f`'s coefficients evaluated. -/
def preFormula (f : Formula) (gammas : Nat → E) : FormulaE :=
  ⟨preLin f.lin gammas, f.products.map fun (c, a, b) ↦ (c.eval gammas, preLin a gammas, preLin b gammas)⟩

/-- `Formula.eval` with the coefficients evaluated. -/
def FormulaE.eval (f : FormulaE) (cell : Nat → E) : E :=
  f.products.foldl (fun acc (c, a, b) ↦ acc + c * a.eval cell * b.eval cell) (f.lin.eval cell)

theorem eval_preFormula (f : Formula) (gammas cell : Nat → E) :
    (preFormula f gammas).eval cell = f.eval cell gammas := by
  simp only [preFormula, FormulaE.eval, Formula.eval, List.foldl_map, eval_preLin, Coeff.eval]

/-- `Spec.Pi2.qValues`, its entries computed by tasks, the groups' formulas' coefficients evaluated once. -/
def qValuesPar (spec : VerifierSpec) (wD sD kD : Array K) (hD : Array E) (alpha : E) (gammas : Nat → E) :
    Array E :=
  let m := spec.logN
  let offset := extensionOffset m
  let zvOffset := (Spec.Membership.chain offset (m + 1)).getD m 0
  let groups := spec.groups.map fun g ↦ (g, preFormula g.formula gammas)
  parOfFn (n := 2 ^ (m + 1)) fun i ↦
    let i := i.val
    let x := offset + point i
    let zv := zvOffset + point (i >>> m)
    let zt := zhats spec x
    let inverses := batchInverse (spec.pairs.map fun p ↦ zt.getD p.logRows 0 + p.z)
    let wx := wD.getD i 0
    let cell := fun (c : Nat) ↦ kE (wD.getD (i ^^^ c) 0)
    let pushes := groups.foldl (fun acc (g, fe) ↦
      let selector := g.pairs.foldl (fun s p ↦ s + zv * inverses.getD p 0) 0
      acc + kE selector * (fe.eval (fun c ↦ cell (c ^^^ g.role)) + kE wx)) 0
    let p := kE wx + pushes + kE (kD.getD i 0)
    let (ax, asg) := (alpha + kE x, alpha + kE (sD.getD i 0))
    (hD.getD i 0 * ax * asg + kE wx * asg + p * ax) * kE zv⁻¹

@[csimp] theorem qValues_eq : @Spec.Pi2.qValues = @qValuesPar := by
  funext spec wD sD kD hD alpha gammas
  simp only [Spec.Pi2.qValues, qValuesPar, parOfFn_eq, List.foldl_map, eval_preFormula]

/-- `Spec.Pi2.limbwise`, a task a limb. -/
def limbwisePar (f : Array K → Array K) (a : Array E) : Array E :=
  let ls := parListMap (fun l ↦ f (a.map (Spec.Membership.limbOf · l))) (List.range 3)
  Array.ofFn (n := (ls.getD 0 #[]).size) fun i ↦
    ⟨(ls.getD 0 #[]).getD i 0, (ls.getD 1 #[]).getD i 0, (ls.getD 2 #[]).getD i 0⟩

@[csimp] theorem limbwise_eq : @Spec.Pi2.limbwise = @limbwisePar := by
  funext f a
  simp only [Spec.Pi2.limbwise, limbwisePar, parListMap_eq]
  rfl

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- `Spec.Pi2.streamWith`, the transforms that do not wait for a challenge computed by tasks, together. -/
def streamWithPar (inst : Instance) (claim reads : Bytes) (w : Array K) :
    m (Option (Bytes × LeanPcs.Prover.Committed inst.circuit.witnessShape ×
      LeanPcs.Prover.Committed ⟨(stackVars inst.circuit.logN).2.1, Spec.Frame.logInvRate⟩)) := do
  let c := inst.circuit
  let spec := inst.spec
  let mm := c.logN
  let n := 2 ^ mm
  let qv := (stackVars mm).2.1
  let offset := extensionOffset mm
  let seed ← keccak256With π (spec.fold.name ++ inst.iv ++ claim)
  let wNovelT := Task.spawn fun _ ↦ Spec.Membership.coefficients mm 0 (Spec.Membership.padTo w n)
  let sWordsT := Task.spawn fun _ ↦ (setupWords c).toArray
  let sigmaNovelT := Task.spawn fun _ ↦
    Spec.Membership.coefficients mm 0 (Array.ofFn (n := n) fun i ↦ point (c.sigma.getD i.val 0))
  let kappaNovelT := Task.spawn fun _ ↦ Spec.Membership.coefficients mm 0 (kappaValues c)
  let wNovel := wNovelT.get
  let wWords := subsetSums mm wNovel
  let sWords := sWordsT.get
  let sigmaNovel := sigmaNovelT.get
  let kappaNovel := kappaNovelT.get
  let onD := fun (novel : Array K) ↦ Spec.Membership.values (mm + 1) offset (Spec.Membership.padTo novel (2 * n))
  let wDT := Task.spawn fun _ ↦ onD wNovel
  let sDT := Task.spawn fun _ ↦ onD sigmaNovel
  let kDT := Task.spawn fun _ ↦ onD kappaNovel
  let run : ChanM m (LeanPcs.Prover.Committed c.witnessShape ×
      LeanPcs.Prover.Committed ⟨qv, Spec.Frame.logInvRate⟩) := do
    send reads
    let some wCom ← liftChan (LeanPcs.Prover.commit π c.witnessShape (stackOf c.witnessShape.n wWords)) | failure
    send (LeanPcs.digestBytes wCom.commitment.root ++ Spec.Pi1.scalarBytes wCom.commitment.oodValue)
    let alpha ← sampleWith π
    let gamma ← sampleWith π
    let gammas := at! (powers gamma (spec.maxGamma + 1))
    let hC := limbwise (Spec.Membership.coefficients mm 0) (hValues c w alpha gammas)
    let qD := qValues spec wDT.get sDT.get kDT.get (limbwise onD hC) alpha gammas
    let qC := limbwise (Spec.Membership.coefficients (mm + 1) offset) qD
    let some qCom ← liftChan (LeanPcs.Prover.commit π ⟨qv, Spec.Frame.logInvRate⟩
        (stackOf qv (quotientWords mm hC qC)))
      | failure
    send (LeanPcs.digestBytes qCom.commitment.root ++ Spec.Pi1.scalarBytes qCom.commitment.oodValue)
    let t ← sampleWith π
    foldStage π ⟨spec, publicScalars spec claim reads, alpha, gamma, t⟩ spec.fold
      ⟨mm, c.logRow, wWords, sWords, digits t mm⟩
    return (wCom, qCom)
  return (← (run.run (Chan.init seed [])).run).map fun ((wCom, qCom), chan) ↦ (chan.data, wCom, qCom)

end With

@[csimp] theorem streamWith_eq : @Spec.Pi2.streamWith = @streamWithPar := rfl

end Test.Fast

/-- info: 'Test.Fast.hValues_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.hValues_eq

/-- info: 'Test.Fast.qValues_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.qValues_eq

/-- info: 'Test.Fast.limbwise_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.limbwise_eq

/-- info: 'Test.Fast.streamWith_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.streamWith_eq

fast_copy_modules_complete Spec
