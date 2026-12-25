module

public import Test.Fast.Base
public import Test.Fast.Whir
public import Test.Fast.Codes
public import Spec.Membership.Prover
public import Spec.Membership.Contract
public import Spec.Membership.Index
public import Spec.Membership.Data.Circuit
public import Spec.Membership.Data.Index
public import Spec.Membership.Data.Layout
import Fast.Copy

/-!
# The membership proof compiled with the fast forms

The membership proof's circuit, index, verifier, contract and prover, copied after `Test/Fast/Base.lean`, which
says how.
-/

@[expose] public section

/-! The statement's deployed index is evaluated, with the statement's code, when a program that imports it starts, and
a copy would be evaluated again: the copies read the statement's values instead. -/

namespace Test.Fast

/-- `Spec.Membership.deployedIndex`, the statement's value. -/
def deployedIndexKept : Spec.Membership.Index := Spec.Membership.deployedIndex

@[csimp] theorem deployedIndex_kept : @Spec.Membership.deployedIndex = @deployedIndexKept := rfl

/-- `Spec.Membership.indexWords`, the statement's value. -/
def indexWordsKept : Vector LeanVM.Parameters.K (2 ^ Spec.Membership.indexShape.n) := Spec.Membership.indexWords

@[csimp] theorem indexWords_kept : @Spec.Membership.indexWords = @indexWordsKept := rfl

end Test.Fast

fast_copy_modules Spec holding Spec.Membership.Index.of Spec.Membership.Index.bDenominator

namespace Test.Fast

open LeanVM.Parameters Spec.Membership

/-- `Spec.Membership.Index.of`, its two transforms together (a task for the first). -/
def indexOfPar (circuit : Circuit) : Index :=
  let sigma := paddedSigma circuit
  let (su, sv) := sigmaValues circuit.logRows sigma
  let cu := Task.spawn fun _ ↦ coefficients (circuit.logRows + 1) 0 su
  let cv := coefficients (circuit.logRows + 1) 0 sv
  ⟨circuit, sigma, cu.get, cv⟩

@[csimp] theorem indexOf_eq : @Index.of = @indexOfPar := rfl

/-- `Spec.Membership.Index.bDenominator`, its transforms together and its values computed by tasks. -/
def bDenominatorPar (index : Index) : K × K × K :=
  let m := index.vars
  let np := 2 ^ (m - 1)
  let n := 2 * np
  let gamma := gamma1 np
  let suT := Task.spawn fun _ ↦ values m (cosetOffset m) (toWords m index.sigmaU).toArray
  let sv := values m (cosetOffset m) (toWords m index.sigmaV).toArray
  let su := suT.get
  let at_ (e : Nat) : Array K := parOfFn (n := n) fun i ↦
    let x := cosetOffset m + point i.val
    let (u, v) := (su.getD i.val 0, sv.getD i.val 0)
    let (xu, xgv, xs, xgs) := (x + u, x + gamma + v, x * u, (x + gamma) * v)
    if e = 0 then xs * xgs else if e = 1 then xu * xgs + xs * xgv else xs + xgs + xu * xgv
  let coeff (e : Nat) : K := (coefficients m (cosetOffset m) (at_ e)).getD np 0
  let c1 := Task.spawn fun _ ↦ coeff 1
  let c2 := Task.spawn fun _ ↦ coeff 2
  let top := index.sigmaU.getD (np - 1) 0 * index.sigmaV.getD (np - 1) 0
  (coeff 0 + top, c1.get, c2.get)

@[csimp] theorem bDenominator_eq : @Index.bDenominator = @bDenominatorPar := by
  funext index
  simp only [Index.bDenominator, bDenominatorPar, parOfFn_eq, get_spawn]

end Test.Fast

/-- info: 'Test.Fast.indexOf_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.indexOf_eq

/-- info: 'Test.Fast.bDenominator_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.bDenominator_eq

fast_copy_modules_complete Spec
