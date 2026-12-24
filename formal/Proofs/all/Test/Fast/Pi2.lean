module

public import Test.Fast.Pi1
public import Test.Fast.Membership
public import Spec.Pi2.Compile
public import Spec.Pi2.Contract
public import Spec.Pi2.Verifier
public import Spec.Pi2.Prover
public import Spec.Pi2.Data.D8tCircuit
public import Spec.Pi2.Data.S32Circuit
public import Spec.Pi2.Data.Setup
public import Spec.Recursion
import Fast.Copy

/-!
# π2 and the recursion compiled with the fast forms

π2's compiler, verifier, contract and prover and the recursion's deployments, copied after `Test/Fast/Pi1.lean` and
`Test/Fast/Membership.lean`. Each copy `f.fast` has `f`'s value, the kernel checks `f = f.fast`, and a `@[csimp]` lemma compiles `f` as
`f.fast` where this module is imported (`Fast/Copy.lean`).
-/

@[expose] public section

/-! The deployed circuits are evaluated, with the statement's code, when a program that imports them starts, and a copy
would be evaluated again: the copies read the statement's values instead. -/

namespace Test.Fast

/-- `Spec.Pi2.Data.d8tCircuit`, the statement's value. -/
def d8tCircuitKept : Spec.Pi2.Circuit := Spec.Pi2.Data.d8tCircuit

@[csimp] theorem d8tCircuit_kept : @Spec.Pi2.Data.d8tCircuit = @d8tCircuitKept := rfl

/-- `Spec.Pi2.Data.d8tCircuit8`, the statement's value. -/
def d8tCircuit8Kept : Spec.Pi2.Circuit := Spec.Pi2.Data.d8tCircuit8

@[csimp] theorem d8tCircuit8_kept : @Spec.Pi2.Data.d8tCircuit8 = @d8tCircuit8Kept := rfl

/-- `Spec.Pi2.Data.s32Circuit`, the statement's value. -/
def s32CircuitKept : Spec.Pi2.Circuit := Spec.Pi2.Data.s32Circuit

@[csimp] theorem s32Circuit_kept : @Spec.Pi2.Data.s32Circuit = @s32CircuitKept := rfl

/-- `Spec.Pi2.Data.s32Circuit8`, the statement's value. -/
def s32Circuit8Kept : Spec.Pi2.Circuit := Spec.Pi2.Data.s32Circuit8

@[csimp] theorem s32Circuit8_kept : @Spec.Pi2.Data.s32Circuit8 = @s32Circuit8Kept := rfl

end Test.Fast

fast_copy_modules Spec holding Spec.Pi2.hValues Spec.Pi2.qValues

namespace Test.Fast

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier Spec.Pi2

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

/-- `Spec.Pi2.qValues`, its entries computed by tasks. -/
def qValuesPar (spec : VerifierSpec) (wD sD kD : Array K) (hD : Array E) (alpha : E) (gammas : Nat → E) :
    Array E :=
  let m := spec.logN
  let offset := extensionOffset m
  let zvOffset := (Spec.Membership.chain offset (m + 1)).getD m 0
  parOfFn (n := 2 ^ (m + 1)) fun i ↦
    let i := i.val
    let x := offset + point i
    let zv := zvOffset + point (i >>> m)
    let zt := zhats spec x
    let inverses := batchInverse (spec.pairs.map fun p ↦ zt.getD p.logRows 0 + p.z)
    let wx := wD.getD i 0
    let cell := fun (c : Nat) ↦ kE (wD.getD (i ^^^ c) 0)
    let pushes := spec.groups.foldl (fun acc g ↦
      let selector := g.pairs.foldl (fun s p ↦ s + zv * inverses.getD p 0) 0
      acc + kE selector * (g.formula.eval (fun c ↦ cell (c ^^^ g.role)) gammas + kE wx)) 0
    let p := kE wx + pushes + kE (kD.getD i 0)
    let (ax, asg) := (alpha + kE x, alpha + kE (sD.getD i 0))
    (hD.getD i 0 * ax * asg + kE wx * asg + p * ax) * kE zv⁻¹

@[csimp] theorem qValues_eq : @Spec.Pi2.qValues = @qValuesPar := by
  funext spec wD sD kD hD alpha gammas
  simp only [Spec.Pi2.qValues, qValuesPar, parOfFn_eq]

end Test.Fast

fast_copy_modules_complete Spec
