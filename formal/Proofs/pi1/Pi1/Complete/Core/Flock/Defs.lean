-- New here: the honest Flock prover's phases, named (elaborated as the prover is, without Mathlib).
module

public import Spec.Pi1.Prover.Flock

/-!
# The honest Flock prover's phases, named

`Spec.Pi1.FlockProver.zerocheckProve` and `lincheckProve` with their tables named: the eq point (`zcR`), the
tables extended in the skip's variables (`hatOf`), the lincheck's row weights (`rowWeights`). The module imports no
Mathlib, so the names elaborate to the prover's own terms and the equations are `rfl` (`zerocheckProve_eq`,
`lincheckProve_eq`).
-/

@[expose] public section

namespace Pi1.Complete.Core.Flock

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec Spec.Pi1 Spec.Pi1.FlockProver Spec.Pi1.Keccak
open LeanVM.Semantics (KeccakState)

/-- The zerocheck's eq point at `n = 14 + κ` variables. -/
def zcR (n : Nat) (c' : E) : List E := fixedChallenges ++ powSquares c' (n - nFixedChallenges)

/-- `zerocheckProve`'s extension of a packed table in the skip's variables at `zSkip`, `2^n` entries. -/
def hatOf (zSkip : E) (n : Nat) (t : Array UInt64) : Array E :=
  let tz : Array E := Array.ofFn (n := 256) fun byte ↦ byteValue (lagrange 8 zSkip) byte.val
  Array.ofFn (n := 2 ^ n) fun x ↦ tz[byteOf t[x.val / 8]! (x.val % 8)]!

/-- `lincheckProve`'s row weights at the skip's challenge and the zerocheck's point. -/
def rowWeights (zSkip : E) (chi : List E) : Array E :=
  let lag := lagrange 8 zSkip
  let low := eqTable (chi.take (packing - 3))
  let inner := eqTable ((chi.drop (packing - 3)).take (logSize - packing))
  Array.ofFn (n := 2 ^ logSize) fun r ↦ inner[r.val / 64]! * (low[(r.val / 8) % 8]! * lag[r.val % 8]!)

/-- The zerocheck's point's instance coordinates. -/
def chiRest (chi : List E) : List E := (chi.drop (packing - 3)).drop (logSize - packing)

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- **The prover's zerocheck, named.** -/
theorem zerocheckProve_eq (logN : Nat) (eqFirst : E) (z : Array UInt64) :
    zerocheckProve π logN eqFirst z = (do
      sendAll (cosetValues (logN - 3) (zcR (logN - 3) eqFirst) (FlockBlock.abWords z).1 (FlockBlock.abWords z).2 z)
      let zSkip ← sampleW π
      let out ← zcRounds π (zcR (logN - 3) eqFirst) [] (hatOf zSkip (logN - 3) (FlockBlock.abWords z).1)
        (hatOf zSkip (logN - 3) (FlockBlock.abWords z).2) (hatOf zSkip (logN - 3) z)
      send out.2.1
      send out.2.2.1
      pure (zSkip, out.1, out.2.1, out.2.2.1, out.2.2.2)) := rfl

/-- **The prover's lincheck, named.** -/
theorem lincheckProve_eq (zSkip : E) (chi : List E) (z : Array UInt64) :
    lincheckProve π zSkip chi z = (do
      let alpha ← sampleW π
      let out ← linRounds π (logSize - packing) [] (columnMarginal alpha (rowWeights zSkip chi))
        (zFold z (eqTable (chiRest chi)))
      sendAll out.2.toList
      pure (out.1.reverse ++ chiRest chi, out.2.toList)) := rfl

end With

end Pi1.Complete.Core.Flock

end
