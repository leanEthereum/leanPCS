module

public import LeanPCS.Spec.Mldsa.Circuit.Data
public import LeanPCS.Spec.Membership.Half

/-!
# ML-DSA-87's circuit for OpenSSL's key, and its evaluated check

The expanded key of `Spec.Mldsa.Circuit.Data` decoded (`key`), the circuit for it (`deployed`, `build key`), its padded
wiring (`deployedSigma`), and `deployedOkCheck`, which `lake exe mldsa-soundness-check` evaluates: the Rust's
value-free assertions hold (`build`'s flag).
-/

@[expose] public section

namespace LeanPCS.Spec.Mldsa.Circuit

open Spec.Membership

/-- A hexadecimal digit's value (`0` for any other character). -/
def hexDigit (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else 0

/-- Values of six hexadecimal digits each (three big-endian bytes). -/
def hexValues (s : String) : Array Nat :=
  let digits := (s.toList.map hexDigit).toArray
  (Array.range (digits.size / 6)).map fun i ↦
    (List.range 6).foldl (fun acc k ↦ 16 * acc + digits.getD (6 * i + k) 0) 0

/-- **OpenSSL's expanded key** (`Data.tHatHex`, `Data.aHatHex`): `t̂[i]` the values `256 i … 256 i + 255`, `Â[i][j]`
the values `256 (7 i + j) …`. -/
def key : ExpandedKey :=
  let t := hexValues Data.tHatHex
  let a := hexValues Data.aHatHex
  { tHat := (Array.range kRows).map fun i ↦ t.extract (256 * i) (256 * (i + 1))
    aHat := (Array.range kRows).map fun i ↦ (Array.range lCols).map fun j ↦
      a.extract (256 * (lCols * i + j)) (256 * (lCols * i + j + 1)) }

/-- **The circuit for OpenSSL's key** (`build key`) and its assertions' flag; a function of `()`: a compiled constant
would be evaluated when every program importing this module starts. -/
def deployed (_ : Unit) : Membership.Circuit × Bool := build key

/-- **The circuit's padded wiring** `σ` (`paddedSigma`, `2^24` successors), on which v5p's game runs; a function of
`()`, as `deployed`. -/
def deployedSigma (_ : Unit) : Array Nat := paddedSigma (deployed ()).1

/-- **The evaluated check** of the circuit for OpenSSL's key: the Rust's value-free assertions hold (`build`'s flag,
the builder's final `ok`, which the gadgets' specifications take). -/
def deployedOkCheck (_ : Unit) : Bool := (deployed ()).2

end LeanPCS.Spec.Mldsa.Circuit

end
