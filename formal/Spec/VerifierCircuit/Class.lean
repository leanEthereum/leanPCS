module

public import Spec.VerifierCircuit.Multilinear

/-! # The class of a run among the classes of a range

A size between two bounds is the one-hot vector of its value. A value that each class of the range shares is a
constant and records no gate. `mux` and `assertEqIf` are the selection and the guarded equality of a switched unit.
-/

@[expose] public section

namespace Spec.VerifierCircuit

open LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

deriving instance DecidableEq for Val

/-- `on` where `sel` is one, `off` where it is zero: `sel (on + off) + off`. A constant selector records no gate. -/
def mux (sel on off : Val) : Build Val := do
  if sel = .constant 1 then return on
  if sel = .constant 0 then return off
  (← sel.mul (← on.add off)).add off

/-- The constraint `sel (a + b) = 0`: `a = b` where `sel` is one. A constant selector gives `a = b` or nothing. Two
different constants fail, since the guard would force the selector to zero. -/
def assertEqIf (sel a b : Val) : Build Unit := do
  if sel = .constant 1 then return ← a.assertEq b
  if sel = .constant 0 then return
  let difference ← a.add b
  if difference ≠ .constant 0 then
    guard (difference ≠ .constant (← difference.value))
    (← sel.mul difference).assertEq (.constant 0)

/-- A size between two bounds as the one-hot vector of its value: `entries[k - low] = [value = k]`. `value` is the hint
of the witness. -/
structure OneHot where
  low : Nat
  value : Nat
  entries : List Val

namespace OneHot

/-- The one-hot of `value` in `low..=high`: boolean hints of `value - low`, their equality table, and the entries past
`high` pinned to zero. The caller gives a hint in `low..=high`. -/
def new (low high value : Nat) : Build OneHot := do
  guard (low ≤ high ∧ low ≤ value ∧ value ≤ high)
  let width := log2Ceil (high - low + 1)
  let index := value - low
  guard (index < 2 ^ width)
  let bits ← booleans ((List.range width).map index.testBit)
  let entries ← eqKernel bits
  for outside in entries.drop (high - low + 1) do outside.assertEq (.constant 0)
  return ⟨low, value, entries.take (high - low + 1)⟩

def high (o : OneHot) : Nat := o.low + o.entries.length - 1

/-- Adds `entry` to the sum of the first pair of `value`, or appends `(value, entry)`. -/
def addTo (distinct : List (Val × Val)) (entry value : Val) : Build (List (Val × Val)) := do
  match distinct with
  | [] => return [(value, entry)]
  | (v, sum) :: rest =>
    if v = value then return (v, ← sum.add entry) :: rest
    return (v, sum) :: (← addTo rest entry value)

/-- `sum_k values[k - low] [value = k]`, with the entries of one value summed first. The value itself when all are
equal. -/
def select (o : OneHot) (values : List Val) : Build Val := do
  guard (values.length = o.entries.length)
  let first :: _ := values | failure
  if values.all (· = first) then return first
  let distinct ← (o.entries.zip values).foldlM (fun distinct (entry, value) => addTo distinct entry value) []
  (distinct.filter (·.1 ≠ .constant 0)).foldlM (fun acc (value, sum) => do acc.add (← sum.mul value)) (.constant 0)

/-- The mask `[j < value]` for each `j < high`, the constant one below `low`. The sums run from the top entry down. -/
def mask (o : OneHot) : Build (List Val) := do
  let (above, _) ← (o.entries.drop 1).reverse.foldlM (fun (mask, above) entry => do
    let above ← above.add entry
    return (above :: mask, above)) ([], Val.constant 0)
  return List.replicate o.low (.constant 1) ++ above

end OneHot

end Spec.VerifierCircuit
