module

public import Spec.Bytes

/-!
# Hexadecimal strings, for the runners' vectors
-/

@[expose] public section

namespace Test

/-- A hexadecimal digit's value. -/
def hexDigit (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c ∧ c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 0

/-- The bytes of a hexadecimal string. -/
def unhex (s : String) : Spec.Bytes :=
  let rec go : List Char → Spec.Bytes
    | a :: b :: rest => (16 * hexDigit a + hexDigit b).toUInt8 :: go rest
    | _ => []
  go s.toList

/-- A hexadecimal number. -/
def hexNat (s : String) : Nat := s.foldl (fun acc c ↦ 16 * acc + hexDigit c) 0

/-- An element `c0:c1:c2` of `E` in hex (`0` if malformed). -/
def hexE (s : String) : LeanVM.Parameters.E :=
  match s.splitOn ":" with
  | [a, b, c] =>
    let k (x : String) : LeanVM.Parameters.K := LeanVM.Parameters.K.ofLane (hexNat x).toUInt64
    LeanVM.Parameters.E.ofLimbs (k a) (k b) (k c)
  | _ => 0

end Test

end
