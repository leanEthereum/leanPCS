module

public import LeanPCS.Spec.Mldsa.Circuit.Deployed
public import LeanPCS.Spec.Mldsa.Fips204

/-!
# The deployed key as FIPS 204's, and its evaluated checks

The circuit is built for OpenSSL 3.6.2's ML-DSA-87 key expanded (`key`, arrays of naturals, `Data`). Here:

- `fipsKey key`: that expanded key as FIPS 204's (`Spec.Mldsa.Fips204.ExpandedKey`), the key `verifyMu` reads;
- **`deployedKeyBoundCheck`**: every `t̂[i][s] ≤ q` (what the pointwise check's specification asks of the key);
- `opensslPk`: OpenSSL's public key bytes (`Data.pkHex`, the vector file's `pk`);
- **`pkKeyCheck`**: `opensslPk` has `pkBytes` bytes, and FIPS 204's ExpandA and `NTT(t1·2^d)` of `pkDecode opensslPk`
  (`Spec.Mldsa.Fips204.expandKey`) are the circuit's key.

`lake exe mldsa-soundness-check` evaluates both checks.
-/

@[expose] public section

namespace LeanPCS.Spec.Mldsa.Circuit

/-- **The circuit's expanded key as FIPS 204's**: `Â[r][j][n]` and `t̂[r][n]` as integers. -/
def fipsKey (key : ExpandedKey) : Spec.Mldsa.Fips204.ExpandedKey where
  aHat := Vector.ofFn fun r : Fin 8 => Vector.ofFn fun j : Fin 7 => Vector.ofFn fun n : Fin 256 => (key.a r j n : Int)
  tHat := Vector.ofFn fun r : Fin 8 => Vector.ofFn fun n : Fin 256 => (key.t r n : Int)

/-- **Every `t̂[i][s] ≤ q`**, checked (`i < 8`, `s < 256`). -/
def keyBoundCheck (key : ExpandedKey) : Bool :=
  (List.range kRows).all fun i => (List.range nCoeffs).all fun s => decide (key.t i s ≤ qMod)

/-- **The evaluated check of the deployed key's bound** (a function of `()`, evaluated when called). -/
def deployedKeyBoundCheck (_ : Unit) : Bool := keyBoundCheck key

/-- Bytes of hexadecimal digits, two a byte (`hexDigit`). -/
def bytesOfHex (s : String) : Spec.Bytes :=
  let d := s.toList.toArray
  (List.range (d.size / 2)).map fun i =>
    (16 * hexDigit (d.getD (2 * i) '0') + hexDigit (d.getD (2 * i + 1) '0')).toUInt8

/-- **OpenSSL's public key**, `2592` bytes (a function of `()`, decoded when called). -/
def opensslPk (_ : Unit) : Spec.Bytes := bytesOfHex Data.pkHex

/-- **A public key expands to an expanded key**, checked: FIPS 204's `expandKey (pkDecode pk)` (ExpandA,
`NTT(t1·2^d)`) exists and its `Â` and `t̂` are `fipsKey key`'s. -/
def keyMatch (pk : Spec.Bytes) (key : ExpandedKey) : Bool :=
  match Spec.Mldsa.Fips204.expandKey (Spec.Mldsa.Fips204.pkDecode pk) with
  | some k => decide (k.aHat = (fipsKey key).aHat) && decide (k.tHat = (fipsKey key).tHat)
  | none => false

/-- **OpenSSL's public key has `pkBytes` bytes and expands to the circuit's key**, checked (its length, `keyMatch`; a
function of `()`, evaluated when called). -/
def pkKeyCheck (_ : Unit) : Bool :=
  (opensslPk ()).length == Spec.Mldsa.Fips204.pkBytes && keyMatch (opensslPk ()) key

end LeanPCS.Spec.Mldsa.Circuit

end
