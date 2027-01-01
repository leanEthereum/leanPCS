module

public import LeanPCS.Spec.Mldsa.Circuit.Deployed
public import LeanPCS.Spec.Plain.Circuit
public import LeanPCS.Spec.Mldsa.Fips204

/-!
# The `μ` and the signature the circuit's cells spell

The circuit's witness read off its numbered cells (cell `4 r + j` holds role `j` of row `r`, the `V` cell `j = 3`):

- `valOf cells`: the builder's sources' values: row `r` its `V` cell, the constants `0`, `1`, `3` themselves;
- `Gb.sigWires`: `run`'s first steps (`μ`'s bits, `z`'s exponent integers, the hint's bits, `w`'s section,
  `c̃ = H(μ ‖ w1)`) returning the wires of `μ`, `z`, the hint and `c̃` (`SigWires`); `deployedSigWires ()` those of
  the circuit for OpenSSL's key (from the empty builder, as `build` runs them);
- **`muOf cells`**: the `64` bytes `μ`'s wires spell;
- **`sigOf cells`**: the signature `(c̃, z, h)`: `c̃` the `64` bytes `c̃`'s wires spell; `z[j][n]` the integer `v`,
  `|v| ≤ ZMAX`, whose `g^(v + q)` its exponent integer's cell holds (`zCoeffOf`); `h[i][n]` its hint wire's bit.

A wire's bit is `1` when its value is `1`; bytes are FIPS 204's BitsToBytes of their wires' bits.
-/

@[expose] public section

namespace LeanPCS.Spec.Mldsa.Circuit

open Spec.Field Spec.Membership

/-- **The sources' values in numbered cells**: row `r` its `V` cell `cells (4 r + 3)`, the constants `0`, `1`, `3`
themselves, wire `i` the first cell reading it, a free source `0`. -/
def valOfWith (wires : Array Nat) (cells : Nat → K) : Src → K
  | .zero => 0
  | .one => 1
  | .three => three
  | .row r => cells (4 * r + 3)
  | .wire i => cells (wires.getD i Spec.Plain.plainCells)
  | .free => 0

/-- Sources in the circuit for OpenSSL's key, including the factor rows' wire inputs. -/
def valOf (cells : Nat → K) : Src → K :=
  valOfWith ((Gb.run key).run Gb.new).run.2.wires cells

/-- The bytes wires spell under `val`: BitsToBytes of their bits, a wire's bit `1` when its value is `1`. -/
def wiresBytes (val : Src → K) (ws : Array Src) : Bytes :=
  Fips204.bitsToBytes (ws.toList.map fun x => decide (val x = 1))

/-- **`z`'s coefficient an exponent integer holds** under `val`: the `v` with `|v| ≤ ZMAX` whose `g^(v + q)` is its
cell's value (the least; `0` if none). -/
def zCoeffOf (val : Src → K) (e : ExpInt) : Int :=
  match (List.range (2 * zMax + 1)).find? fun (i : Nat) =>
      decide (gexp ((i : Int) - zMax + qMod) = val e.cell) with
  | some i => (i : Int) - zMax
  | none => 0

/-- The wires of `μ` and of a signature in `run`: `μ`'s `512` bits, `z`'s `7 × 256` exponent integers, the hint's
`8 × 256` bits, `c̃`'s `512` bits. -/
structure SigWires where
  /-- `μ`'s bits. -/
  mu : Array Src
  /-- `z`'s exponent integers. -/
  zInt : Array (Array ExpInt)
  /-- The hint's bits. -/
  hBits : Array (Array Src)
  /-- `c̃`'s bits. -/
  ctilde : Array Src

/-- `run`'s steps up to `c̃ = H(μ ‖ w1)`, returning the wires of `μ` and of the signature. -/
def Gb.sigWires : GbM SigWires := do
  let mu ← Gb.muBits
  let zInt ← Gb.zInts
  let hBits ← Gb.hWeight
  let (_, w1) ← Gb.wInts hBits
  let ctilde ← Gb.shake256 (mu ++ w1) (8 * ctildeBytes)
  return ⟨mu, zInt, hBits, ctilde⟩

/-- **The wires of `μ` and of the signature** in the circuit for OpenSSL's key (a function of `()`). -/
def deployedSigWires (_ : Unit) : SigWires := (Gb.sigWires.run Gb.new).run.1

/-- The `μ` the wires spell under `val`. -/
def SigWires.muBytes (w : SigWires) (val : Src → K) : Bytes := wiresBytes val w.mu

/-- The signature the wires spell under `val`: `c̃`'s bytes, `z`'s coefficients (`zCoeffOf`), the hint's bits. -/
def SigWires.signature (w : SigWires) (val : Src → K) : Fips204.Signature where
  ctilde := wiresBytes val w.ctilde
  z := Vector.ofFn fun j : Fin 7 => Vector.ofFn fun n : Fin 256 => zCoeffOf val ((w.zInt.getD j #[]).getD n default)
  h := Vector.ofFn fun i : Fin 8 => Vector.ofFn fun n : Fin 256 =>
    decide (val ((w.hBits.getD i #[]).getD n .zero) = 1)

/-- **The `μ` numbered cells spell** in the circuit for OpenSSL's key. -/
def muOf (cells : Nat → K) : Bytes := (deployedSigWires ()).muBytes (valOf cells)

/-- **The signature numbered cells spell** in the circuit for OpenSSL's key. -/
def sigOf (cells : Nat → K) : Fips204.Signature := (deployedSigWires ()).signature (valOf cells)

end LeanPCS.Spec.Mldsa.Circuit

end
