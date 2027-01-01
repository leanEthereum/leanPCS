module

public import LeanPCS.Spec.Mldsa.Fips204.Params

/-!
# ML-DSA-87: the ring and the NTT

FIPS 204 §7.5: polynomials of `R_q = ℤ_q[X]/(X^256 + 1)` as their 256 integer coefficients (`Poly`; reduced mod `q`
where the standard reduces), the NTT (Algorithm 41) and its inverse (Algorithm 42) with the twiddles
`zetas[m] = ζ^BitRev8(m) mod q` (Algorithm 43, Appendix B), and the NTT domain's sums and products (Algorithms
44–48). `crates/mldsa/circuit/src/mldsa.rs`: `zetas`, `ntt`, `intt`, `pointwise`, `add`, `sub`.

The standard's loops are folds: a layer of the NTT is `len = 128 / 2^ℓ`, its blocks `start = 2 · len · b` for
`b < 2^ℓ`, and the counter `m`, which the standard increments before each block from `0`, is `2^ℓ + b` there; a layer of
the inverse is `len = 2^ℓ`, its blocks `b < 2^(7−ℓ)`, and `m`, decremented before each block from `256`, is
`2^(8−ℓ) − 1 − b`. Every operation reduces mod `q` (`Int.emod`, into `[0, q)`) as the standard's steps do, so the
outputs are canonical whatever integers come in.
-/

@[expose] public section

namespace LeanPCS.Spec.Mldsa.Fips204

/-- A polynomial of `R` or `R_q`, or an element of `T_q` (the NTT domain): its 256 coefficients. -/
abbrev Poly := Vector Int 256

/-- The zero polynomial. -/
def Poly.zero : Poly := Vector.replicate 256 0

/-- `x mod q`, in `[0, q)`. -/
def modQ (x : Int) : Int := x % (q : Int)

/-- `BitRev8(m)` (Algorithm 43): the byte `m`'s eight bits reversed. -/
def bitRev8 (m : Nat) : Nat := (List.range 8).foldl (fun acc i ↦ acc + (m / 2 ^ (7 - i) % 2) * 2 ^ i) 0

/-- `b^e mod q`, by `e` products. -/
def powMod (b : Int) : (e : Nat) → Int
  | 0 => 1
  | e + 1 => modQ (b * powMod b e)

/-- `zetas[m] = ζ^BitRev8(m) mod q`, `m < 256` (Appendix B; `zetas`). -/
def zetaAt (m : Nat) : Int := powMod (zeta : Int) (bitRev8 m)

/-- The table `zetas` (Appendix B), computed once. -/
def zetas : Vector Int 256 := Vector.ofFn fun m ↦ zetaAt m

/-- One butterfly of the NTT (steps 12–14): `t = z · w[j + len]`, `w[j + len] = w[j] − t`, `w[j] = w[j] + t`. -/
def nttButterfly (z : Int) (len : Nat) (w : Poly) (j : Nat) : Poly :=
  let t := modQ (z * w[j + len]!)
  let w := w.setIfInBounds (j + len) (modQ (w[j]! - t))
  w.setIfInBounds j (modQ (w[j]! + t))

/-- One layer of the NTT (steps 7–17), `len = 2^(7−ℓ)`: block `b` at `start = 2 · len · b` with `m = 2^ℓ + b`. -/
def nttLayer (w : Poly) (layer : Nat) : Poly :=
  let len := 2 ^ (7 - layer)
  (List.range (2 ^ layer)).foldl (fun w b ↦
    let z := zetas[2 ^ layer + b]!
    (List.range len).foldl (fun w i ↦ nttButterfly z len w (2 * len * b + i)) w) w

/-- **NTT** (Algorithm 41): the eight layers, `len = 128, 64, …, 1` (`ntt`). -/
def ntt (w : Poly) : Poly := (List.range 8).foldl nttLayer (w.map modQ)

/-- One butterfly of the inverse NTT (steps 12–15): `w[j] = t + w[j + len]`, `w[j + len] = z · (t − w[j + len])`. -/
def inttButterfly (z : Int) (len : Nat) (w : Poly) (j : Nat) : Poly :=
  let t := w[j]!
  let u := w[j + len]!
  let w := w.setIfInBounds j (modQ (t + u))
  w.setIfInBounds (j + len) (modQ (z * modQ (t - u)))

/-- One layer of the inverse NTT (steps 7–18), `len = 2^ℓ`: block `b` at `start = 2 · len · b` with
`m = 2^(8−ℓ) − 1 − b` and `z = −zetas[m]`. -/
def inttLayer (w : Poly) (layer : Nat) : Poly :=
  let len := 2 ^ layer
  (List.range (2 ^ (7 - layer))).foldl (fun w b ↦
    let z := - zetas[2 ^ (8 - layer) - 1 - b]!
    (List.range len).foldl (fun w i ↦ inttButterfly z len w (2 * len * b + i)) w) w

/-- `f = 256⁻¹ mod q` (step 21). -/
def nInv : Int := 8347681

/-- **NTT⁻¹** (Algorithm 42): the eight layers, `len = 1, 2, …, 128`, then every coefficient times `f` (`intt`). -/
def intt (w : Poly) : Poly := ((List.range 8).foldl inttLayer (w.map modQ)).map fun x ↦ modQ (nInv * x)

/-- `AddNTT` (Algorithm 44), also `R_q`'s sum: coefficient-wise, mod `q`. -/
def addPoly (a b : Poly) : Poly := Vector.ofFn fun i ↦ modQ (a[i] + b[i])

/-- The difference, coefficient-wise, mod `q`. -/
def subPoly (a b : Poly) : Poly := Vector.ofFn fun i ↦ modQ (a[i] - b[i])

/-- `MultiplyNTT` (Algorithm 45): the product in `T_q`, coefficient-wise, mod `q`. -/
def mulNtt (a b : Poly) : Poly := Vector.ofFn fun i ↦ modQ (a[i] * b[i])

end LeanPCS.Spec.Mldsa.Fips204

end
