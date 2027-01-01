module

public import LeanPCS.Spec.Mldsa.Circuit.Keccak
public import LeanPCS.Spec.Mldsa.Circuit.Finish
public import LeanPCS.Spec.Mldsa.Fips204.Ntt

/-!
# ML-DSA-87's circuit: the verification circuit

`crates/mldsa/circuit/src/circuit.rs` (`run`, `build`, `ntt`, `assert_congruent`, `sample_in_ball`, `LOG_ROWS`,
`MSG_TAG`) and the constants of `crates/mldsa/circuit/src/mldsa.rs` it reads (`Q`, `N`, `K`, `L`, `TAU`, `GAMMA1`,
`GAMMA2`, `BETA`, `OMEGA`, `CTILDE_BYTES`, `ZETA`, `zetas`, `ExpandedKey`).

The circuit of FIPS 204's Verify_internal on `μ` for one public key, its expanded `Â` and `t̂ = NTT(t1·2^d)`
constants of the wiring; the signature `(c̃, z, h)` is the witness, which the rows do not depend on (so it is not an
argument here: the Rust's loops over `z`, `h` and `w` run over their fixed shapes). In the Rust's order: `μ`'s `512`
bits; `z`'s range and exponent integers; `h`'s weight; `w'_approx` by its decomposition and UseHint; `c̃ = H(μ ‖ w1)`;
SHAKE256 of `c̃`; SampleInBall; `c`'s exponent integers; the NTTs of `z`, `c`, `w`; the slot-by-slot congruences
`Â∘ẑ − ĉ∘t̂ ≡ NTT(w)`; the message `h40("mldsa87-msg", μ)` and its public words.
-/

@[expose] public section

namespace LeanPCS.Spec.Mldsa.Circuit

open Spec.Field Spec.Membership

/-! ## Constants

FIPS 204's parameters (`Spec.Mldsa.Fips204`), under the Rust's names. -/

/-- `Q`: ML-DSA's modulus. -/
def qMod : Nat := Fips204.q

/-- `N`: a polynomial's coefficients. -/
def nCoeffs : Nat := Fips204.n

/-- `K`: the rows of `Â`, the polynomials of `t` and `w`. -/
def kRows : Nat := Fips204.k

/-- `L`: the columns of `Â`, the polynomials of `z`. -/
def lCols : Nat := Fips204.l

/-- `TAU`: the nonzero coefficients of `c`. -/
def tau : Nat := Fips204.tau

/-- `GAMMA1`: `z`'s range. -/
def gammaOne : Nat := Fips204.gamma1

/-- `GAMMA2`: the low-order rounding range, `(q − 1) / 32`. -/
def gammaTwo : Nat := Fips204.gamma2

/-- `BETA`: `τ · η`. -/
def beta : Nat := Fips204.beta

/-- `OMEGA`: the most hints. -/
def omega : Nat := Fips204.omega

/-- `CTILDE_BYTES`: `c̃`'s bytes. -/
def ctildeBytes : Nat := Fips204.ctildeBytes

/-- `ZETA`: `ζ = 1753`, a primitive 512-th root of unity mod `q`. -/
def zeta : Nat := Fips204.zeta

/-- `LOG_ROWS`: the circuit's rows, `2^22`. -/
def logRows : Nat := 22

/-- `MSG_TAG`: the tag of the frame's message `h40("mldsa87-msg", μ)`. -/
def msgTag : Bytes := ascii "mldsa87-msg"

/-- `ZMAX = γ1 − β − 1`: `|z| ≤ ZMAX`. -/
def zMax : Nat := gammaOne - beta - 1

/-- `zetas`: `ζ^BitRev8(m) mod q`, `m < 256`, the NTT's twiddles (FIPS 204, Appendix B; `pow_mod`, `reverse_bits`). -/
def zetas : Array Nat := (Array.range nCoeffs).map fun m ↦ Nat.pow zeta (Fips204.bitRev8 m) % qMod

/-- `ExpandedKey`: the public key as the circuit is built for it, `Â[i][j][s]` (`i < 8`, `j < 7`, `s < 256`) and
`t̂[i][s]`, in the NTT domain, in `[0, q)`. -/
structure ExpandedKey where
  aHat : Array (Array (Array Nat))
  tHat : Array (Array Nat)

/-- `Â[i][j][s]`. -/
def ExpandedKey.a (key : ExpandedKey) (i j s : Nat) : Nat := ((key.aHat.getD i #[]).getD j #[]).getD s 0

/-- `t̂[i][s]`. -/
def ExpandedKey.t (key : ExpandedKey) (i s : Nat) : Nat := (key.tHat.getD i #[]).getD s 0

/-- `byte_bits` of constant bytes as wires (`constant_bits`): bit `i` bit `i % 8` of byte `i / 8`. -/
def constantBits (bytes : Bytes) : Array Src :=
  (Array.range (8 * bytes.length)).map fun i ↦
    if (bytes.getD (i / 8) 0 >>> (i % 8).toUInt8) &&& 1 = 1 then .one else .zero

namespace Gb

/-! ## The pieces -/

/-- `fractions`: for each twiddle choose the centred `a ≡ b ζ` with least `(max(|a|, b), b)`.
The denominators run in increasing order, so ties keep the earlier pair. -/
def fractions : Array (Int × Int) := zetas.map fun z ↦ Id.run do
  let mut best : Int × Int := (0, qMod)
  for b in [1:Nat.sqrt qMod + 1] do
    let r : Int := (b * z % qMod : Nat)
    let a := if r > (qMod : Int) / 2 then r - qMod else r
    if max a.natAbs b < max best.1.natAbs best.2.toNat then best := (a, b)
  return best

/-- `ntt`: the forward NTT (FIPS 204, Algorithm 41) on exponent integers, lazily reduced: for `len = 128, 64, …, 1`
and each block (`m` counting from `1`), each `j` of the block: `t = ζ_m · a[j + len]` reduced to `23` bits,
`a[j + len] ← a[j] + 2q − t`, `a[j] ← a[j] + t`. -/
def ntt (a : Array ExpInt) : GbM (Array ExpInt) := do
  let mut a := a
  let mut m := 0
  for layer in [0:8] do
    let len := 128 >>> layer
    for blk in [0:2 ^ layer] do
      let start := 2 * len * blk
      m := m + 1
      for j in [start:start + len] do
        let t ← scaleReduce (a.getD (j + len) default) (zetas.getD m 0) (fractions.getD m (0, 0)) qMod 23
        let hi ← subLazy (a.getD j default) t (2 * qMod)
        let lo ← add (a.getD j default) t
        a := (a.set! (j + len) hi).set! j lo
  return a

/-- `assert_congruent`: `lhs ≡ x (mod q)`, both `≥ 0`: `lhs + qM = x + qk`, `M = ⌊x.hi / q⌋ + 1`, `k`'s bits free,
as many as the bit length of `⌊(lhs.hi + qM − x.lo) / q⌋`. -/
def assertCongruent (lhs x : ExpInt) : GbM Unit := do
  let m := x.hi.tdiv qMod + 1
  let lhs ← addConst lhs (qMod * m)
  let kbits := bitLen ((lhs.hi - x.lo).tdiv qMod)
  let kb ← bits kbits
  let qk ← intFromBits kb ((Array.range kbits).map fun i ↦ (qMod : Int) * 2 ^ i) 0
  let rhs ← add x qk
  assertIntEq lhs rhs

/-- `sample_in_ball`'s first part: the bytes `8 … 135` of the stream read in order, each accepted (`byte ≤ i`, `i`
a nine-bit register from `196`, incremented on acceptance) or not; the `t`-th accepted byte selected by a one-hot
count and packed into a `K` word; at the end the register must have reached `256` (all `60` steps in the block).
Returns the selected words. -/
def selectBytes (stream : Array Src) : GbM (Array Src) := do
  let first := nCoeffs - tau
  let mut iReg : Array Src := (Array.range 9).map fun k ↦ if (first >>> k) % 2 = 1 then .one else .zero
  let mut count : Array Src := (Array.range (tau + 1)).map fun t ↦ if t = 0 then .one else .zero
  let mut selected : Array Src := Array.replicate tau .zero
  for p in [8:136] do
    let byte := stream.extract (8 * p) (8 * p + 8)
    let gtB ← gt byte (iReg.extract 0 8)
    let stop ← or gtB (iReg.getD 8 .zero)
    let accept ← not stop
    let mut carry := accept
    for k in [0:9] do
      let bitK := iReg.getD k .zero
      let s ← xor bitK carry
      carry ← mul bitK carry
      iReg := iReg.set! k s
    let packed ← pack byte
    for t in [0:min tau (p - 7)] do
      let sel ← mul accept (count.getD t .zero)
      let term ← mul sel packed
      selected := selected.set! t (← xor (selected.getD t .zero) term)
    for t' in [0:tau + 1] do
      let t := tau - t'
      let prev := if t = 0 then Src.zero else count.getD (t - 1) .zero
      count := count.set! t (← mux accept (count.getD t .zero) prev)
  assertEq (iReg.getD 8 .zero) .one
  return selected

/-- The one-hot vector of eight bits, most significant first (`sample_in_ball`'s `onehot`): from `[1]`, each bit
`b` (from the top) splits every entry `e` into `andn(b, e)`, `mul(e, b)`, in order. -/
def oneHot (jb : Array Src) : GbM (Array Src) := do
  let mut onehot : Array Src := #[.one]
  for k in [0:jb.size] do
    let b := jb.getD (jb.size - 1 - k) .zero
    let mut next : Array Src := #[]
    for e in onehot do
      next := next.push (← andn b e)
      next := next.push (← mul e b)
    onehot := next
  return onehot

/-- `sample_in_ball`'s steps: for the `t`-th selected word, at `i = 196 + t`: its eight bits free and repacked equal
to it, their one-hot, `c[i] ← c[j]` (the sum of `onehot[k] · c[k]`, `k < i`), then `c[k] ← mux(onehot[k], c[k], s)`
for `k ≤ i`, `s = (sign, 1, 3)` (`2` for `+1`, `1` for `−1`). -/
def ballSteps (stream selected : Array Src) : GbM (Array Src) := do
  let first := nCoeffs - tau
  let mut c : Array Src := Array.replicate nCoeffs .zero
  for t in [0:selected.size] do
    let packed := selected.getD t .zero
    let i := first + t
    let jb ← bits 8
    let repacked ← pack jb
    assertEq repacked packed
    let onehot ← oneHot jb
    let mut old := Src.zero
    for k in [0:i] do
      let term ← mul (onehot.getD k .zero) (c.getD k .zero)
      old ← xor old term
    c := c.set! i old
    let s ← row (stream.getD t .zero) .one .three
    for k in [0:i + 1] do
      c := c.set! k (← mux (onehot.getD k .zero) (c.getD k .zero) s)
  return c

/-- `sample_in_ball` (FIPS 204, Algorithm 29) on the `1088` bits of `SHAKE256(c̃)`'s first block: `c` as `K` values,
`0` for `0`, `2` for `+1`, `1` for `−1` (the signs the stream's first `64` bits). -/
def sampleInBall (stream : Array Src) : GbM (Array Src) := do
  let selected ← selectBytes stream
  ballSteps stream selected

/-! ## The circuit -/

/-- `run`'s `μ`: `512` free bits. -/
def muBits : GbM (Array Src) := bits 512

/-- `run`'s `z`: per coefficient (`7 × 256`), `z + ZMAX` in `20` free bits, at most `2 ZMAX`, and its exponent
integer `z + q` (offset `q − ZMAX`). -/
def zInts : GbM (Array (Array ExpInt)) := do
  let mut out := #[]
  for _ in [0:lCols] do
    let mut poly := #[]
    for _ in [0:nCoeffs] do
      let bs ← bits 20
      let over ← gtConst bs (2 * zMax)
      assertEq over .zero
      poly := poly.push (← intFromBits bs (binaryWeights 20) ((qMod : Int) - zMax))
    out := out.push poly
  return out

/-- `run`'s `h`: `8 × 256` free bits, their count plus `7` free bits equal to `ω`. Returns the hint bits. -/
def hWeight : GbM (Array (Array Src)) := do
  let mut hBits := #[]
  for _ in [0:kRows] do
    hBits := hBits.push (← bits nCoeffs)
  let all := hBits.flatten
  let weight ← intFromBits all (Array.replicate all.size 1) 0
  let (room, _) ← intBits 7
  let total ← add weight room
  let om ← konst (gexp omega)
  assertEq total.cell om
  return hBits

/-- `run`'s `w'_approx` at one coefficient: its decomposition's bits (`r1` in `4`, `e = r0 + γ2` in `19`, at most
`2γ2`, and `r1 = 0` when `e = 0`), its exponent integer, and UseHint's four output bits (`r1 ± 1 mod 16` by the sign
of `r0` when the hint `h` is set). -/
def wCoeff (h : Src) : GbM (ExpInt × Array Src) := do
  let r1b ← bits 4
  let eb ← bits 19
  let over ← gtConst eb (2 * gammaTwo)
  assertEq over .zero
  let eNonzero ← any eb
  let r1Nonzero ← any r1b
  let bad ← andn eNonzero r1Nonzero
  assertEq bad .zero
  let weights : Array Int :=
    ((Array.range 4).map fun k ↦ (2 * gammaTwo : Int) * 2 ^ k) ++ binaryWeights 19
  let w ← intFromBits (r1b ++ eb) weights ((qMod : Int) - gammaTwo)
  let positive ← gtConst eb gammaTwo
  let mut carry := Src.one
  let mut borrow := Src.one
  let mut inc : Array Src := Array.replicate 4 .zero
  let mut dec : Array Src := Array.replicate 4 .zero
  for k in [0:4] do
    let rk := r1b.getD k .zero
    inc := inc.set! k (← xor rk carry)
    carry ← mul rk carry
    dec := dec.set! k (← xor rk borrow)
    borrow ← andn rk borrow
  let mut out := #[]
  for k in [0:4] do
    let moved ← mux positive (dec.getD k .zero) (inc.getD k .zero)
    out := out.push (← mux h (r1b.getD k .zero) moved)
  return (w, out)

/-- `run`'s `w`: `wCoeff` for each coefficient (`8 × 256`, row by row); the exponent integers and `w'1`'s bits (four
a coefficient, in order). -/
def wInts (hBits : Array (Array Src)) : GbM (Array (Array ExpInt) × Array Src) := do
  let mut wInt := #[]
  let mut w1 := #[]
  for i in [0:kRows] do
    let mut poly := #[]
    for n in [0:nCoeffs] do
      let (w, out) ← wCoeff ((hBits.getD i #[]).getD n .zero)
      poly := poly.push w
      w1 := w1 ++ out
    wInt := wInt.push poly
  return (wInt, w1)

/-- `run`'s `c`: per coefficient two free bits (`−1`, `+1`), packed equal to SampleInBall's value, and its exponent
integer (`+1` weight `1`, `−1` weight `q − 1`). -/
def cInts (cCode : Array Src) : GbM (Array ExpInt) := do
  let mut out := #[]
  for k in [0:nCoeffs] do
    let mb ← bit
    let pb ← bit
    let packed ← row .three mb pb
    assertEq packed (cCode.getD k .zero)
    out := out.push (← intFromBits #[pb, mb] #[1, (qMod : Int) - 1] 0)
  return out

/-- `run`'s congruences: for each slot `(i, s)`,
`ĉ[s] · ((q − t̂[i][s]) mod q) + Σ_j ẑ[j][s] · Â[i][j][s] ≡ ŵ[i][s]`. -/
def pointwise (key : ExpandedKey) (zHat : Array (Array ExpInt)) (cHat : Array ExpInt)
    (wHat : Array (Array ExpInt)) : GbM Unit := do
  for i in [0:kRows] do
    for s in [0:nCoeffs] do
      let mut lhs ← scale (cHat.getD s default) ((qMod - key.t i s) % qMod)
      for j in [0:lCols] do
        let term ← scale ((zHat.getD j #[]).getD s default) (key.a i j s)
        lhs ← add lhs term
      assertCongruent lhs ((wHat.getD i #[]).getD s default)

/-- **`run`**: the circuit's rows for `key`, in the Rust's order; the public words' wires (`public_words` of the
message's `320` bits). -/
def run (key : ExpandedKey) : GbM (List (List Src)) := do
  let mu ← muBits
  let zInt ← zInts
  let hBits ← hWeight
  let (wInt, w1) ← wInts hBits
  let ctilde ← shake256 (mu ++ w1) (8 * ctildeBytes)
  let stream ← shake256 ctilde 1088
  let cCode ← sampleInBall stream
  let cInt ← cInts cCode
  let zHat ← zInt.mapM ntt
  let cHat ← ntt cInt
  let wHat ← wInt.mapM ntt
  pointwise key zHat cHat wHat
  let msg ← shake256 (constantBits (Frame.tag32 msgTag) ++ mu) 320
  return publicWordWires msg.toList

end Gb

/-- **`build`**: the circuit for `key` on `2^22` rows (`Gb::finish` of `run`), with whether every value-free
assertion of the Rust holds. -/
def build (key : ExpandedKey) : Membership.Circuit × Bool :=
  let (public_, g) := (Gb.run key).run Gb.new |>.run
  Gb.finish logRows public_ g

end LeanPCS.Spec.Mldsa.Circuit

end
