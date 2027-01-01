module

public import LeanPCS.Spec.Bytes

/-!
# Membership: the Cantor basis and the novel basis

`crates/membership/quotient/src/domain.rs` (`s`, `beta_ext`, `point`, `chain`, `values`, `coefficients`,
`evaluate`) and `crates/membership/quotient/src/poly.rs` (`mul_x`, `div_x`, `evaluate_interleaved`).

`β₀ = 1` and `S(β_{k+1}) = β_k` for `S(x) = x² + x`, each `β_{k+1}` the preimage with its low bit clear
(`EXT_BASIS = 36` vectors). Point `i` is `B(i) = Σ_{bit k of i} β_k`; `w_k = S^k` (`chain`). A polynomial is held
by its coefficients in the novel basis `X_j = Π_{bit k of j} w_k`; `values` and `coefficients` are the additive
transform between those coefficients and the values on a coset `offset + span(β₀ … β_{m−1})`, one butterfly
layer per basis vector, in the Rust's order (its fused and parallel passes compute the same layers).
-/

@[expose] public section

namespace LeanPCS.Spec.Membership

open Spec.Field

/-- `S(x) = x² + x` (`s`). -/
def sMap (x : K) : K := x * x + x

/-- `EXT_BASIS`: the basis vectors computed. -/
def basisSize : Nat := 36

/-- A pivot of `S`'s matrix: an image and the unit vectors it is the image of. -/
abbrev Pivot : Type := UInt64 × UInt64

/-- The top bit of a nonzero word. -/
def topBit (w : UInt64) : Nat := Nat.log2 w.toNat

/-- Insert `(image, source)` into the pivots, reducing by the pivot of its top bit while there is one (`beta_ext`). -/
def insertPivot : Nat → Array Pivot → UInt64 → UInt64 → Array Pivot
  | 0, pivots, _, _ => pivots
  | fuel + 1, pivots, image, source =>
    if image = 0 then pivots
    else
      let p := pivots.getD (topBit image) (0, 0)
      if p.1 = 0 then pivots.setIfInBounds (topBit image) (image, source)
      else insertPivot fuel pivots (image ^^^ p.1) (source ^^^ p.2)

/-- `S`'s matrix reduced: the images of the unit vectors `x^j`, `j < 64`. -/
def pivots : Array Pivot :=
  (List.range 64).foldl
    (fun ps j ↦ insertPivot 64 ps (sMap (K.ofBits (2 ^ j))).lane ((1 : UInt64) <<< j.toUInt64))
    (Array.replicate 64 (0, 0))

/-- Read a target off the pivots: its preimage's bits. -/
def solveLoop : Nat → UInt64 → UInt64 → UInt64
  | 0, _, source => source
  | fuel + 1, image, source =>
    if image = 0 then source
    else
      let p := pivots.getD (topBit image) (0, 0)
      solveLoop fuel (image ^^^ p.1) (source ^^^ p.2)

/-- `S⁻¹(target)` with its low bit clear (`solve`). -/
def solve (target : K) : K := K.ofLane (solveLoop 64 target.lane 0 &&& ~~~(1 : UInt64))

/-- **The Cantor basis** `β₀ … β₃₅` (`beta_ext`). -/
def beta : Array K :=
  (List.range (basisSize - 1)).foldl (fun b _ ↦ b.push (solve (b.back?.getD 1))) #[1]

/-- `β_k`, `0` past the computed ones. -/
def betaAt (k : Nat) : K := beta.getD k 0

/-- **The point of index `i`** (`point`): `B(i) = Σ_{bit k of i} β_k`. -/
def point (i : Nat) : K :=
  (List.range basisSize).foldl (fun acc k ↦ if i.testBit k then acc + betaAt k else acc) 0

/-- `w_k(x)` for `k < count`: `w₀ = x`, `w_{k+1} = w_k² + w_k`, in `K` or `E` (`chain`). -/
def chain {α : Type} [Add α] [Mul α] (x : α) : Nat → List α
  | 0 => []
  | count + 1 => x :: chain (x * x + x) count

/-! ## The additive transform -/

/-- What the transform moves: `K`, or `E` scaled by `K` (`Module`). -/
class Scalable (M : Type) extends Add M, Inhabited M where
  /-- `λ · v`. -/
  scale : K → M → M

instance : Scalable K where
  scale l v := l * v

instance : Scalable E where
  scale l v := ofK l * v

/-- Layer `k` of the transform on `2^m` entries, forward or backward (`layers`, `forward_layer`, `inverse_layer`):
in block `j` of `2^(k+1)` entries `λ = w_k(offset) + B(2j)`, and the pair `(a, b)` at positions `p`, `p + 2^k`
becomes `(a + λ b, a + λ b + b)` forward, `(a + λ (a + b), a + b)` backward. -/
def layer {M : Type} [Scalable M] (forward : Bool) (offsetDigits : List K) (k : Nat) (a : Array M) : Array M :=
  let half := 2 ^ k
  let lambdas : Array K := Array.ofFn (n := a.size / (2 * half) + 1) fun j ↦
    offsetDigits.getD k 0 + point (2 * j.val)
  Array.ofFn (n := a.size) fun p ↦
    let r := p.val % (2 * half)
    let base := p.val - r + r % half
    let lo := a.getD base default
    let hi := a.getD (base + half) default
    let lam := lambdas.getD (p.val / (2 * half)) 0
    if forward then
      if r < half then lo + Scalable.scale lam hi else lo + Scalable.scale lam hi + hi
    else
      if r < half then lo + Scalable.scale lam (lo + hi) else lo + hi

/-- **Coefficients to values** (`values`): entry `i` of `2^m` coefficients becomes the polynomial at
`offset + B(i)`; layers `m − 1, …, 0`. -/
def values {M : Type} [Scalable M] (m : Nat) (offset : K) (coeffs : Array M) : Array M :=
  (List.range m).foldr (fun k a ↦ layer true (chain offset m) k a) coeffs

/-- **Values to coefficients** (`coefficients`): `values`' inverse, layers `0, …, m − 1`. -/
def coefficients {M : Type} [Scalable M] (m : Nat) (offset : K) (vals : Array M) : Array M :=
  (List.range m).foldl (fun a k ↦ layer false (chain offset m) k a) vals

/-- **A polynomial in the novel basis at a point given by its digits** `w_k(x)` (`evaluate`,
`evaluate_interleaved`): `Σ_j c_j Π_{bit k of j} digits_k`, the coefficients `coeffs[first + step j]`,
`j < 2^|digits|` (`0` past the array's end). -/
def novelEval (coeffs : Array K) (first step : Nat) (digits : List E) : E :=
  let start : Array E := Array.ofFn (n := 2 ^ digits.length) fun j ↦
    ofK (coeffs.getD (first + step * j.val) 0)
  (digits.foldl
    (fun (cur : Array E) d ↦
      Array.ofFn (n := cur.size / 2) fun j ↦ cur.getD (2 * j.val) 0 + d * cur.getD (2 * j.val + 1) 0)
    start).getD 0 0

/-! ## Products and quotients by the variable (`poly.rs`) -/

/-- The lowest power of two in `j > 0` (`low`). -/
def lowBit (j : Nat) : Nat := j - (j &&& (j - 1))

/-- **`mul_x`**'s words: coefficient `j` of `x F` below `2^k` is `f[j − 1] + f[j + low(j) − 1]`, `0` at `j = 0`
(`mul_x_word`). -/
def mulX {M : Type} [Add M] [Zero M] (f : Array M) : Array M :=
  Array.ofFn (n := f.size) fun j ↦
    if j.val = 0 then 0 else f.getD (j.val - 1) 0 + f.getD (j.val + lowBit j.val - 1) 0

/-- **`div_x`**: `F` with `G = x F + G(0)`, `G` of `2^k` coefficients: `f[2^k − 1] = 0` and
`f[i] = g[i + 1] + f[i + low(i + 1)]` (`0` past the end), made from the top down. -/
def divX {M : Type} [Add M] [Zero M] (g : Array M) : Array M :=
  let len := g.size
  (List.range len).foldr
    (fun i (f : Array M) ↦
      if i + 1 < len then f.set! i (g.getD (i + 1) 0 + f.getD (i + lowBit (i + 1)) 0) else f)
    (Array.replicate len 0)

end LeanPCS.Spec.Membership

end
