module

public import Spec.Pi1.Prover.Flock.Block
public import Spec.Pi1.Prover.Writer

/-!
# π1-rec4's prover: Flock on the Keccak-f block

`crates/leanvm/univariate/src/prover/flock.rs` (`prove`) and `crates/leanvm/flock` (leanVM `42422001`'s Flock prover,
`KeccakSetup::prove_zerocheck_skip`, `prove_lincheck_skip`): on `q_flock`'s words `z` (`2^logN` bits, `2^17` a
block, `qflockOf`), the messages `Spec.Pi1.verifyWalked` reads, at π1-rec4's skip of `3` (a group of the skip one
byte of the packed tables).

* **The zerocheck** (`zerocheck/skip.rs`, `prove_skip_bits`; `zerocheck.rs`, `send_round`) of `a · b + c = 0`,
  `a = A₀ z`, `b = B₀ z` (`abWords`), `c = z`, its eq point `r` the seven fixed coordinates then `c', c'², …` of the
  given `c'` (`EqPoint::Squares`): round 1's `P(λ) = Σ_x eq(r, x) (â(λ, x) b̂(λ, x) + ĉ(λ, x))` on the coset
  `λ = φ(8 + i)`, `i < 8`, `â(·, x)` the extension of byte `x` of `a` from the nodes `φ(0 … 7)` (`cosetValues`); the
  skip's challenge `z`; then one round a variable, low first, `G(X) = Σ_y eq(r_(>i), y) (â b̂ + ĉ)(…, X, y)` sent as
  `G(0) + G(1) + G_∞` and `G_∞` (`roundMessage`); `â` and `b̂` at the point.
* **The lincheck** (`lincheck.rs`, `prove_padded_capture_s_hat_v_rows`): `α`; the column marginal of
  `A₀ + α B₀ + α² I` at the row weights `L(z) ⊗ eq(row_low) ⊗ eq(chi_in)`, the constant column pinned at `α³`
  (`comb`); `z` folded at the instance point (`zFold`); the product sumcheck over the column's eleven word bits, top
  bit first, each round sent as `q(0)` and `q_∞`; the 64 slices.
-/

@[expose] public section

namespace Spec.Pi1.FlockProver

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1.Keccak Spec.Pi1.Prover
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-- `eq_table(point)`: `eq(point, i)` at every `i < 2^len`, bit `k` of `i` for `point[k]` (`eqKernel`'s stages). -/
def eqTable (point : List E) : Array E :=
  point.foldl (fun out r ↦ out.map (fun v ↦ v + v * r) ++ out.map (fun v ↦ v * r)) #[1]

/-- `lagrange_weights_naive(k, p)`: the Lagrange weights of the nodes `φ(0) … φ(count − 1)` (a subspace) at `p`,
`Π_(j ≠ s) (p + φ(j))` times `window_denominator(count)`. -/
def lagrange (count : Nat) (p : E) : Array E :=
  Array.ofFn (n := count) fun s ↦
    (List.range count).foldl (fun acc j ↦ if j = s.val then acc else acc * (p + phi j)) (windowDenominator count)

/-- `x · k` for `k ∈ K`, limb by limb. -/
def scaleK (x : E) (k : K) : E := ⟨x.c0 * k, x.c1 * k, x.c2 * k⟩

/-- `c', c'², c'⁴, …`, `count` terms (`EqPoint::Squares`). -/
def powSquares (first : E) (count : Nat) : List E :=
  (List.range count).map fun k ↦ (List.range k).foldl (fun x _ ↦ x * x) first

/-- Byte `j` of a word. -/
def byteOf (w : UInt64) (j : Nat) : Nat := ((w >>> (8 * j).toUInt64) &&& 0xFF).toNat

/-- `Σ_(s ∈ byte) weights[s]`: a byte's extension at the point whose Lagrange weights are `weights`. -/
def byteValue {α : Type} [Add α] [Zero α] [Inhabited α] (weights : Array α) (byte : Nat) : α :=
  (List.range 8).foldl (fun acc s ↦ if byte.testBit s then acc + weights[s]! else acc) 0

/-! ## The zerocheck -/

/-- **Round 1's message** (`round1`): `P(φ(8 + i))`, `i < 8`, of the packed tables `a`, `b`, `c` (`2^n` bytes each,
`2^(n−3)` words) at the eq point `r` (`n` coordinates, its first three in `K`). By the byte's products in `K`
(`φ(0 … 15)` lie in `K`), the first three coordinates' eq weights in `K`, then the others' in `E` a word. -/
def cosetValues (n : Nat) (r : List E) (a b c : Array UInt64) : List E := Id.run do
  let lw : Array (Array K) := Array.ofFn (n := 8) fun i ↦ (lagrange 8 (phi (8 + i.val))).map (·.c0)
  let table : Array (Array K) := Array.ofFn (n := 256) fun byte ↦
    Array.ofFn (n := 8) fun i ↦ byteValue lw[i.val]! byte.val
  let products : Array K := Array.ofFn (n := 8 * 65536) fun idx ↦
    let (i, ab) := (idx.val / 65536, idx.val % 65536)
    table[ab / 256]![i]! * table[ab % 256]![i]!
  let low : Array K := (eqTable (r.take 3)).map (·.c0)
  let rest := eqTable (r.drop 3)
  let mut acc : Array E := Array.replicate 8 0
  for w in List.range (2 ^ (n - 3)) do
    let (aw, bw, cw) := (a[w]!, b[w]!, c[w]!)
    if aw ||| bw ||| cw ≠ 0 then
      let mut u : Array K := Array.replicate 8 0
      for j in List.range 8 do
        let (ab, bb, cb) := (byteOf aw j, byteOf bw j, byteOf cw j)
        if ab + bb + cb ≠ 0 then
          let weight := low[j]!
          for i in List.range 8 do
            u := u.set! i (u[i]! + weight * (products[65536 * i + 256 * ab + bb]! + table[cb]![i]!))
      let e := rest[w]!
      for i in List.range 8 do
        acc := acc.set! i (acc[i]! + scaleK e u[i]!)
  pure acc.toList

/-- **A zerocheck round's message** on the tables `â`, `b̂`, `ĉ` (`2^m` entries) at the eq weights `weights` of the
variables after the round's (`2^(m−1)`): `G(0)`, `G(1)`, `G_∞`, the round's variable the low bit. -/
def roundMessage (a b c weights : Array E) : E × E × E := Id.run do
  let mut g0 : E := 0
  let mut g1 : E := 0
  let mut gInf : E := 0
  for y in List.range weights.size do
    let w := weights[y]!
    let (a0, a1, b0, b1) := (a[2 * y]!, a[2 * y + 1]!, b[2 * y]!, b[2 * y + 1]!)
    g0 := g0 + w * (a0 * b0 + c[2 * y]!)
    g1 := g1 + w * (a1 * b1 + c[2 * y + 1]!)
    gInf := gInf + w * ((a0 + a1) * (b0 + b1))
  pure (g0, g1, gInf)

/-- A table folded at `χ` in its low variable: `t(2y) + χ (t(2y) + t(2y + 1))`. -/
def foldLow (t : Array E) (chi : E) : Array E :=
  Array.ofFn (n := t.size / 2) fun y ↦ t[2 * y.val]! + chi * (t[2 * y.val]! + t[2 * y.val + 1]!)

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- **The zerocheck rounds** from the tables `â`, `b̂`, `ĉ` at the skip's challenge, over the eq coordinates `r`:
each round's `G(0) + G(1) + G_∞` and `G_∞` sent, its challenge drawn, the tables folded; the challenges and the
tables' last values. -/
def zcRounds : List E → List E → Array E → Array E → Array E → WriterM m (List E × E × E × E)
  | [], chis, a, b, c => pure (chis.reverse, a[0]!, b[0]!, c[0]!)
  | _ :: rest, chis, a, b, c => do
    let (g0, g1, gInf) := roundMessage a b c (eqTable rest)
    send (g0 + g1 + gInf)
    send gInf
    let chi ← sampleW π
    zcRounds rest (chi :: chis) (foldLow a chi) (foldLow b chi) (foldLow c chi)

/-- **The zerocheck with a skip of 3** (`prove_skip_bits`, `EqPoint::Squares` from `eqFirst`) on the packed `z` of
`2^logN` bits: the skip's challenge, the rounds' challenges, `â`, `b̂` (sent) and `ĉ` at the point. -/
def zerocheckProve (logN : Nat) (eqFirst : E) (z : Array UInt64) : WriterM m (E × List E × E × E × E) := do
  let n := logN - 3
  let r := fixedChallenges ++ powSquares eqFirst (n - nFixedChallenges)
  let (a, b) := FlockBlock.abWords z
  sendAll (cosetValues n r a b z)
  let zSkip ← sampleW π
  let lz := lagrange 8 zSkip
  let tz : Array E := Array.ofFn (n := 256) fun byte ↦ byteValue lz byte.val
  let hat := fun (t : Array UInt64) ↦ Array.ofFn (n := 2 ^ n) fun x ↦ tz[byteOf t[x.val / 8]! (x.val % 8)]!
  let (chis, vA, vB, vC) ← zcRounds π r [] (hat a) (hat b) (hat z)
  send vA
  send vB
  pure (zSkip, chis, vA, vB, vC)

end With

/-! ## The lincheck -/

/-- **The column marginal** (`marginal_walk` plus the `C = I` and pin terms): `Σ_r e(r) (A₀ + α B₀)(r, ·) + α² e`,
plus `α³` at the constant column, `e` the row weights (`2^17`). -/
def columnMarginal (alpha : E) (e : Array E) : Array E := Id.run do
  let mut out : Array E := Array.replicate (2 ^ logSize) 0
  for s in List.range (2 ^ logSize) do
    let weight := e[s]!
    let (fa, fb) := FlockBlock.rowForm s
    let weightB := alpha * weight
    for col in fa.columns do
      out := out.modify col (· + weight)
    if fa.one then out := out.modify constantColumn (· + weight)
    for col in fb.columns do
      out := out.modify col (· + weightB)
    if fb.one then out := out.modify constantColumn (· + weightB)
  let alpha2 := alpha * alpha
  for s in List.range (2 ^ logSize) do
    out := out.modify s (· + alpha2 * e[s]!)
  pure (out.modify constantColumn (· + alpha2 * alpha))

/-- **`z` folded at the instance point** (`partial_fold_packed_z`): `Σ_o eq(o) z(o, c)` at every column `c` of a
block, `eqOuter` the instances' weights. -/
def zFold (z : Array UInt64) (eqOuter : Array E) : Array E := Id.run do
  let words := 2 ^ (logSize - packing)
  let mut out : Array E := Array.replicate (2 ^ logSize) 0
  for o in List.range eqOuter.size do
    let weight := eqOuter[o]!
    for w in List.range words do
      let word := z[words * o + w]!
      if word ≠ 0 then
        for bit in List.range 64 do
          if (word >>> bit.toUInt64) &&& 1 = 1 then
            out := out.modify (64 * w + bit) (· + weight)
  pure out

/-- A lincheck round's message on the two tables, its variable the top bit: `q(0)`, `q(1)`, `q_∞`. -/
def topMessage (u v : Array E) : E × E × E := Id.run do
  let half := u.size / 2
  let mut e0 : E := 0
  let mut e1 : E := 0
  let mut eInf : E := 0
  for i in List.range half do
    let (u0, u1, v0, v1) := (u[i]!, u[half + i]!, v[i]!, v[half + i]!)
    e0 := e0 + u0 * v0
    e1 := e1 + u1 * v1
    eInf := eInf + (u0 + u1) * (v0 + v1)
  pure (e0, e1, eInf)

/-- A table folded at `r` in its top variable: `t(i) + r (t(i) + t(half + i))`. -/
def foldTop (t : Array E) (r : E) : Array E :=
  let half := t.size / 2
  Array.ofFn (n := half) fun i ↦ t[i.val]! + r * (t[i.val]! + t[half + i.val]!)

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- **The lincheck's rounds** (`count` of them): `q(0)` and `q_∞` sent, the challenge drawn, both tables folded; the
challenges (first first) and the folded `z`. -/
def linRounds : Nat → List E → Array E → Array E → WriterM m (List E × Array E)
  | 0, rs, _, v => pure (rs.reverse, v)
  | count + 1, rs, u, v => do
    let (e0, _, eInf) := topMessage u v
    send e0
    send eInf
    let r ← sampleW π
    linRounds count (r :: rs) (foldTop u r) (foldTop v r)

/-- **The lincheck** after the zerocheck's skip challenge and point (`prove_lincheck_skip`): `α`, the rounds, the
64 slices sent; the slices' point (the rounds' challenges, last first, then the instance coordinates) and the
slices. -/
def lincheckProve (zSkip : E) (chi : List E) (z : Array UInt64) : WriterM m (List E × List E) := do
  let rowLow := chi.take (packing - 3)
  let rest := chi.drop (packing - 3)
  let chiIn := rest.take (logSize - packing)
  let chiRest := rest.drop (logSize - packing)
  let alpha ← sampleW π
  let lag := lagrange 8 zSkip
  let low := eqTable rowLow
  let inner := eqTable chiIn
  let e := Array.ofFn (n := 2 ^ logSize) fun r ↦
    inner[r.val / 64]! * (low[(r.val / 8) % 8]! * lag[r.val % 8]!)
  let (rounds, slices) ← linRounds π (logSize - packing) [] (columnMarginal alpha e) (zFold z (eqTable chiRest))
  sendAll slices.toList
  pure (rounds.reverse ++ chiRest, slices.toList)

end With

end Spec.Pi1.FlockProver

namespace Spec.Pi1.Prover

open LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-- **Flock's prover** (`flock::prove`) at `logN = 17 + h_SHA3` variables, over `π`, from the zerocheck's first eq
coordinate `eqFirst` (drawn before), on `q_flock`'s words (`qflockOf`): the zerocheck, the lincheck, the slices,
written as `verifyWalked` reads them at a skip of 3; the slices' point and values, or `none` if the words are not
`2^(logN − 6)` or fewer than eight blocks. -/
def flockProve {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) (logN : Nat) (eqFirst : E)
    (z : Array K) : WriterM m (Option (List E × List E)) := do
  if z.size ≠ 2 ^ (logN - packing) ∨ logN < Keccak.logSize + 3 then return none
  let words := z.map (·.lane)
  let (zSkip, chi, _, _, _) ← FlockProver.zerocheckProve π logN eqFirst words
  some <$> FlockProver.lincheckProve π zSkip chi words

end Spec.Pi1.Prover

end
