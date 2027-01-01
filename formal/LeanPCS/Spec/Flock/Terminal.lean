module

public import LeanPCS.Spec.Transcript

/-!
# π1: Flock's weights and the Keccak-f block's terminal

`crates/leanvm/statement/src/flock.rs` (leanVM `42422001`'s `crates/verifier/src/flock.rs`): the univariate skip's
nodes `PHI`, its fixed challenges and its Lagrange weights. `crates/leanvm/statement/src/keccak_flock.rs`: the
Keccak-f[1600] block of `crates/leanvm/flock/src/keccak.rs` (`2^17` slots: a port of 32 quads `(X, Y, C, V)`, then
per round `j` the words `t_j` and the materialised state `A_j`) and its lincheck terminal, two ways:

* `structuredTerminal` (`structured_terminal`): the terminal from the block's structure (eq factors, ρ and θ as
  cyclic shifts of the packing position, corrections), a few thousand operations: the one π1's verifier checks;
* `walkedTerminal` (`walked_terminal_with::<_, KeccakWalked>`): the same value by one forward walk of the block's
  rows (`rowValues`, `row_values`), the reference.

Both are generic over the verifier's machine (`Channel`), each operation in the Rust's order.

The repository's Rust files that this text names are those of commit `9c933c59a`.
-/

@[expose] public section

namespace LeanPCS.Spec.Pi1

open Spec.Field Spec.Keccak

/-! ## The skip's nodes and weights (`flock.rs`) -/

/-- `PACKING`: 64 bits a `q_flock` word. -/
def packing : Nat := 6

/-- `K_BITS`. -/
def kBits : Nat := 64

/-- `PHI_BASIS`. -/
def phiBasis : List UInt64 :=
  [0x0000000000000001, 0x033CE8BEDDC8A656, 0x512620375ED2A108, 0x0C9E636090AAFC01,
    0xBA4F3CD82801769C, 0xBA26E7904ADB4A47, 0x467698598926DC01, 0x4418AE808B28BDD0]

/-- `phi(value)`: the `GF(2)`-linear image of the byte `value` in the `PHI` basis. -/
def phi (value : Nat) : E :=
  eK ((List.range 8).foldl (fun acc bit ↦ if value.testBit bit then acc ^^^ phiBasis.getD bit 0 else acc) 0)

/-- `MEDIUM_GENERATOR`. -/
def mediumGenerator : E := eNew 0x243F6A8885A308D3 0x13198A2E03707344 0xA4093822299F31D0

/-- `N_FIXED_CHALLENGES`. -/
def nFixedChallenges : Nat := 7

/-- `fixed_challenges()`: three `PHI` points, then `v / (1 + v)` for `v = MEDIUM_GENERATOR^(2^p)`, `p < 4`. -/
def fixedChallenges : List E :=
  let medium (p : Nat) : E :=
    let v := mediumGenerator ^ (2 ^ p)
    v * (1 + v)⁻¹
  [phi 0xF7, phi 0x53, phi 0xB5, medium 0, medium 1, medium 2, medium 3]

/-- `window_denominator(count) = (Π_(0 < k < count) PHI[k])⁻¹`. -/
def windowDenominator (count : Nat) : E := ((List.range' 1 (count - 1)).foldl (fun acc k ↦ acc * phi k) 1)⁻¹

/-! ## The Keccak-f block (`keccak_flock.rs`) -/

namespace Keccak

/-- `LOG_SIZE`: `2^17` slots a block. -/
def logSize : Nat := 17

/-- The lanes. -/
def lanes : Nat := 25

/-- The rounds. -/
def rounds : Nat := 24

/-- The port's quads. -/
def quads : Nat := 32

/-- A quad's roles. -/
def roleX : Nat := 0
/-- A quad's roles. -/
def roleY : Nat := 1
/-- A quad's roles. -/
def roleC : Nat := 2
/-- A quad's roles. -/
def roleV : Nat := 3

/-- `X_QUAD`: the quad `(x, 1, 0, x)`. -/
def xQuad : Nat := 25

/-- The word of quad `q`'s role `role` (`port_word`). -/
def portWord (q role : Nat) : Nat := 4 * q + role

/-- `CONSTANT_COLUMN`: quad 0's `Y` word, bit 0. -/
def constantColumn : Nat := 64 * portWord 0 roleY

/-- `t_word(j, l)`: the word of `t_j`'s lane `l`. -/
def tWord (j l : Nat) : Nat := 64 * (j + 2) + l

/-- `state_word(j, l)`: the word of `A_j`'s lane `l`, `-1 ≤ j ≤ 23`: the input port's `C`, a materialised state,
the output port's `X`. -/
def stateWord (j : Int) (l : Nat) : Nat :=
  if j < 0 then portWord l roleC
  else if j.toNat = rounds - 1 then portWord l roleX
  else 64 * (j.toNat + 2) + 32 + l

/-- `RHO[i]`. -/
def rho (i : Nat) : Nat := keccakRho.getD i 0

/-- `SOURCE[x + 5y] = (lane, rotation)`: `b[x, y] = rotl(θ(A)[lane], rotation)`. -/
def source : Array (Nat × Nat) :=
  (List.range 5).foldl (fun s x ↦ (List.range 5).foldl (fun s y ↦
    s.set! (y + 5 * ((2 * x + 3 * y) % 5)) (x + 5 * y, rho (x + 5 * y))) s) (Array.replicate 25 (0, 0))

/-- `shift_offsets()`: the rotations and those plus one. -/
def shiftOffsets : Array Bool :=
  (List.range 25).foldl (fun needed i ↦
    (needed.set! (rho i) true).set! ((rho i + 1) % 64) true) (Array.replicate 64 false)

/-- The offsets needed, in increasing order. -/
def neededOffsets : List Nat := (List.range 64).filter fun off ↦ shiftOffsets.getD off false

/-- `RC[j]`. -/
def rc (j : Nat) : UInt64 := keccakRC.getD j 0

/-- `lane_of(q, role)`: a port word's lane field. -/
def laneOf (q role : Nat) : Nat := (4 * q + role) % 32

end Keccak

section Generic

variable {S : Type} {M : Type → Type} [Monad M] [Channel S M] [Inhabited S]

open Channel Keccak

/-- **`lagrange_weights(count, point)`**: the barycentric weights of `PHI[:count]` at `point`, by pre and
suf products of the differences `point + PHI[node]`, the one denominator. -/
def lagrangeWeights (count : Nat) (point : S) : M (List S) := do
  let differences ← (List.range count).toArray.mapM fun node ↦ do add point (← const (phi node))
  let one₁ ← one
  let one₂ ← one
  let mut pre := Array.replicate (count + 1) one₁
  let mut suf := Array.replicate (count + 1) one₂
  for i in List.range count do
    pre := pre.set! (i + 1) (← mul pre[i]! differences[i]!)
    suf := suf.set! (count - 1 - i) (← mul suf[count - i]! differences[count - 1 - i]!)
  let denominator ← const (windowDenominator count)
  (List.range count).mapM fun i ↦ do mul (← mul pre[i]! suf[i + 1]!) denominator

/-- `lagrange_interpolate(count, values, point)`. -/
def lagrangeInterpolate (count : Nat) (values : List S) (point : S) : M S := do
  dot (← lagrangeWeights count point) values

/-- `row_low_weights(z_skip, low)`: the skip's Lagrange weights on its `k` bits, eq on the `6 − k` others (eq outer,
the skip inner). -/
def rowLowWeights (zSkip : Option S) (low : List S) : M (List S) := do
  let skip ← match zSkip with
    | some z => lagrangeWeights (2 ^ (packing - low.length)) z
    | none => pure [← one]
  let mle ← eqKernel low
  mle.toList.flatMapM fun m ↦ skip.mapM fun l ↦ mul l m

/-- `grouped(n, weights, x)`: `Σ_(g < 4, 8g < n) weights[g] Σ_(8g ≤ q < min(n, 8g + 8)) x(q)`. -/
def grouped (n : Nat) (weights : Array S) (x : Nat → M S) : M S :=
  sumMap ((List.range 4).filter fun g ↦ 8 * g < n) fun g ↦ do
    mul weights[g]! (← sumMap (List.range' (8 * g) (min n (8 * g + 8) - 8 * g)) x)

/-- `known_weights(α, chi_in, chi_in', constant_column)`: the weights of the `C = I` claim's term and of the
constant position's pin. -/
def knownWeights (alpha : S) (chiIn chiInPrime : List S) (column : Nat) : M (S × S) := do
  let constantBits ← (List.range chiInPrime.length).mapM fun bit ↦
    const (eK (((column / kBits).toUInt64 >>> bit.toUInt64) &&& 1))
  let pinWeight ← mul (← pow alpha 3) (← eqEval constantBits chiInPrime)
  let cWeight ← mul (← pow alpha 2) (← eqEval chiIn chiInPrime)
  pure (cWeight, pinWeight)

/-- **`structured_terminal(z_skip, row_low, chi_in, chi_in', s, α)`**: the Keccak-f block's lincheck terminal from
its structure, `walked_terminal_with::<_, KeccakWalked>`'s value. `E = L(z_skip) ⊗ eq(row_low, ·)` on the packing
bits, split at bit `p = max(k, 3)`; the correlations `Corr[off] = Σ_z E_z s_(z − off)` through partial
correlations computed once each; the eq factors of a word's `(lane, kind, round)` fields; the constant column's
coefficient, the diagonal terms in `Corr[0]`, and `b`'s terms by shift. -/
def structuredTerminal (zSkip : Option S) (rowLow chiIn chiInPrime s : List S) (alpha : S) : M S := do
  let k := packing - rowLow.length
  let one ← one
  let p := max k 3
  let lag ← match zSkip with
    | some z => lagrangeWeights (2 ^ k) z
    | none => pure [one]
  let mid := rowLow.take (p - k)
  let high := rowLow.drop (p - k)
  let eLow ← ((← eqKernel mid).toList.flatMapM fun m ↦ lag.mapM fun l ↦ mul l m)
  let eLow := eLow.toArray
  let eHigh ← eqKernel high
  let lo := 2 ^ p
  let nHi := 2 ^ (packing - p)
  let s := s.toArray
  let eAt (z : Nat) : M S := mul eLow[z % lo]! eHigh[z / lo]!
  -- The correlations, each partial correlation computed when first needed.
  let mut partials : Array (Option (Array S)) := Array.replicate lo none
  let mut corr := Array.replicate 64 (← zero)
  for off in neededOffsets do
    let ol := off % lo
    let oh := off / lo
    let q ← match partials[ol]! with
      | some q => pure q
      | none => do
        let q ← (List.range nHi).toArray.mapM fun mm ↦
          sumMap (List.range lo) fun zl ↦ mul eLow[zl]! s[(lo * mm + zl + 64 - ol) % 64]!
        pure q
    partials := partials.set! ol (some q)
    corr := corr.set! off (← sumMap (List.range nHi) fun zh ↦ mul eHigh[zh]! q[(zh + nHi - oh) % nHi]!)
  let es := corr[0]!
  -- The eq factors of a word: lane, kind, round field.
  let lr ← eqKernel (chiIn.take 5)
  let rd ← eqKernel (chiIn.drop 6)
  let lh ← eqKernel (chiInPrime.take 5)
  let rh ← eqKernel (chiInPrime.drop 6)
  let kr5 := chiIn[5]!
  let kh5 := chiInPrime[5]!
  let kd := #[← add one kr5, kr5]
  let kh := #[← add one kh5, kh5]
  let krG ← (List.range 4).toArray.mapM fun g ↦ mul kd[g % 2]! rd[g / 2]!
  let khG ← (List.range 4).toArray.mapM fun g ↦ mul kh[g % 2]! rh[g / 2]!
  let krhG ← (List.range 4).toArray.mapM fun g ↦ mul krG[g]! khG[g]!
  let rx ← (List.range lanes).toArray.mapM fun q ↦ mul lr[laneOf q roleX]! krG[q / 8]!
  let pc ← (List.range lanes).toArray.mapM fun q ↦ mul lh[laneOf q roleC]! khG[q / 8]!
  -- The constant column's coefficient, the pin's α³ with it.
  let sumLr ← sumList (lr.toList.take lanes)
  let sumRdA ← sumList ((rd.toList.drop 2).take (rounds - 1))
  let sumRdT ← add sumRdA rd[rounds + 1]!
  let tOne ← mul (← mul kd[0]! sumLr) sumRdT
  let mut rcMid ← zero
  let mut rcLast ← zero
  for z in List.range 64 do
    let roundsSet := (List.range rounds).filter fun j ↦ (rc j >>> z.toUInt64) &&& 1 = 1
    if !roundsSet.isEmpty then
      let ez ← eAt z
      let midSum ← sumList ((roundsSet.filter (· < rounds - 1)).map fun j ↦ rd[j + 2]!)
      rcMid ← add rcMid (← mul ez midSum)
      if roundsSet.contains (rounds - 1) then
        rcLast ← add rcLast ez
  let rcOne ← add (← mul (← mul lr[0]! kd[1]!) rcMid) (← mul rx[0]! rcLast)
  let yWords ← mul (← add rd[0]! rd[1]!) (← sumList ((List.range 8).map fun a ↦ lr[laneOf a roleY]!))
  let constants ← add (← mul (← eAt 0) yWords)
    (← mul (← mul (← eAt 1) krG[3]!) (← add lr[laneOf xQuad roleX]! lr[laneOf xQuad roleV]!))
  let bOne ← add (← add (← add (← mul (← mul kd[1]! sumLr) sumRdA) (← sumList rx.toList))
      (← grouped lanes krG fun q ↦ pure lr[laneOf q roleC]!))
    (← grouped lanes krG fun q ↦ pure lr[laneOf q roleV]!)
  let alpha2 ← square alpha
  let alpha3 ← mul alpha2 alpha
  let oneCoefficient ← add (← add (← add (← add tOne rcOne) constants) (← mul alpha (← add constants bOne)))
    alpha3
  let oneColumn ← mul s[0]! (← mul lh[1]! khG[0]!)
  -- The terms in Corr[0]: the free inputs, the copies, the A rows' t term, the C = I claim.
  let free ← grouped lanes krhG fun q ↦ mul lr[laneOf q roleC]! lh[laneOf q roleC]!
  let copies ← grouped lanes krhG fun q ↦ mul lr[laneOf q roleV]! lh[laneOf q roleX]!
  let aTMid ← mul (← mul (← mul kd[1]! kh[0]!) (← sumMap (List.range lanes) fun l ↦ mul lr[l]! lh[l]!))
    (← sumMap (List.range' 2 (rounds - 1)) fun f ↦ mul rd[f]! rh[f]!)
  let aTLast ← mul (← mul kh[0]! rh[rounds + 1]!) (← sumMap (List.range lanes) fun l ↦ mul rx[l]! lh[l]!)
  let cClaim ← mul alpha2 (← eqEval chiIn chiInPrime)
  let diagonal ← mul es (← add (← add (← add (← add free copies) aTMid) aTLast) cClaim)
  -- b's terms, by shift.
  let rhoMid ← sumMap (List.range' 1 (rounds - 2)) fun j ↦ mul rd[j + 2]! rh[j + 1]!
  let colLh ← (List.range 5).toArray.mapM fun x ↦ sumList ((List.range 5).map fun y ↦ lh[x + 5 * y]!)
  let colPc ← (List.range 5).toArray.mapM fun x ↦ sumList ((List.range 5).map fun y ↦ pc[x + 5 * y]!)
  let c23 ← mul rd[rounds + 1]! kd[0]!
  let vMid ← mul kh[1]! rhoMid
  let vLast ← mul kh[1]! rh[rounds]!
  let mut g := Array.replicate 64 (← zero)
  for i in List.range lanes do
    let x := i % 5
    let y := i / 5
    let t ← add lr[(x + 4) % 5 + 5 * y]! (← mul alpha lr[(x + 3) % 5 + 5 * y]!)
    let u ← add t (← mul kr5 (← add t lr[i]!))
    let last ← add (← mul c23 t) rx[i]!
    let v ← add (← mul vMid u) (← mul vLast last)
    let w0 ← mul rd[2]! u
    let (src, rot) := source[i]!
    let xs := src % 5
    let term ← add (← mul v (← add lh[src]! colLh[(xs + 4) % 5]!)) (← mul w0 (← add pc[src]! colPc[(xs + 4) % 5]!))
    g := g.set! rot (← add g[rot]! term)
    let term' ← add (← mul v colLh[(xs + 1) % 5]!) (← mul w0 colPc[(xs + 1) % 5]!)
    g := g.set! ((rot + 1) % 64) (← add g[(rot + 1) % 64]! term')
  let shifts ← sumMap neededOffsets fun off ↦ mul g[off]! corr[off]!
  add (← add (← mul oneColumn oneCoefficient) diagonal) shifts

/-- **`row_values(w)`**: `(A0 w, B0 w)`, every row's inner product with the column weights `w` (`2^17` of them):
the port's constants, inputs and copies, then each round's `t` rows (`1 + b[x+1]`, `b[x+2]`) and `A` rows
(`b + t`, ι's bits on lane 0; `B = 1`), `b` the round's `πρθ` of the previous state. -/
def rowValues (w : Array S) : M (Array S × Array S) := do
  let size := 2 ^ logSize
  let mut left := Array.replicate size (← zero)
  let mut right := Array.replicate size (← zero)
  let one := w[constantColumn]!
  for q in List.range quads do
    let s := 64 * portWord q roleY
    left := left.set! s one
    right := right.set! s one
    if q < lanes then
      for z in List.range 64 do
        let c := 64 * portWord q roleC + z
        left := left.set! c w[c]!
        right := right.set! c one
        let v := 64 * portWord q roleV + z
        left := left.set! v w[64 * portWord q roleX + z]!
        right := right.set! v one
  for role in [roleX, roleV] do
    let s := 64 * portWord xQuad role + 1
    left := left.set! s one
    right := right.set! s one
  for j in List.range rounds do
    let lane (l zp : Nat) : S := w[64 * stateWord ((j : Int) - 1) l + zp]!
    let col ← (List.range 5).toArray.mapM fun x ↦ (List.range 64).toArray.mapM fun z ↦
      sumList ((List.range 5).map fun y ↦ lane (x + 5 * y) z)
    let b ← (List.range lanes).toArray.mapM fun i ↦ do
      let (src, rot) := source[i]!
      let x := src % 5
      (List.range 64).toArray.mapM fun z ↦ do
        let zp := (z + 64 - rot) % 64
        add (← add (lane src zp) col[(x + 4) % 5]![zp]!) col[(x + 1) % 5]![(zp + 63) % 64]!
    for l in List.range lanes do
      let x := l % 5
      let y := l / 5
      for z in List.range 64 do
        let t := 64 * tWord j l + z
        left := left.set! t (← add one b[(x + 1) % 5 + 5 * y]![z]!)
        right := right.set! t b[(x + 2) % 5 + 5 * y]![z]!
        let s := 64 * stateWord j l + z
        left := left.set! s (← add b[l]![z]! w[t]!)
        if l = 0 ∧ (rc j >>> z.toUInt64) &&& 1 = 1 then
          left := left.set! s (← add left[s]! one)
        right := right.set! s one
  pure (left, right)

/-- **`walked_terminal_with::<_, KeccakWalked>(z_skip, row_low, chi_in, chi_in', s, α)`**: the matrix terms
`Σ_(row, col) e(row) (Â0 + α B̂0)(row, col) w(col)` by one walk (`rowValues`), `w = s ⊗ eq(chi_in', ·)`,
`e = (L(z_skip) ⊗ eq(row_low, ·)) ⊗ eq(chi_in, ·)`, then the `C = I` claim's term and the constant position's pin. -/
def walkedTerminal (zSkip : Option S) (rowLow chiIn chiInPrime s : List S) (alpha : S) : M S := do
  let lowWeights ← rowLowWeights zSkip rowLow
  let highK ← eqKernel chiInPrime
  let mut w := Array.replicate (2 ^ logSize) (← zero)
  for h in List.range highK.size do
    for (slice, l) in s.zipIdx do
      w := w.set! (h * kBits + l) (← mul slice highK[h]!)
  let (left, right) ← rowValues w
  let rows ← eqKernel chiIn
  let mut matrix ← zero
  for h in List.range rows.size do
    let mut lSum ← zero
    let mut rSum ← zero
    for (weight, low) in lowWeights.zipIdx do
      lSum ← add lSum (← mul weight left[h * kBits + low]!)
      rSum ← add rSum (← mul weight right[h * kBits + low]!)
    matrix ← add matrix (← mul rows[h]! (← add lSum (← mul alpha rSum)))
  let (cWeight, pinWeight) ← knownWeights alpha chiIn chiInPrime constantColumn
  add (← add matrix (← mul cWeight (← dot lowWeights s))) (← mul pinWeight s[constantColumn % kBits]!)

end Generic

end LeanPCS.Spec.Pi1

end
