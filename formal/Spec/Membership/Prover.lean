module

public import Spec.Membership.Verifier
public import Spec.Chacha

/-!
# Membership: the honest prover

`crates/membership/quotient/src/v5z/prover.rs` (`Randomness::derive`, `cells_digest`, `prove_with_randomness`,
`columns`, `h_values`, `q_coefficients`, `quotient_data`, `revealed`) and `v5z/verifier.rs` (`open`), over a
permutation `π` and a source of coins `draw stream count` (`proveWith`): the deployed prover draws them from
ChaCha12 under the Keccak-256 KDF of its seed (`prove`); the zero-knowledge game draws fresh uniform words. Every
coin flows through `draw`.

1. **The columns** `ũ`, `ṽ` over `T'`, the padding rows (from `usedRows` on) filled from stream `STREAM_PADDING`
   (`X, Y, C` uniform, `V = Y + C + X C`); their coefficients, `W`'s data, in `W`'s layout; committed; `α`.
2. **`h`** on `T'`: `(ũ S_u D_v + ṽ⁺ S_v D_u) / (D_u D_v)`; its coefficients.
3. **`q`** on the quotient's coset (`2n'` points): `(h D_u D_v + ũ S_u D_v + ṽ⁺ S_v D_u + Y³ [(Z'/Z_{P'})(ũ + v) D_v +
   Z_{R'}(x + 1) G]) / Z'`; its coefficients; the `b` correction `b = q_{n'} / ((D_u D_v)_{n'} + c_u c_v)`; `A₀`,
   `A₁ = div_x(Q_h) + q_{2n'}`, `B₀ = mul_x(h)`, `B₁ = b`.
4. **`T`** in its layout; committed; `s`.
5. **The values** `X = ũ(s)`, `C = ṽ(s + 1)`, `S = ũ(s + 1) + ṽ(s)`, `next_u, next_v = σ_u(s), σ_v(s)`; the claims
   (`verifyWith`); their openings by leanPCS's prover, `W`, the index, `T`, each once.

The Rust's batched inverses (`h_values`, Montgomery's trick by runs) are taken one by one here: the same values
unless `D_u D_v` vanishes at a point of `T'` (`α` then in `K` plus a label), where the Rust's run of inverses and
this one differ, a case completeness counts. The Rust's panics (the `b` denominator zero, `div_x`'s remainder
nonzero, a challenge the verifier rejects) are `none`.
-/

@[expose] public section

namespace Spec.Membership

open Spec.Field Spec.Keccak Spec.LeanIsa

/-- **A proof**: the frame's transcript (two 40-byte roots, seven 24-byte scalars), and each claim's bytes with its
opening, in order `W`, index, `T`. -/
structure Proof where
  transcript : Bytes
  openings : List (Bytes × Bytes)
  deriving Inhabited

/-- `(α + a)(α + b)`. -/
def pairD (alpha : E) (a b : K) : E := (alpha + ofK a) * (alpha + ofK b)

/-- `Σ_k τ_k w_k(x)`. -/
def evalLinearized (tau : List K) (x : K) : K :=
  ((chain x tau.length).zip tau).foldl (fun acc (w, t) ↦ acc + t * w) 0

/-- Limb `l` of an element. -/
def limbOf (x : E) (l : Nat) : K := if l = 0 then x.c0 else if l = 1 then x.c1 else x.c2

/-- `a` padded with `0`s to `len` entries. -/
def padTo {M : Type} [Zero M] (a : Array M) (len : Nat) : Array M := Array.ofFn (n := len) fun i ↦ a.getD i.val 0

/-- **The columns** `ũ`, `ṽ` over `T'` (`columns`): row `r`'s `X, Y, C, V` are `ũ[2r], ṽ[2r], ṽ[2r + 1],
ũ[2r + 1]`; below `usedRows` from the cells, from it on from `padding` (`X, Y, C`, and `V = Y + C + X C`). -/
def columnsOf (index : Index) (cells : Array K) (padding : Array K) : Array K × Array K :=
  let np := 2 ^ (index.circuit.logRows + 1)
  let used := index.circuit.usedRows
  let pad (r k : Nat) : K := padding.getD (3 * (r - used) + k) 0
  let padV (r : Nat) : K := pad r 1 + pad r 2 + pad r 0 * pad r 2
  (Array.ofFn (n := np) fun j ↦
      if j.val / 2 < used then cells.getD (cellAt j.val 0) 0
      else if j.val % 2 = 0 then pad (j.val / 2) 0 else padV (j.val / 2),
    Array.ofFn (n := np) fun j ↦
      if j.val / 2 < used then cells.getD (cellAt j.val 1) 0
      else if j.val % 2 = 0 then pad (j.val / 2) 1 else pad (j.val / 2) 2)

/-- **`h`'s coefficients** (`h_values`): `(D_u ṽ⁺ (y + γ₁ + σ_v) + D_v ũ (y + σ_u)) / (D_u D_v)` at `y = B(j)`. -/
def hCoefficients (index : Index) (u v : Array K) (alpha : E) : Array E :=
  let h := index.vars - 1
  let np := 2 ^ h
  let gamma := gamma1 np
  let (su, sv) := sigmaValues index.circuit.logRows index.sigma
  coefficients h 0 (Array.ofFn (n := np) fun j ↦
    let y := point j.val
    let (s1, s2) := (su.getD j.val 0, sv.getD j.val 0)
    let du := pairD alpha y s1
    let dv := pairD alpha (y + gamma) s2
    (du * ofK (v.getD (j.val ^^^ 1) 0 * (y + gamma + s2)) + dv * ofK (u.getD j.val 0 * (y + s1))) * (du * dv)⁻¹)

/-- **`q`'s and `D_u D_v`'s coefficients** on the quotient's coset (`q_coefficients` before the correction): `2n'`
each, `D_u D_v`'s interpolated (its top coefficient `c_u c_v` folded into coefficient `0`). -/
def quotientCoefficients (index : Index) (words : List K) (uC vC : Array K) (hC : Array E) (alpha : E) :
    Array E × Array E :=
  let m := index.vars
  let h := m - 1
  let np := 2 ^ h
  let n := 2 * np
  let gamma := gamma1 np
  let offset := cosetOffset m
  let uX : Array K := values m offset (padTo uC n)
  let vX : Array K := values m offset (padTo vC n)
  let suX : Array K := values m offset (padTo index.sigmaU n)
  let svX : Array K := values m offset (padTo index.sigmaV n)
  let hX : Array E := values m offset (padTo hC n)
  let tau := rowsVanishing h
  let parts : Array (E × E) := Array.ofFn (n := n) fun i ↦
    let x := offset + point i.val
    let (u, v) := (uX.getD i.val 0, vX.getD i.val 0)
    let (u1, v1) := (uX.getD (i.val ^^^ 1) 0, vX.getD (i.val ^^^ 1) 0)
    let (s1, s2) := (suX.getD i.val 0, svX.getD i.val 0)
    let du := pairD alpha x s1
    let dv := pairD alpha (x + gamma) s2
    let zp := (chain x m).getD h 0
    let rho := zp * (pinPoints.foldl (fun acc p ↦ acc * (x + p)) 1)⁻¹
    let pin := rho * (u + pinInterpolantAt (anchorValues words) x)
    let g := v + u1 + v1 + u * v1
    let copy := hX.getD i.val 0 * (du * dv) + dv * ofK (u * (x + s1)) + du * ofK (v1 * (x + gamma + s2))
    ((copy + y3 * (dv * ofK pin + ofK (evalLinearized tau (x + 1) * g))) * ofK zp⁻¹, du * dv)
  (coefficients m offset (parts.map (·.1)), coefficients m offset (parts.map (·.2)))

/-- **`T`'s data** (`quotient_data`) from `q`'s and `D_u D_v`'s interpolated coefficients, `h`'s, and `c_u c_v`:
`b`, `A₀` (`q`'s low half, `b c_u c_v` taken out of coefficient `0`), `A₁ = div_x(Q_h) + q_{2n'}`, `B₀ = mul_x(h)`,
`B₁ = b`; `none` where the Rust panics. -/
def tableData (np : Nat) (qC ddC hC : Array E) (top : K) : Option TData :=
  let denominator := ddC.getD np 0 + ofK top
  if denominator = 0 then none
  else
    let b := qC.getD np 0 * denominator⁻¹
    let qTop := b * ofK top
    let q : Array E := Array.ofFn (n := 2 * np) fun j ↦ qC.getD j.val 0 + b * ddC.getD j.val 0
    let low : Array E := Array.ofFn (n := np) fun j ↦ q.getD j.val 0 + (if j.val = 0 then qTop else 0)
    let high : Array E := Array.ofFn (n := np) fun j ↦ q.getD (np + j.val) 0 + (if j.val = 0 then qTop else 0)
    if high.getD 0 0 ≠ 0 then none
    else
      let a1 := (divX high).map (· + qTop)
      let b0 := mulX hC
      let limbs (a : Array E) : Array (Array K) := #[a.map (limbOf · 0), a.map (limbOf · 1), a.map (limbOf · 2)]
      some ⟨#[limbs low, limbs a1, limbs b0], #[b.c0, b.c1, b.c2]⟩

/-- **The revealed values at `s`** (`revealed`): `X = ũ(s)`, `C = ṽ(s + 1)`, `S = ũ(s + 1) + ṽ(s)`, from each
column's even and odd coefficients at `w₁(s) … w_{h−1}(s)`; `next_u, next_v = σ_u(s), σ_v(s)`. -/
def revealedAt (index : Index) (uC vC : Array K) (s : E) : List E :=
  let digits := chain s (index.vars - 1)
  let pair (coeffs : Array K) : E × E :=
    let a := novelEval coeffs 0 2 (digits.drop 1)
    let b := novelEval coeffs 1 2 (digits.drop 1)
    (a + s * b, a + (s + 1) * b)
  let (x, v) := pair uC
  let (y, c) := pair vC
  [x, c, v + y, novelEval index.sigmaU 0 1 digits, novelEval index.sigmaV 0 1 digits]

/-- A point as a vector of `n` coordinates. -/
def toPoint (n : Nat) (point : List E) : Vector E n := Vector.ofFn fun i ↦ point.getD i.val 0

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) (draw : UInt64 → Nat → m (List K))

/-- **The honest prover** over `π` with the coins `draw` (`prove_with_randomness`, then `open`), from the circuit's
cells (`Circuit::cells`; the padding rows' overwritten). -/
def proveCellsWith (index : Index) (statement : Statement) (cells : Array K) : m (Option Proof) := do
  let mv := index.vars
  let np := 2 ^ (mv - 1)
  let logRows := index.circuit.logRows
  let some indexCommitted ← index.commitWith π | return none
  let indexCom := indexCommitted.commitment
  -- 1. The columns and `W`.
  let padding := (← draw Chacha.streamPadding (3 * (2 ^ logRows - index.circuit.usedRows))).toArray
  let (u, v) := columnsOf index cells padding
  let (uC, vC) := (coefficients (mv - 1) 0 u, coefficients (mv - 1) 0 v)
  let (lowDraws, highDraws) := wDraws (mv + 2)
  let mut maskLow : Array (Array K) := Array.replicate 64 #[]
  for (lane, stream, count) in lowDraws do
    maskLow := maskLow.set! lane (← draw stream count).toArray
  let mut maskHigh : Array (Array K) := Array.replicate 64 #[]
  for (lane, stream, count) in highDraws do
    maskHigh := maskHigh.set! lane (← draw stream count).toArray
  let wWords := wTable (mv + 2) (uC ++ vC) (maskLow.getD · #[]) (maskHigh.getD · #[])
  let some wCommitted ← Spec.LeanPcs.Prover.commit π ⟨mv + 2, Frame.logInvRate⟩ (toWords (mv + 2) wWords) | return none
  let wRoot := Spec.LeanPcs.digestBytes wCommitted.commitment.root
  let wOod := wCommitted.commitment.oodValue
  let chain ← Chain.initWith π (label indexCom statement)
  let (alpha, chain) ← (chain.absorbAll [(rootHalves wRoot).1, (rootHalves wRoot).2, wOod]).sampleWith π
  -- 2–3. `h`, `q`, the correction.
  let hC := hCoefficients index u v alpha
  let (qC, ddC) := quotientCoefficients index statement.words uC vC hC alpha
  let some data := tableData np qC ddC hC (index.sigmaU.getD (np - 1) 0 * index.sigmaV.getD (np - 1) 0)
    | return none
  -- 4. `T`.
  let chunks := 2 ^ kernelBits mv / maskChunk mv
  let mut tMasks : Array (Array K) := Array.replicate (64 * chunks) #[]
  for (lane, c, stream, count) in tDraws mv do
    tMasks := tMasks.set! (lane * chunks + c) (← draw stream count).toArray
  let tWords := tTable mv data fun lane c ↦ tMasks.getD (lane * chunks + c) #[]
  let some tCommitted ← Spec.LeanPcs.Prover.commit π ⟨mv + 4, Frame.logInvRate⟩ (toWords (mv + 4) tWords) | return none
  let tRoot := Spec.LeanPcs.digestBytes tCommitted.commitment.root
  let tOod := tCommitted.commitment.oodValue
  let (s, _) ← (chain.absorbAll [(rootHalves tRoot).1, (rootHalves tRoot).2, tOod]).sampleWith π
  -- 5. The values, the claims, the openings.
  let revealed := revealedAt index uC vC s
  let stream := [(rootHalves wRoot).1, (rootHalves wRoot).2, wOod, (rootHalves tRoot).1, (rootHalves tRoot).2,
    tOod] ++ revealed
  let some (commitments, claims) ← verifyWith π indexCom statement stream logRows | return none
  let some wOpening ← Spec.LeanPcs.Prover.prove π wCommitted (toPoint _ claims.witness.point) | return none
  let some iOpening ← Spec.LeanPcs.Prover.prove π indexCommitted (toPoint _ claims.wiring.point) | return none
  let some tOpening ← Spec.LeanPcs.Prover.prove π tCommitted (toPoint _ claims.copy.point) | return none
  let pcsClaims := claims.pcsClaims indexCom commitments
  return some ⟨wRoot ++ tRoot ++ ([wOod, tOod] ++ revealed).flatMap elementBytes,
    pcsClaims.zip [wOpening, iOpening, tOpening]⟩

/-- **The honest prover** over `π` with the coins `draw`, of an index, on a witness. -/
def proveIndexWith (index : Index) (statement : Statement) (witness : Witness) : m (Option Proof) :=
  proveCellsWith π draw index statement (cells index.circuit witness)

/-- **The deployed honest prover** over `π` with the coins `draw` (`count` words of stream `stream`: ChaCha12's when
deployed, `prove`): `deployedIndex ()`, committed by the prover itself. -/
def proveWith (statement : Statement) (witness : Witness) : m (Option Proof) :=
  proveIndexWith π draw (deployedIndex ()) statement witness

end With

/-- `KDF_CELLS`: the tag of the cells' digest. -/
def kdfCells : Bytes := ascii "pcs-quotient-kdf-v3-cells"

/-- **`cells_digest`**: `keccak256(KDF_CELLS ‖ len (8 bytes, little-endian) ‖ d₀ ‖ d₁ ‖ …)`, `d_k` the Keccak-256 of
run `k` of `2^12` cells, each cell's eight little-endian bytes. -/
def cellsDigest (cells : Array K) : Bytes :=
  let run := 2 ^ 12
  let runs := (cells.size + run - 1) / run
  let digest (k : Nat) : Bytes := keccak256 (((cells.extract (k * run) ((k + 1) * run)).toList).flatMap K.toBytes)
  keccak256 (kdfCells ++ (beBytes 8 cells.size).reverse ++ (List.range runs).flatMap digest)

/-- **The deployed prover** on a circuit's cells and a 32-byte seed (`prove_with_seed`; `prove` draws the seed from the operating
system): the key `Chacha.kdf seed label (cellsDigest cells)` (`Randomness::derive`), the coins ChaCha12's words of
its streams (`random_fill`), Keccak-f[1600]. -/
def proveCells (index : Index) (statement : Statement) (cells : Array K) (seed : Bytes) : Option Proof :=
  let key := Chacha.kdf seed (label (indexCommitment index) statement) (cellsDigest cells)
  Id.run (proveCellsWith Frame.keccakPermutation (fun stream count ↦ pure (Chacha.words key stream count))
    index statement cells)

/-- The deployed prover on a witness. -/
def prove (index : Index) (statement : Statement) (witness : Witness) (seed : Bytes) : Option Proof :=
  proveCells index statement (cells index.circuit witness) seed

end Spec.Membership

end
