module

public import Spec.Membership.Transcript
public import Spec.Membership.Data.Index

/-!
# Membership: the verifier

`crates/membership/quotient/src/v5z/verifier.rs` (`iv`, `label`, `stream`, `limb_coordinates`, `y3`, `reduce`,
`embed_point`, `verify`, `Claims::pcs_claims`), `v5z/mod.rs` (`NAME`, `IV_TAG`, `supported`) and the PIOP contract's
function (`crates/membership/evm/src/v5z.rs`, `codegen.rs`'s entry). The reduction, the verifier and the contract's
function are stated once for both variants of `reduce_with` (`claimsAtWith`, `reduceBy`, `verifyBy`, `verifyFrameBy`),
v5z's at its label, sizes and claims, v5p's in `Spec.Plain`.

**Transcript** (the chain on the label `membership-v5g ‖ IV ‖ resolved claim`, the IV the chain's state of
`membership-iv-v5g ‖ index root ‖ index ood` at Keccak-f[1600], a constant of the contract): `W` (root, answer) → `α`
→ `T` (root, answer) → `s` → `X, C, S, next_u, next_v` → `t, r` (one step's two challenges).

**Claims**, `p_k = w_k(s) / (1 + w_k(s))` (`k < h = m − 1`):
* **witness**, on `W` at `embedPoint (c₀, p₁ … p_{h−1}, t)`, `c₀ = (t + s)/(1 + t + s)`, value
  `N'/(1 + t + s) · [(1 + t²) X + t² C + (t + t²) S]`, `N' = Π_{1 ≤ k < h} 1/(1 + w_k(s))`;
* **wiring**, on the index at `(p₀ … p_{h−1}, r)`: `N ((1 + r) next_u + r next_v)`, `N = N'/(1 + w₀(s))`;
* **copy**, on `T` at `(p₀ … p_{xb−1}, ε₀, ε₁, 0, p_{xb} … p_{h−1}, ζ/(1 + ζ), κ)`, `ε₀ = Y²/(1 + Y²)`,
  `ε₁ = Y/(1 + Y)`, `ζ = Z'(s) s`, `κ = D_u D_v/(ζ + D_u D_v)`: `ε N/(1 + ζ) · s · rest/(ζ + D_u D_v)`,
  `ε = 1/((1 + Y)(1 + Y²))`, `rest = X S_u D_v + C S_v D_u + Y³ [Z' (X + v)/Z_{P'} D_v + Z_{R'}(s + 1) G]`.

It rejects (`none`) a size outside `2^14 … 2^22` rows, a stream of other than eleven scalars, a root whose first
scalar has a third limb, and a degenerate challenge (a zero among `1 + w_k(s)`, `1 + ζ`, `ζ + D_u D_v`, `s + p_k`,
`1 + t + s`, `s`, `Z'(s)`). The Rust inverts one product after that check; here each inverse is taken alone, the
same values.

**The PIOP contract's function** (`verifyFrameAt`): on `claim ‖ transcript` (322 bytes: `32, 40`, the key, `msg`, then
the stream as sent: `W`'s root (40 bytes) and answer (24), `T`'s, the five revealed values) it returns
`pcs_statement` of the three claims, or reverts: input of another length, other lengths than `32, 40`, a nonempty
`piop_key`, a proof the verifier rejects. (It also reverts on value, which a pure call never carries.)
-/

@[expose] public section

namespace Spec.Membership

open Spec.Field Spec.Keccak

/-- The transcript's name (`v5z::NAME`). -/
def name : Bytes := ascii "membership-v5g"

/-- The IV's tag (`v5z::IV_TAG`). -/
def ivTag : Bytes := ascii "membership-iv-v5g"

/-- The rows supported (`MIN_LOG_ROWS`, `MAX_LOG_ROWS`). -/
def minLogRows : Nat := 14
def maxLogRows : Nat := 22

/-- `supported`. -/
def supported (logRows : Nat) : Bool := decide (minLogRows ≤ logRows ∧ logRows ≤ maxLogRows)

/-- **A claim** on a commitment: a point and a value. -/
structure Claim where
  point : List E
  value : E
  deriving Inhabited, DecidableEq

/-- The commitments a proof names. -/
structure Commitments where
  witness : Spec.LeanPcs.Commitment
  table : Spec.LeanPcs.Commitment
  deriving Inhabited

/-- A proof's three claims: on `W`, on the index, on `T`. -/
structure Claims where
  witness : Claim
  wiring : Claim
  copy : Claim
  deriving Inhabited, DecidableEq

/-- **What the reduction leaves** (`Reduced`): the roots' scalars, the out-of-domain answers, the three claims, the
revealed `X, C, S`. -/
structure Reduced where
  roots : (E × E) × (E × E)
  oods : E × E
  claims : Claims
  revealed : E × E × E
  deriving Inhabited

/-- `Y`. -/
def ey : E := E.ofLimbs 0 1 0

/-- `y3`: `Y³ = Y + 1`. -/
def y3 : E := ey + 1

/-- `limb_coordinates`: `(ε₀, ε₁) = (Y²/(1 + Y²), Y/(1 + Y))` and the scale `1/((1 + Y)(1 + Y²))`. -/
def limbCoordinates : (E × E) × E :=
  let d0 := 1 + ey
  let d1 := 1 + ey * ey
  ((ey * ey * d1⁻¹, ey * d0⁻¹), (d0 * d1)⁻¹)

/-- **`iv`**: the chain's state of `IV_TAG`, the index commitment's root and answer, at Keccak-f[1600] (a constant of
the contract). -/
def iv (index : Spec.LeanPcs.Commitment) : Bytes :=
  Id.run (Spec.Chain.chainStateWith Frame.keccakPermutation
    (ivTag ++ Spec.LeanPcs.digestBytes index.root ++ elementBytes index.oodValue))

/-- **`label`**: `NAME`, the circuit's `iv`, the proof frame's resolved claim; the seed is its chain state. -/
def label (index : Spec.LeanPcs.Commitment) (statement : Statement) : Bytes :=
  name ++ iv index ++ statement.resolvedClaim.bytes

/-- The statement as the Rust's types hold it: a 40-byte `msg`, a 32-byte key whose `piop_key` (its bytes
after the 20-byte address) is empty (`key_is_empty`). -/
def Statement.wellFormed (s : Statement) : Bool :=
  s.msg.length == 40 && s.piop.length == 32 && (s.piop.drop 20).all (· == 0)

/-- **The claims at the challenges** (`reduce_with` after its reads), or `none` on a degenerate challenge; `plain` for
v5p (`Variant::Plain`, `Spec.Plain`): the witness point not embedded (`embedPoint`: `W` itself, not a masked layout),
the copy point without its `a = 0` coordinate (`T` the kernel layout's `a = 0` half). -/
def claimsAtWith (plain : Bool) (logRows : Nat) (words : List K) (alpha s t r x c sum nextU nextV : E) :
    Option Claims :=
  let m := logRows + 2
  let h := m - 1
  let xb := kernelBits m
  let w := chain s (h + 1)
  let wk (k : Nat) : E := w.getD k 0
  let z := wk h
  let zeta := z * s
  let gamma := ofK (gamma1 (2 ^ h))
  let du := (alpha + s) * (alpha + nextU)
  let dv := (alpha + s + gamma) * (alpha + nextV)
  let dd := du * dv
  let denominators := (List.range h).map (fun k ↦ 1 + wk k) ++ [1 + zeta, zeta + dd] ++
    pinPoints.map (fun p ↦ s + ofK p) ++ [1 + t + s]
  if denominators.foldl (· * ·) 1 * s * z = 0 then none
  else
    let p := (List.range h).map fun k ↦ wk k * (1 + wk k)⁻¹
    let nRest := (List.range' 1 (h - 1)).foldl (fun acc k ↦ acc * (1 + wk k)⁻¹) 1
    let nAll := nRest * (1 + wk 0)⁻¹
    let conicInverse := (1 + t + s)⁻¹
    let c0 := (t + s) * conicInverse
    let t2 := t * t
    let witnessValue := nRest * conicInverse * ((1 + t2) * x + t2 * c + (t + t2) * sum)
    let witnessPoint := if plain then [c0] ++ p.drop 1 ++ [t] else embedPoint ([c0] ++ p.drop 1 ++ [t])
    let wiringValue := nAll * ((1 + r) * nextU + r * nextV)
    let gate := sum + c + x * c
    let tau := rowsVanishing h
    let zRowsNext := (List.range h).foldl (fun acc k ↦ acc + ofK (tau.getD k 0) * wk k) (ofK (tau.getD 0 0))
    let pinInverse (k : Nat) : E := (s + ofK (pinPoints.getD k 0))⁻¹
    let pinned := (List.range publicRows).foldl
      (fun acc k ↦
        if k < publicWords then acc + ofK (words.getD k 0) * ofK (pinWeights.getD k 0) * pinInverse k
        else if anchorValues [] k = 0 then acc
        else acc + ofK (pinWeights.getD k 0 * anchorValues [] k) * pinInverse k)
      (x * (List.range publicRows).foldl (fun acc k ↦ acc * pinInverse k) 1)
    let rest := x * (s + nextU) * dv + c * (s + gamma + nextV) * du + y3 * (z * pinned * dv + zRowsNext * gate)
    let ((e0, e1), scale) := limbCoordinates
    let copyInverse := (zeta + dd)⁻¹
    let copyValue := scale * nAll * (1 + zeta)⁻¹ * s * rest * copyInverse
    let copyPoint := p.take xb ++ (if plain then [e0, e1] else [e0, e1, 0]) ++ p.drop xb ++
      [zeta * (1 + zeta)⁻¹, dd * copyInverse]
    some ⟨⟨witnessPoint, witnessValue⟩, ⟨p ++ [r], wiringValue⟩, ⟨copyPoint, copyValue⟩⟩

/-- **v5z's claims at the challenges** (`reduce` after its reads). -/
def claimsAt (logRows : Nat) (words : List K) (alpha s t r x c sum nextU nextV : E) : Option Claims :=
  claimsAtWith false logRows words alpha s t r x c sum nextU nextV

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- **The reduction** over `π` of either variant (`reduce_with`), at its label (the seed is its chain state), whether
it supports the size, and its claims at the challenges: the stream `W` root's two scalars, `W`'s answer, `T`'s three,
`X, C, S`, `next_u`, `next_v` read through the chain (their bytes as sent: a root's 40, a scalar's 24), down to three
claims. -/
def reduceBy (label : Bytes) (supported : Bool) (claimsAt : E → E → E → E → E → E → E → E → E → Option Claims)
    (stream : List E) : m (Option Reduced) := do
  let [w0, w1, wOod, t0, t1, tOod, x, c, sum, nextU, nextV] := stream | return none
  if !supported then return none
  let some wRoot := halvesRoot (w0, w1) | return none
  let some tRoot := halvesRoot (t0, t1) | return none
  let chain ← Chain.initWith π label
  let (alpha, chain) ← (chain.absorb (wRoot ++ elementBytes wOod)).sampleWith π
  let (s, chain) ← (chain.absorb (tRoot ++ elementBytes tOod)).sampleWith π
  let ((t, r), _) ← (chain.absorb ([x, c, sum, nextU, nextV].flatMap elementBytes)).sampleTwoWith π
  return (claimsAt alpha s t r x c sum nextU nextV).map fun claims ↦
    ⟨((w0, w1), (t0, t1)), (wOod, tOod), claims, (x, c, sum)⟩

/-- **The verifier down to the commitments and the three claims** of either variant (`verify_with`), on its
reduction `reduced` of the statement's stream: the statement well-formed (`Statement.wellFormed`), then `reduced`. -/
def verifyBy (statement : Statement) (reduced : m (Option Reduced)) : m (Option (Commitments × Claims)) := do
  if !statement.wellFormed then return none
  let some reduced ← reduced | return none
  let some wRoot := halvesRoot reduced.roots.1 | return none
  let some tRoot := halvesRoot reduced.roots.2 | return none
  return some (⟨⟨Spec.LeanPcs.digestOfBytes wRoot, reduced.oods.1⟩, ⟨Spec.LeanPcs.digestOfBytes tRoot, reduced.oods.2⟩⟩,
    reduced.claims)

/-- **The reduction** over `π` (`reduce`): `reduceBy` at `label`, `2^14 … 2^22` rows and `claimsAt`. -/
def reduceWith (index : Spec.LeanPcs.Commitment) (statement : Statement) (stream : List E) (logRows : Nat) :
    m (Option Reduced) :=
  reduceBy π (label index statement) (supported logRows) (claimsAt logRows statement.words) stream

/-- **The verifier down to the commitments and the three claims** over `π` (`verify`): `verifyBy` on `reduceWith`. -/
def verifyWith (index : Spec.LeanPcs.Commitment) (statement : Statement) (stream : List E) (logRows : Nat) :
    m (Option (Commitments × Claims)) :=
  verifyBy statement (reduceWith π index statement stream logRows)

end With

/-- `reduceWith` over Keccak-f[1600]. -/
def reduce (index : Spec.LeanPcs.Commitment) (statement : Statement) (stream : List E) (logRows : Nat) :
    Option Reduced :=
  Id.run (reduceWith Frame.keccakPermutation index statement stream logRows)

/-- `verifyWith` over Keccak-f[1600] (`verify`). -/
def verify (index : Spec.LeanPcs.Commitment) (statement : Statement) (stream : List E) (logRows : Nat) :
    Option (Commitments × Claims) :=
  Id.run (verifyWith Frame.keccakPermutation index statement stream logRows)

/-- A claim's bytes on a commitment (`Commitment::pcs_claim`, `PcsClaim::encode`): leanPCS's. -/
def Claim.bytes (claim : Claim) (on : Spec.LeanPcs.Commitment) : Bytes :=
  Spec.LeanPcs.claimBytes ⟨claim.point.length, Frame.logInvRate⟩ on ⟨⟨⟨claim.point⟩, rfl⟩, claim.value⟩

/-- **The three claims' bytes** in order `W`, index, `T` (`Claims::pcs_claims`). -/
def Claims.pcsClaims (claims : Claims) (index : Spec.LeanPcs.Commitment) (commitments : Commitments) : List Bytes :=
  [claims.witness.bytes commitments.witness, claims.wiring.bytes index, claims.copy.bytes commitments.table]

/-- The contract's input's length: the resolved claim (74), two commitments (64 each: a root, an answer), five
scalars (120). -/
def inputLen : Nat := 322

/-- The statement and the stream of the contract's input (`parse`): the key and `msg` from the claim; each
commitment's root's two scalars (`rootHalves`) then its answer, at `74` and `138`; then the five revealed values from
`202`. -/
def parseInput (input : Bytes) : Statement × List E :=
  let scalar (at_ : Nat) : E := elementOfBytes ((input.drop at_).take 24)
  let root (at_ : Nat) : E × E := rootHalves ((input.drop at_).take 40)
  (⟨(input.drop 34).take 40, (input.drop 2).take 32⟩,
    [(root 74).1, (root 74).2, scalar 114, (root 138).1, (root 138).2, scalar 178] ++
      (List.range 5).map fun i ↦ scalar (202 + 24 * i))

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- **The PIOP contract's function** of either variant over `π`, on its verifier `verify` of a statement and a stream:
on `claim ‖ transcript` (322 bytes, `parseInput`), the three claims' bytes (`W`'s, the index's, `T`'s), whose
`pcs_statement` the contract returns, or `none` where it reverts. -/
def verifyFrameBy (verify : Statement → List E → m (Option (Commitments × Claims))) (index : Spec.LeanPcs.Commitment)
    (input : Bytes) : m (Option (List Bytes)) := do
  if input.length != inputLen || input.take 2 != [32, 40] then return none
  let (statement, stream) := parseInput input
  let some (commitments, claims) ← verify statement stream | return none
  return some (claims.pcsClaims index commitments)

/-- **The PIOP contract's function** over `π`, at an index commitment and a size: `verifyFrameBy` on `verifyWith`. -/
def verifyFrameAt (index : Spec.LeanPcs.Commitment) (logRows : Nat) (input : Bytes) : m (Option (List Bytes)) :=
  verifyFrameBy (fun statement stream ↦ verifyWith π index statement stream logRows) index input

/-- **The deployed PIOP contract's function over `π`**, at the index commitment `index` (deployed:
`Data.indexCommitment`), `2^22` rows: the three claims' bytes, or `none`. -/
def verifyFrameWith (index : Spec.LeanPcs.Commitment) (input : Bytes) : m (Option (List Bytes)) :=
  verifyFrameAt π index logRows input

end With

/-- **The PIOP contract's function**: over Keccak-f[1600], at `Data.indexCommitment`, the statement
`pcs_statement` of the three claims, or `none`. -/
def verifyFrame (input : Bytes) : Option Bytes :=
  (Id.run (verifyFrameWith Frame.keccakPermutation Data.indexCommitment input)).map Frame.pcsStatement

end Spec.Membership

end
