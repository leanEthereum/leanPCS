module

public import Spec.Membership.Verifier

/-!
# v5p, the plain variant of membership's v5z: the verifier

`crates/membership/quotient/src/v5z/verifier.rs` (`label_with`, `reduce_with`, `verify_with`, at `Variant::Plain`)
and `v5z/mod.rs` (`Variant::Plain`: `name`, `supported`, `table_vars`). **v5p** is v5z without zero knowledge: the
same stream, transcript and arithmetic as `Spec.Membership.claimsAt`, with

* the transcript's name `quotient-v5p-plain` (`plainName`) in the label, in place of `membership-v5g`, with the same
  IV (`Spec.Membership.iv`: the chain's state of `membership-iv-v5g ‖ index root ‖ index ood`);
* the sizes `2^14 … 2^23` rows (`plainSupported`);
* the **witness claim** on `W` itself (`2^m` words, `m = logRows + 2`: `ũ`'s coefficients then `ṽ`'s), at the data
  point `(c₀, p₁ … p_{h−1}, t)`, not embedded in a masked layout (`embedPoint`);
* the **copy claim** on the plain `T` (`2^(m+3)` words, word `x + 2^xb f + 2^(xb+2) g`: the kernel layout's `a = 0`
  half), at `(p₀ … p_{xb−1}, ε₀, ε₁, p_{xb} … p_{h−1}, ζ/(1 + ζ), κ)`: v5z's point without its `a = 0` coordinate.

The wiring claim, the values and the checks are v5z's. The PIOP contract's function (`plainVerifyFrameAt`) reads the
same `322`-byte input as membership's (`Spec.Membership.parseInput`). The deployment of interest has `2^23` rows
(`plainLogRows`): `W` `2^25` words, the index `2^25`, `T` `2^28`.
-/

@[expose] public section

namespace Spec.Plain

open Spec.Field Spec.Keccak
open Spec.Membership (Statement Claims Commitments Reduced chain kernelBits gamma1 pinPoints pinWeights publicRows
  publicWords anchorValues rowsVanishing limbCoordinates y3 halvesRoot parseInput inputLen iv)

/-- The plain variant's transcript name (`Variant::Plain.name()`). -/
def plainName : Bytes := ascii "quotient-v5p-plain"

/-- The rows supported (`MIN_LOG_ROWS`, `Variant::Plain.max_log_rows()`). -/
def plainMinLogRows : Nat := 14
def plainMaxLogRows : Nat := 23

/-- `Variant::Plain.supported`. -/
def plainSupported (logRows : Nat) : Bool := decide (plainMinLogRows ≤ logRows ∧ logRows ≤ plainMaxLogRows)

/-- The deployment of interest: `2^23` rows (the ML-DSA-87 benchmark, `crates/mldsa/circuit`). -/
def plainLogRows : Nat := 23

/-- **`label_with(Variant::Plain, …)`**: the variant's name, the circuit's `iv` (membership's, of the index
commitment), the proof frame's resolved claim; the seed is its chain state (`seed_with`). -/
def plainLabel (index : Spec.LeanPcs.Commitment) (statement : Statement) : Bytes :=
  plainName ++ iv index ++ statement.resolvedClaim.bytes

/-- **The plain claims at the challenges** (`reduce_with(Variant::Plain, …)` after its reads), or `none` on a degenerate
challenge: `Spec.Membership.claimsAt` with the witness point not embedded and the copy point without its `a = 0`
coordinate. -/
def plainClaimsAt (logRows : Nat) (words : List K) (alpha s t r x c sum nextU nextV : E) : Option Claims :=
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
    let witnessPoint := [c0] ++ p.drop 1 ++ [t]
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
    let copyPoint := p.take xb ++ [e0, e1] ++ p.drop xb ++ [zeta * (1 + zeta)⁻¹, dd * copyInverse]
    some ⟨⟨witnessPoint, witnessValue⟩, ⟨p ++ [r], wiringValue⟩, ⟨copyPoint, copyValue⟩⟩

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- **The plain reduction** over `π` (`reduce_with(Variant::Plain, …)`): membership's stream
(`Spec.Membership.reduceWith`), read through the chain seeded by `plainLabel` (its bytes as sent: a root's 40, a
scalar's 24), down to three claims. -/
def plainReduceWith (index : Spec.LeanPcs.Commitment) (statement : Statement) (stream : List E) (logRows : Nat) :
    m (Option Reduced) := do
  let [w0, w1, wOod, t0, t1, tOod, x, c, sum, nextU, nextV] := stream | return none
  if !plainSupported logRows then return none
  let some wRoot := halvesRoot (w0, w1) | return none
  let some tRoot := halvesRoot (t0, t1) | return none
  let chain ← Spec.Membership.Chain.initWith π (plainLabel index statement)
  let (alpha, chain) ← (chain.absorb (wRoot ++ elementBytes wOod)).sampleWith π
  let (s, chain) ← (chain.absorb (tRoot ++ elementBytes tOod)).sampleWith π
  let ((t, r), _) ← (chain.absorb ([x, c, sum, nextU, nextV].flatMap elementBytes)).sampleTwoWith π
  return (plainClaimsAt logRows statement.words alpha s t r x c sum nextU nextV).map fun claims ↦
    ⟨((w0, w1), (t0, t1)), (wOod, tOod), claims, (x, c, sum)⟩

/-- **The plain verifier down to the commitments and the three claims** over `π` (`verify_with(Variant::Plain, …)`):
the statement well-formed, then `plainReduceWith`. -/
def plainVerifyWith (index : Spec.LeanPcs.Commitment) (statement : Statement) (stream : List E) (logRows : Nat) :
    m (Option (Commitments × Claims)) := do
  if !statement.wellFormed then return none
  let some reduced ← plainReduceWith π index statement stream logRows | return none
  let some wRoot := halvesRoot reduced.roots.1 | return none
  let some tRoot := halvesRoot reduced.roots.2 | return none
  return some (⟨⟨Spec.LeanPcs.digestOfBytes wRoot, reduced.oods.1⟩, ⟨Spec.LeanPcs.digestOfBytes tRoot, reduced.oods.2⟩⟩,
    reduced.claims)

/-- **The plain PIOP contract's function** over `π`, at an index commitment and a size: on `claim ‖ transcript`
(membership's `322` bytes), the three claims' bytes (`W`'s, the index's, `T`'s), or `none` where it reverts. -/
def plainVerifyFrameAt (index : Spec.LeanPcs.Commitment) (logRows : Nat) (input : Bytes) : m (Option (List Bytes)) := do
  if input.length != inputLen || input.take 2 != [32, 40] then return none
  let (statement, stream) := parseInput input
  let some (commitments, claims) ← plainVerifyWith π index statement stream logRows | return none
  return some (claims.pcsClaims index commitments)

/-- **The plain PIOP contract's function at `2^23` rows**, over `π`, at the index commitment `index`. -/
def plainVerifyFrameWith (index : Spec.LeanPcs.Commitment) (input : Bytes) : m (Option (List Bytes)) :=
  plainVerifyFrameAt π index plainLogRows input

end With

/-- `plainVerifyWith` over Keccak-f[1600] (`verify_with(Variant::Plain, …)`). -/
def plainVerify (index : Spec.LeanPcs.Commitment) (statement : Statement) (stream : List E) (logRows : Nat) :
    Option (Commitments × Claims) :=
  Id.run (plainVerifyWith Frame.keccakPermutation index statement stream logRows)

end Spec.Plain

end
