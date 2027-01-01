module

public import Spec.Membership.Verifier

/-!
# v5p, the plain variant of membership's v5z: the verifier

`crates/membership/quotient/src/v5z/verifier.rs` (`label_with`, `reduce_with`, `verify_with`, at `Variant::Plain`)
and `v5z/mod.rs` (`Variant::Plain`: `name`, `supported`, `table_vars`). **v5p** is v5z without zero knowledge: the
same stream, transcript and arithmetic, stated once for both (`Spec.Membership.claimsAtWith`, `reduceBy`, `verifyBy`,
`verifyFrameBy`), with

* the transcript's name `quotient-v5p-plain` (`plainName`) in the label, in place of `membership-v5g`, with the same
  IV (`Spec.Membership.iv`: the chain's state of `membership-iv-v5g ‖ index root`);
* the sizes `2^14 … 2^23` rows (`plainSupported`);
* the **witness claim** on `W` itself (`2^m` words, `m = logRows + 2`: `ũ`'s coefficients then `ṽ`'s), at the data
  point `(c₀, p₁ … p_{h−1}, t)`, not embedded in a masked layout (`embedPoint`);
* the **copy claim** on the plain `T` (`2^(m+3)` words, word `x + 2^xb f + 2^(xb+2) g`: the kernel layout's `a = 0`
  half), at `(p₀ … p_{xb−1}, ε₀, ε₁, p_{xb} … p_{h−1}, ζ/(1 + ζ), κ)`: v5z's point without its `a = 0` coordinate.

The wiring claim, the values and the checks are v5z's. The PIOP contract's function (`plainVerifyFrameAt`) reads the
same `274`-byte input as membership's (`Spec.Membership.parseInput`). The deployment of interest has `2^22` rows
(`plainLogRows`): `W` `2^24` words, the index `2^24`, `T` `2^27`.
-/

@[expose] public section

namespace Spec.Plain

open LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.Membership (Statement Claims Commitments Reduced claimsAtWith reduceBy verifyBy verifyFrameBy
    minLogRows iv)
open LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Semantics (KeccakState)
open Spec.Membership (Statement Claims Commitments Reduced claimsAtWith reduceBy verifyBy verifyFrameBy minLogRows iv)

/-- The plain variant's transcript name (`Variant::Plain.name()`). -/
def plainName : Bytes := ascii "quotient-v5p-plain"

/-- The most rows supported (`Variant::Plain.max_log_rows()`); the fewest are membership's (`MIN_LOG_ROWS`). -/
def plainMaxLogRows : Nat := 23

/-- `Variant::Plain.supported`. -/
def plainSupported (logRows : Nat) : Bool := decide (minLogRows ≤ logRows ∧ logRows ≤ plainMaxLogRows)

/-- The deployment of interest: `2^22` rows (the ML-DSA-87 benchmark, `crates/mldsa/circuit`). -/
def plainLogRows : Nat := 22

/-- **`label_with(Variant::Plain, …)`**: the variant's name, the circuit's `iv` (membership's, of the index
commitment), the proof frame's resolved claim; the seed is its chain state (`seed_with`). -/
def plainLabel (index : Spec.LeanPcs.Commitment) (statement : Statement) : Bytes :=
  plainName ++ iv index ++ statement.resolvedClaim.bytes

/-- **The plain claims at the challenges** (`reduce_with(Variant::Plain, …)` after its reads), or `none` on a degenerate
challenge: `Spec.Membership.claimsAtWith` at `plain`, the witness point not embedded and the copy point without its
`a = 0` coordinate. -/
def plainClaimsAt (logRows : Nat) (words : List K) (alpha s t r x c sum nextU nextV : E) : Option Claims :=
  claimsAtWith true logRows words alpha s t r x c sum nextU nextV

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- **The plain reduction** over `π` (`reduce_with(Variant::Plain, …)`): `Spec.Membership.reduceBy` at `plainLabel`,
`2^14 … 2^23` rows and `plainClaimsAt`. -/
def plainReduceWith (index : Spec.LeanPcs.Commitment) (statement : Statement) (stream : List E) (logRows : Nat) :
    m (Option Reduced) :=
  reduceBy π (plainLabel index statement) (plainSupported logRows) (plainClaimsAt logRows statement.words) stream

/-- **The plain verifier down to the commitments and the three claims** over `π` (`verify_with(Variant::Plain, …)`):
`Spec.Membership.verifyBy` on `plainReduceWith`. -/
def plainVerifyWith (index : Spec.LeanPcs.Commitment) (statement : Statement) (stream : List E) (logRows : Nat) :
    m (Option (Commitments × Claims)) :=
  verifyBy statement (plainReduceWith π index statement stream logRows)

/-- **The plain PIOP contract's function** over `π`, at an index commitment and a size: `Spec.Membership.verifyFrameBy`
on `plainVerifyWith` (membership's `274`-byte input). -/
def plainVerifyFrameAt (index : Spec.LeanPcs.Commitment) (logRows : Nat) (input : Bytes) : m (Option (List Bytes)) :=
  verifyFrameBy (fun statement stream ↦ plainVerifyWith π index statement stream logRows) index input

/-- **The plain PIOP contract's function at `2^22` rows**, over `π`, at the index commitment `index`. -/
def plainVerifyFrameWith (index : Spec.LeanPcs.Commitment) (input : Bytes) : m (Option (List Bytes)) :=
  plainVerifyFrameAt π index plainLogRows input

end With

/-- `plainVerifyWith` over Keccak-f[1600] (`verify_with(Variant::Plain, …)`). -/
def plainVerify (index : Spec.LeanPcs.Commitment) (statement : Statement) (stream : List E) (logRows : Nat) :
    Option (Commitments × Claims) :=
  Id.run (plainVerifyWith Frame.keccakPermutation index statement stream logRows)

end Spec.Plain

end
