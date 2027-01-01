module

public import LeanPCS.Spec.Mldsa.Fips204.Rounding
public import LeanPCS.Spec.Mldsa.Fips204.Sample

/-!
# ML-DSA-87: verification

FIPS 204's ML-DSA.Verify_internal (Algorithm 8) on the message representative `μ` (external μ, step 7 computed
outside) and the expanded public key `(Â, t̂ = NTT(t1 · 2^d))`: `verifyMu`, and `trace`, what it computes (the
challenge `c`, `w'_approx`, `w'1`, `c̃'`), the witness the circuit is built on. ML-DSA.Verify (Algorithm 3) on the
public key's, the message's, the context's and the signature's bytes: `verify`.
`crates/mldsa/circuit/src/mldsa.rs`: `ExpandedKey`, `Trace`, `verify_mu`, `message_prime`, `mu`, `verify`.

Two points beyond the standard's text, both as the Rust:
- `verifyMu` takes a decoded signature, whose hint may have more than `ω` ones (sigDecode's never does: HintBitUnpack
  reads at most `ω` indices); it rejects those, the check the standard states in its text on Algorithm 8 ("`h`
  contains no more than `ω` nonzero coefficients").
- SampleInBall and ExpandA read the XOFs to FIPS 204 Appendix C's limits (`Spec.Mldsa.Fips204.Sample`): verification
  rejects where they are reached.
-/

@[expose] public section

namespace LeanPCS.Spec.Mldsa.Fips204

/-- The public key as verification uses it: `Â` (ExpandA) and `t̂ = NTT(t1 · 2^d)`, both in the NTT domain
(`ExpandedKey`). -/
structure ExpandedKey where
  aHat : Matrix
  tHat : Vector Poly 8

/-- The expanded key of a decoded public key (`ExpandedKey::of`): `none` only where ExpandA reaches its limit. -/
def expandKey (pk : PublicKey) : Option ExpandedKey :=
  (expandA pk.rho).map fun aHat ↦ { aHat, tHat := pk.t1.map fun t ↦ ntt (t.map (· * 2 ^ d)) }

/-- What Verify_internal computes (`Trace`): the challenge `c = SampleInBall(c̃)` (coefficients in `{−1, 0, 1}`),
`w'_approx` (in `[0, q)`), `w'1 = UseHint(h, w'_approx)` and `c̃' = H(μ ‖ w1Encode(w'1), λ/4)`. -/
structure Trace where
  c : Poly
  w : Vector Poly 8
  w1 : Vector Poly 8
  ctilde : Bytes

/-- `Σ_s Â[r][s] ∘ ẑ[s]` (MatrixVectorNTT, Algorithm 48, row `r`). -/
def rowTimes (row : Vector Poly 7) (zHat : Vector Poly 7) : Poly :=
  (List.range 7).foldl (fun acc s ↦ addPoly acc (mulNtt row[s]! zHat[s]!)) Poly.zero

/-- **`w'_approx`** (Algorithm 8, step 9): `NTT⁻¹(Â ∘ NTT(z) − NTT(c) ∘ t̂)`. -/
def wApprox (key : ExpandedKey) (c : Poly) (z : Vector Poly 7) : Vector Poly 8 :=
  let cHat := ntt c
  let zHat := z.map ntt
  Vector.ofFn fun r ↦ intt (subPoly (rowTimes key.aHat[r] zHat) (mulNtt cHat key.tHat[r]))

/-- **`w'1`** (Algorithm 8, step 10): UseHint coefficient by coefficient. -/
def w1Of (h : Hint) (w : Vector Poly 8) : Vector Poly 8 :=
  Vector.ofFn fun r ↦ Vector.ofFn fun j ↦ useHint h[r][j] w[r][j]

/-- **What Verify_internal computes** (Algorithm 8, steps 8–12) on `μ`, the expanded key and a signature: `c`,
`w'_approx`, `w'1`, `c̃'`; `none` only where SampleInBall reaches its limit. -/
def trace (key : ExpandedKey) (mu : Bytes) (sig : Signature) : Option Trace :=
  (sampleInBall sig.ctilde).map fun c ↦
    let w := wApprox key c sig.z
    let w1 := w1Of sig.h w
    { c, w, w1, ctilde := shake256 (mu ++ w1Encode w1) ctildeBytes }

/-- The number of ones of a hint. -/
def hintWeight (h : Hint) : Nat := h.toList.foldl (fun acc hi ↦ acc + (hi.toList.filter id).length) 0

/-- `‖z‖∞ < γ1 − β` (Algorithm 8, step 13). -/
def zNormOk (z : Vector Poly 7) : Bool := z.toList.all fun p ↦ polyNormInf p < gamma1 - beta

/-- **Verify_internal on `μ`** (Algorithm 8, external μ; `verify_mu`): `‖z‖∞ < γ1 − β`, at most `ω` ones in the hint,
and `c̃ = c̃'`. -/
def verifyMu (key : ExpandedKey) (mu : Bytes) (sig : Signature) : Bool :=
  zNormOk sig.z && hintWeight sig.h ≤ omega &&
    match trace key mu sig with
    | some t => t.ctilde == sig.ctilde
    | none => false

/-- Verify_internal on `μ` with its trace (`verify_mu`): the trace if it accepts. -/
def verifyMuTrace (key : ExpandedKey) (mu : Bytes) (sig : Signature) : Option Trace :=
  if verifyMu key mu sig then trace key mu sig else none

/-- `M' = IntegerToBytes(0, 1) ‖ IntegerToBytes(|ctx|, 1) ‖ ctx ‖ M` (Algorithm 3, step 5; `message_prime`). -/
def messagePrime (message ctx : Bytes) : Bytes := [0, ctx.length.toUInt8] ++ ctx ++ message

/-- `tr = H(pk, 64)` (Algorithm 8, step 6). -/
def tr (pk : Bytes) : Bytes := shake256 pk 64

/-- `μ = H(tr ‖ M', 64)` (Algorithm 8, step 7; `mu`). -/
def mu (tr messagePrime : Bytes) : Bytes := shake256 (tr ++ messagePrime) 64

/-- **ML-DSA.Verify_internal** (Algorithm 8) on the public key's bytes, `M'` and the signature's bytes: false on
inputs of other lengths and where the hint is `⊥` (step 3). -/
def verifyInternal (pk messagePrime sigma : Bytes) : Bool :=
  pk.length == pkBytes && sigma.length == sigBytes &&
    match sigDecode sigma, expandKey (pkDecode pk) with
    | some sig, some key => verifyMu key (mu (tr pk) messagePrime) sig
    | _, _ => false

/-- **ML-DSA.Verify** (Algorithm 3): false on a context of more than 255 bytes (the standard's `⊥`), else
Verify_internal on `M' = 0 ‖ |ctx| ‖ ctx ‖ M` (`verify`). -/
def verify (pk message ctx sigma : Bytes) : Bool :=
  ctx.length ≤ 255 && verifyInternal pk (messagePrime message ctx) sigma

end LeanPCS.Spec.Mldsa.Fips204

end
