module

public import LeanPCS.Security.Membership
public import LeanPCS.Security.Plain
public import LeanPCS.Security.MldsaIndex
public import LeanPCS.Spec.Plain.Circuit
public import LeanPCS.Spec.Mldsa.Circuit.Signature
public import LeanPCS.Spec.Mldsa.Verifier

/-!
# ML-DSA-87's soundness statement

What an accepted v5p frame for the ML-DSA-87 circuit built for OpenSSL's key (`Spec.Mldsa.Circuit.deployed`, its
padded wiring `Spec.Mldsa.Circuit.deployedSigma ()`) should yield: numbered cells satisfying the circuit
(`Spec.Plain.Satisfies`) that spell a signature (`ExtractsWith spells`, `BreaksWith spells`). Two readings of "spell":
`SpellsSignature`, the `μ` and the signature read off the cells (`Spec.Mldsa.Circuit.muOf`, `sigOf`), the signature
valid on that `μ` for the key by FIPS 204's Verify_internal (`Spec.Mldsa.Fips204.verifyMu`), and the statement's five
words `h40("mldsa87-msg", μ)`; on bytes, `SpellsSignatureBytes`, the signature encoded by FIPS 204's sigEncode,
`sigBytes` bytes that ML-DSA.Verify_internal on bytes accepts for a public key's bytes on every `M′` of that `μ`.

The frame carries only `h40("mldsa87-msg", μ)`: that the `μ` read off the cells is the one a consumer computed
(`μ = H(tr ‖ M′, 64)`) rests on SHAKE256-320's collision resistance at the fixed Keccak-f[1600], which no theorem
bounds.

The experiment, the adversary and the bound are v5p's (`Plain.Model`); the extractor is a parameter here, as in
`Plain.Model.Extracts`.

The experiment's setup commits the circuit's index honestly over the permutation; the deployed contract holds a constant
(`Spec.Mldsa.Circuit.Data.indexCommitment`, generated from the Rust's `circuit::setup`). `IndexIsDeployed` says the
constant is the setup's with Keccak-f[1600], and `deployedIndexCheck` (`Security.MldsaIndex`) decides it
(`deployedIndexCheck_iff`; evaluated by `lake exe mldsa-soundness-check`). The PIOP contract's function
(`Spec.Mldsa.verifyFrame`) is, by its definition, v5p's verifier at Keccak-f[1600] and that constant, the model's
verifier (`Plain.Model.piop`) at Keccak-f[1600]: so, once `IndexIsDeployed` holds, the model is the deployment up to the
contract computing `verifyFrame` (tested, not proved).
-/

@[expose] public section

namespace LeanPCS.Security.Mldsa

open Spec Spec.Field Spec.Membership Spec.Mldsa.Circuit
open LeanPCS.Security.Membership (Outcome statementOf)

/-- **The cells spell a valid signature at `words`**: the `64` bytes `μ` read off them, the signature read off them
valid on `μ` for `fkey` (FIPS 204's Verify_internal), and `words` the five words of `h40("mldsa87-msg", μ)`. -/
def SpellsSignature (fkey : Spec.Mldsa.Fips204.ExpandedKey) (words : List K) (cells : Nat → K) : Prop :=
  (muOf cells).length = 64 ∧ Spec.Mldsa.Fips204.verifyMu fkey (muOf cells) (sigOf cells) = true ∧
    words = wordsOf 5 (Frame.h40 Spec.Mldsa.Circuit.msgTag (muOf cells))

/-- **The cells spell an encoded signature valid for the public key `pk` at `words`**: the `64` bytes `μ` read off
them, `words` the five words of `h40("mldsa87-msg", μ)`, and the signature read off them encoded by FIPS 204's
sigEncode (`sigEncode (sigOf cells)`), `sigBytes` bytes that FIPS 204's ML-DSA.Verify_internal on bytes
(`Spec.Mldsa.Fips204.verifyInternal`) accepts for `pk` on every `M′` whose message representative
`μ = H(H(pk, 64) ‖ M′, 64)` is that `μ` (ML-DSA.Verify's `M′ = 0 ‖ |ctx| ‖ ctx ‖ M` among them). -/
def SpellsSignatureBytes (pk : Bytes) (words : List K) (cells : Nat → K) : Prop :=
  (muOf cells).length = 64 ∧ (Spec.Mldsa.Fips204.sigEncode (sigOf cells)).length = Spec.Mldsa.Fips204.sigBytes ∧
    (∀ messagePrime, Spec.Mldsa.Fips204.mu (Spec.Mldsa.Fips204.tr pk) messagePrime = muOf cells →
      Spec.Mldsa.Fips204.verifyInternal pk messagePrime (Spec.Mldsa.Fips204.sigEncode (sigOf cells)) = true) ∧
    words = wordsOf 5 (Frame.h40 Spec.Mldsa.Circuit.msgTag (muOf cells))

/-- **The extractor finds a signature** for a frame: the frame names a resolved claim, and the cells the extractor
returns satisfy the circuit (its padded wiring `deployedSigma ()`) at the statement's words and spell a signature there
(`spells`: `SpellsSignature fkey` or `SpellsSignatureBytes pk`). -/
def ExtractsWith (spells : List K → (Nat → K) → Prop)
    (extractor : Spec.Membership.Statement → Bytes → Rpm.Log → (Nat → K)) (data : Bytes) (log : Rpm.Log) : Prop :=
  ∃ claim, Frame.resolvedClaim data = some claim ∧
    Spec.Plain.Satisfies (deployedSigma ()) (statementOf claim).words (extractor (statementOf claim) data log) ∧
    spells (statementOf claim).words (extractor (statementOf claim) data log)

/-- **The adversary breaks ML-DSA-87's soundness**: the frame is accepted and the extractor finds no signature
(`ExtractsWith spells`). -/
def BreaksWith (spells : List K → (Nat → K) → Prop)
    (extractor : Spec.Membership.Statement → Bytes → Rpm.Log → (Nat → K)) (outcome : Outcome) : Prop :=
  outcome.accepted = true ∧ ¬ ExtractsWith spells extractor outcome.attempt.data outcome.log

/-! ## The deployed index commitment -/

/-- **The deployed index commitment is the circuit's honest one**: v5p's `Plain.Model.IndexIsDeployed` at the padded
wiring of the circuit for OpenSSL's key and the deployed constant: leanPCS's commitment with Keccak-f[1600] of the words
the game's setup commits (`plainIndexWords σ`, `2^24` words) is `Spec.Mldsa.Circuit.Data.indexCommitment`. -/
def IndexIsDeployed : Prop :=
  Plain.Model.IndexIsDeployed (deployedSigma ()) Spec.Mldsa.Circuit.Data.indexCommitment

/-- **`deployedIndexCheck` decides `IndexIsDeployed`** (`Security.MldsaIndex`). -/
theorem deployedIndexCheck_iff : deployedIndexCheck () = true ↔ IndexIsDeployed :=
  decide_eq_true_iff

end LeanPCS.Security.Mldsa

end
