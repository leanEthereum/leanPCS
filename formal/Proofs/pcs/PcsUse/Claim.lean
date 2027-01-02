module

public import LeanPcs.Sound.Seedings
public import LeanPcs.Protocol.OpenWithHash
public import PcsUse.Multi
public import LeanPcs.OpenPruned
public import LeanVM.Protocol.LeanPcs.Claim

/-!
# A claim's bytes decode to the claim

leanPCS's verifier on bytes (`Spec.LeanPcs.verifyBytesWith`) decodes a claim's bytes (`Claim.encode`) to the claim
(`LeanPcs.Claim.decode_encode`), at a valid size, so on a claim's bytes it is the verifier on the claim
(`verifyBytesWith_encode`), and a claim's bytes are extracted (`ClaimExtracted`) exactly when the claim holds of the
extracted words (`claimExtracted_encode_iff`).
-/

@[expose] public section

namespace PcsUse

open Spec.LeanPcs Security.LeanPcs LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanPcs.Protocol LeanVM.Protocol

open LeanPcs hiding verifyBytesWith
open LeanVM.Semantics (KeccakState)
open LeanPcs.Protocol.Compile LeanVM.Protocol.Compile

/-- **leanPCS's verifier on a claim's bytes is the verifier on the claim**, at a valid size. -/
theorem verifyBytesWith_encode {m : Type → Type} [Monad m] [LawfulMonad m] (π : KeccakState → m KeccakState)
    {claim : Claim} (hv : ValidSize claim.point.length) (proof : Bytes) :
    verifyBytesWith π claim.encode proof = verifyWith π claim.point.length claim proof :=
  verifyBytesWith_of_decode π (claim.decode_encode hv)

/-- **A claim's bytes are extracted exactly when the claim holds of the extracted words**, at a
valid size. -/
theorem claimExtracted_encode_iff (extractor : CommitmentExtractor) (log : Rpm.Log)
    {claim : Claim} (hv : ValidSize claim.point.length) :
    ClaimExtracted extractor log claim.encode ↔
      ∃ words, extractor claim.point.length claim.commitment log = some words ∧ claim.Holds words := by
  have hd := claim.decode_encode hv
  refine ⟨fun h ↦ h _ hd, fun h d hd' ↦ ?_⟩
  rw [Option.mem_def, hd] at hd'
  cases hd'
  exact h

end PcsUse

end
