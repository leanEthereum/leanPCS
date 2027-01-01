module

public import LeanPcs.Sound.Verifier
public import LeanPcs.Sound.Natural

/-!
# leanPCS's verifier over the calls is the statement's

At SHAKE256-320 over the permutation, the verifier with a hash of its own is the statement's
(`verifyWith_eq_withHash`); over the calls answered in the random-permutation model it is the
statement's over the lazily sampled permutation (`pcsV_real`); and the statement's
verifier commutes with the reading of the statement's model in VCVio (`verifierReadsInVcv`).
-/

@[expose] public section

open Security

namespace LeanPcs

open Spec.LeanPcs LeanVM.Protocol.KeccakHash LeanPcs.Protocol Common LeanVM.Protocol
open LeanVM.Semantics (KeccakState)
open LeanPcs.Protocol.Compile LeanVM.Protocol.Compile LeanPcs.Protocol.Compile.Rom LeanPcs.Protocol.Rpm
open OracleComp OracleSpec
open Common (lazyRandomPermutationOracles)

/-- **The statement's verifier is the verifier with SHAKE256-320 over the permutation.** -/
theorem verifyWith_eq_withHash {m : Type → Type} [Monad m] [LawfulMonad m]
    (π : KeccakState → m KeccakState) (shape : Spec.LeanPcs.Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) (proof : Proof) :
    Spec.LeanPcs.verifyWith π shape commitment claim proof =
      verifyWithHash (shake256_320With π) π shape commitment claim proof := by
  have hF : verifyFoldsWith π shape commitment claim proof =
      verifyFoldsWithHash (shake256_320With π) π shape commitment claim proof := by
    unfold verifyFoldsWith verifyFoldsWithHash
    generalize Spec.LeanPcs.ladder shape.n shape.logInvRate = L
    rcases L with _ | _ | ⟨first, tail⟩
    · rfl
    · rfl
    · simp only [Spec.LeanPcs.claimSeedWith, claimSeedWithHash, ← run_eq π _ _ _ _ {} ([] : List Ev),
        bind_map_left]
      refine bind_congr fun _ ↦ bind_congr fun a ↦ ?_
      rcases a with _ | ⟨f, s⟩ <;> rfl
  rw [Spec.LeanPcs.verifyWith, verifyWithHash, hF]

section Natural

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (S : Bytes → m Digest320) (F : KeccakState → m KeccakState)

include hpure hbind

/-- **A monad morphism commutes with the verifier over the hashes and the permutation.** -/
theorem verifyWithHash_natural (shape : Spec.LeanPcs.Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) (proof : Proof) :
    φ (verifyWithHash S F shape commitment claim proof) =
      verifyWithHash (fun x ↦ φ (S x)) (fun x ↦ φ (F x)) shape commitment claim proof := by
  simp only [verifyWithHash, verifyFoldsWithHash, claimSeedWithHash, hbind, hpure]
  split
  · simp only [hbind, runWithHashC_natural φ hpure hbind]
    congr 1
    refine bind_congr fun _ ↦ bind_congr fun a ↦ ?_
    split <;> exact hpure _
  · simp only [hpure]

/-- **A monad morphism commutes with the statement's verifier**, over `φ ∘ π`. -/
theorem verifyWith_natural (shape : Spec.LeanPcs.Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (proof : Proof) :
    φ (Spec.LeanPcs.verifyWith F shape commitment claim proof) =
      Spec.LeanPcs.verifyWith (fun x ↦ φ (F x)) shape commitment claim proof := by
  rw [verifyWith_eq_withHash, verifyWith_eq_withHash, verifyWithHash_natural φ hpure hbind]
  congr 1
  funext x
  exact shake256_320With_natural φ hpure hbind F x

end Natural

/-- **The statement's verifier over its `π`, read in VCVio, is the verifier over VCVio's.** -/
theorem verifierReadsInVcv : VerifierReadsInVcv := by
  intro shape commitment claim proof
  rw [verifyWith_natural (fun {_} ↦ Rpm.toOracleComp) (fun _ ↦ Rpm.toOracleComp_pure _)
    (fun _ _ ↦ Rpm.toOracleComp_bind _ _)]
  simp only [Rpm.toOracleComp_queryPermutation]

/-- **In the random-permutation model the verifier over the calls is the statement's** over the
lazily sampled permutation. -/
theorem pcsV_real (z : ExtractionInput) :
    simulateQ pcsCallsOverRandomPermutation (pcsV z) =
      simulateQ lazyRandomPermutationOracles
        (Spec.LeanPcs.verifyWith Common.queryPermutation z.shape z.commitment z.claim z.proof) := by
  have hπ : (fun x ↦ simulateQ lazyRandomPermutationOracles (Common.queryPermutation x)) =
      LeanVM.lazyPermutationForward := by
    funext s
    simp only [Common.queryPermutation, simulateQ_spec_query]
    rfl
  rw [pcsV, verifyWithHash_natural (fun {_} ↦ simulateQ pcsCallsOverRandomPermutation)
      (fun _ ↦ simulateQ_pure _ _) (fun _ _ ↦ simulateQ_bind _ _ _),
    verifyWith_natural (fun {_} ↦ simulateQ lazyRandomPermutationOracles)
      (fun _ ↦ simulateQ_pure _ _) (fun _ _ ↦ simulateQ_bind _ _ _), hπ,
    verifyWith_eq_withHash LeanVM.lazyPermutationForward]
  congr 1
  funext x
  simp only [callShake, callHash, simulateQ_spec_query, pcsCallsOverRandomPermutation,
    pcsHashWith_shake]

end LeanPcs

end
