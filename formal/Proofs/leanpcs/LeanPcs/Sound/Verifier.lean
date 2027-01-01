module

public import LeanPcs.WithHash
public import LeanPcs.RpmCalls
public import LeanPcs.Sound.Rpm.Det

/-!
# leanPCS's verifier over the calls

The statement's verifier (`Spec.LeanPcs.verifyWith`) hashes with SHAKE256-320 over the permutation
it is given. The proofs' form takes the hash beside the permutation (`verifyWithHash S F`: `S` for
the Merkle trees and the seed, `F` for the sponge), its run the compiled reading at leanPCS's hash
kit (`runWithHashC kit`, `LeanPcs.WithHash`). Over the calls of the random-oracle model
(`PcsCalls`) it is `pcsV`.

What the transfer to the random-oracle model asks of it (`PcsVerifier`,
`LeanPcs.Sound.Rpm.Det`) is proved in `VerifierReal.lean` (it is the statement's verifier),
`VerifierDuplex.lean` (the duplex discipline) and `VerifierCost.lean` (at most
`verifierCallBound = 2^15 - 2` permutation calls), and packed in `VerifierPack.lean`.
-/

@[expose] public section

namespace LeanPcs

open Spec.LeanPcs LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanPcs.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol
open LeanVM.Semantics (KeccakState)
open LeanPcs.Protocol.Compile LeanVM.Protocol.Compile LeanPcs.Protocol.Compile.Rom LeanPcs.Protocol.Rpm
open OracleComp OracleSpec
open Common (lazyRandomPermutationOracles)

section Run

variable {m : Type → Type} [Monad m] (S : Bytes → m Digest320) (F : KeccakState → m KeccakState)

/-- **The sponge's seed of an opening**, with the SHAKE256-320 `S` (the statement's
`claimSeedWith`). -/
def claimSeedWithHash (shape : Spec.LeanPcs.Shape) (commitment : Commitment) (claim : PcsClaim shape.n) :
    m KeccakState := do
  let digest ← S (claimBytes shape commitment claim)
  F (seedInput #v[digest[0], digest[1], digest[2], digest[3]] #v[digest[4], 0, 0, 0])

/-- **The fold challenges of an accepted opening**, with the hash `S` and the permutation `F` (the
statement's `verifyFoldsWith`). -/
def verifyFoldsWithHash (shape : Spec.LeanPcs.Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (proof : Proof) : m (Option (List E)) :=
  match Spec.LeanPcs.ladder shape.n shape.logInvRate with
  | some levels@(first :: _) => do
    let seed ← claimSeedWithHash S F shape commitment claim
    let program := Spec.LeanPcs.verifyWhir levels shape.n claim.point.toList claim.value
    let roots := [(commitment.root, levelHeight shape.n first.whir, shape.lanes)]
    match ← runWithHashC kit Completion.stock S F program ⟨⟨seed, [], none⟩, proof, roots⟩ [] with
    | some (folds, s) => pure (if s.proof.isEmpty then some folds else none)
    | none => pure none
  | _ => pure none

/-- **The verifier of an opening**, with the hash `S` and the permutation `F` (the statement's
`verifyWith`). -/
def verifyWithHash (shape : Spec.LeanPcs.Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (proof : Proof) : m Bool := do
  pure (← verifyFoldsWithHash S F shape commitment claim proof).isSome

end Run

/-- The permutation calls of leanPCS's verifier, at most, on every proof at every shape. -/
def verifierCallBound : ℕ := 2 ^ 15 - 2

/-- **leanPCS's verifier over the calls** (`PcsCalls`), on what the adversary output. -/
def pcsV (z : ExtractionInput) : OracleComp PcsCalls Bool :=
  verifyWithHash callShake callPermutation z.shape z.commitment z.claim z.proof

end LeanPcs

end
