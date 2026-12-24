module

public import Pi2.Complete
public import Recursion.Natural

/-!
# The recursion's completeness: what it takes

* **`Pi1Honest`**: what π1-rec4's honest prover (`Spec.Pi1.proveWith`, WP-π1c) must give the recursion: it commutes
  with monad morphisms (it is written over its two permutations in any monad), it makes its calls of the permutation
  of its commitments and openings within `2^32`, on every path of the model a proof it makes has three openings, and
  at every permutation `g` a proof it makes has three openings, each claim well-formed and accepted by leanPCS's
  verifier at `g`.
* **`Deployed fold`**: what the deployments' circuits of a fold are at every π1 setup commitment: `Pi2.Sound.Facts`
  (as soundness takes it), the fold and its rows, three reads, each a claim's hash.
* **`CompletenessWith bound`**: `Security.Recursion.Completeness`'s statement at a bound
  (`completeness_iff`: at `Security.Recursion.completenessBound` it is that statement).
-/

@[expose] public section

namespace Recursion.Complete

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Semantics
open Security.Recursion

/-- **What π1-rec4's honest prover gives the recursion.** -/
structure Pi1Honest : Prop where
  /-- It commutes with monad morphisms: over `φ ∘ fs`, `φ ∘ pcs`, it is its image by `φ`. -/
  natural : ∀ {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
    (φ : ∀ {α : Type}, m α → n α), (∀ {α : Type} (a : α), φ (pure a) = pure a) →
    (∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a)) →
    ∀ (fs pcs : KeccakState → m KeccakState) (shape : Spec.Pi1.Shape) (programIv : Bytes)
      (program : Spec.KeccakVm.Program) (publicInput : Bytes) (witness : Spec.KeccakVm.Witness),
      φ (Spec.Pi1.proveWith fs pcs shape programIv program publicInput witness) =
        Spec.Pi1.proveWith (fun x ↦ φ (fs x)) (fun x ↦ φ (pcs x)) shape programIv program publicInput witness
  /-- Its calls of the random permutation, its Fiat–Shamir at Keccak-f[1600]: at most `2^32`. -/
  cost : ∀ (shape : Spec.Pi1.Shape) (programIv : Bytes) (program : Spec.KeccakVm.Program) (publicInput : Bytes)
    (witness : Spec.KeccakVm.Witness),
    (Spec.Pi1.proveWith Spec.Frame.keccakPermutation Rpm.queryPermutation shape programIv program publicInput
      witness).QueryCostAtMost Rpm.permutationCallCost (2 ^ 32)
  /-- On every path of the model, a proof it makes has three openings (what the frame check verifies, so its calls). -/
  three : ∀ (shape : Spec.Pi1.Shape) (programIv : Bytes) (program : Spec.KeccakVm.Program) (publicInput : Bytes)
    (witness : Spec.KeccakVm.Witness),
    PcsUse.Always (Spec.Pi1.proveWith Spec.Frame.keccakPermutation Rpm.queryPermutation shape programIv program
      publicInput witness) fun o ↦ ∀ proof, o = some proof → proof.openings.length = 3
  /-- At every permutation `g`, a proof it makes has three openings, each claim well-formed and accepted at `g`. -/
  accepted : ∀ (g : KeccakState → KeccakState) (shape : Spec.Pi1.Shape) (programIv : Bytes)
    (program : Spec.KeccakVm.Program) (publicInput : Bytes) (witness : Spec.KeccakVm.Witness)
    (proof : Spec.Pi1.Proof),
    Id.run (Spec.Pi1.proveWith (m := Id) keccakPerm (fun x ↦ pure (g x)) shape programIv program publicInput witness) =
        some proof →
      proof.openings.length = 3 ∧ ∀ o ∈ proof.openings, Spec.Frame.wellFormed o.1 = true ∧
        Id.run (LeanPcs.verifyBytesWith (M := Id) (fun x ↦ pure (g x)) Spec.Frame.logInvRate o.1 o.2) = true

/-- **The deployments' circuits of a fold** at every π1 setup commitment: the facts soundness takes
(`Pi2.Sound.Facts`), the fold, its rows (`Pi2.Sound.foldLogRow`: 8 for the fold values, 32 for the block fold), three
reads, each a claim's hash. -/
structure Deployed (F : Fold) : Prop where
  facts : ∀ d ∈ deployments F, ∀ st : Setup, Pi2.Sound.Facts (instanceAt d st)
  fold : ∀ d ∈ deployments F, ∀ s : LeanPcs.Commitment, (VerifierSpec.of (circuitAt d s)).fold = F
  reads : ∀ d ∈ deployments F, ∀ s : LeanPcs.Commitment, (circuitAt d s).reads = List.replicate 3 .hash
  logRow : ∀ d ∈ deployments F, ∀ s : LeanPcs.Commitment,
    (VerifierSpec.of (circuitAt d s)).logRow = Pi2.Sound.foldLogRow F

/-- **The recursion's completeness at a bound**: `Security.Recursion.Completeness`'s statement with `bound fold Q` for
`completenessBound fold Q`. -/
def CompletenessWith (fold : Fold) (bound : Nat → Rat) : Prop :=
  ∀ deployment ∈ deployments fold, ∀ (program : Spec.KeccakVm.Program)
    (adversary : Setup → Rpm.Comp CompletenessChoice) (Q : Nat),
    (∀ setup, (adversary setup).QueryCostAtMost Rpm.permutationCallCost Q) →
    Rpm.Pr (Rpm.run (completenessExperiment deployment program adversary))
        (fun outcome ↦ outcome.choice.Valid deployment program ∧ outcome.accepted = false) ≤
      bound Q +
        Rpm.Pr (Rpm.run (completenessExperiment deployment program adversary))
          (fun outcome ↦ outcome.choice.Valid deployment program ∧ outcome.pi1Fails = true)

/-- **At Security's bound, the statement.** -/
theorem completeness_iff (fold : Fold) :
    Security.Recursion.Completeness fold ↔ CompletenessWith fold (completenessBound fold) := Iff.rfl

end Recursion.Complete

/-- info: 'Recursion.Complete.completeness_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.completeness_iff

end
