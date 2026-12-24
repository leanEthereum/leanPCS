module

public import Pi2.Complete
public import Recursion.Natural

/-!
# The recursion's completeness: what it takes

* **`Pi1Honest`**: what π1-rec4's honest prover (`Spec.Pi1.proveWith`) gives the recursion (proved,
  `Recursion.Complete.pi1Honest`): it commutes with monad morphisms (it is written over its two permutations in any
  monad), at a reference shape it makes its calls of the permutation of its commitments and openings within `2^34`,
  on every path of the model a proof it makes has three openings, and at every permutation `g` and a reference shape
  a proof it makes has three openings, each claim well-formed and accepted by leanPCS's verifier at `g`.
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
  /-- At a reference shape, its calls of the random permutation, its Fiat–Shamir at Keccak-f[1600]: at most `2^34`. -/
  cost : ∀ shape ∈ Security.Pi1.shapes, ∀ (programIv : Bytes) (program : Spec.KeccakVm.Program) (publicInput : Bytes)
    (witness : Spec.KeccakVm.Witness),
    (Spec.Pi1.proveWith Spec.Frame.keccakPermutation Rpm.queryPermutation shape programIv program publicInput
      witness).QueryCostAtMost Rpm.permutationCallCost (2 ^ 34)
  /-- On every path of the model, a proof it makes has three openings (what the frame check verifies, so its calls). -/
  three : ∀ (shape : Spec.Pi1.Shape) (programIv : Bytes) (program : Spec.KeccakVm.Program) (publicInput : Bytes)
    (witness : Spec.KeccakVm.Witness),
    PcsUse.Always (Spec.Pi1.proveWith Spec.Frame.keccakPermutation Rpm.queryPermutation shape programIv program
      publicInput witness) fun o ↦ ∀ proof, o = some proof → proof.openings.length = 3
  /-- At every permutation `g` and a reference shape, a proof it makes has three openings, each claim well-formed and
  accepted at `g`. -/
  accepted : ∀ (g : KeccakState → KeccakState), ∀ shape ∈ Security.Pi1.shapes, ∀ (programIv : Bytes)
    (program : Spec.KeccakVm.Program) (publicInput : Bytes) (witness : Spec.KeccakVm.Witness)
    (proof : Spec.Pi1.Proof),
    Id.run (Spec.Pi1.proveWith (m := Id) keccakPerm (fun x ↦ pure (g x)) shape programIv program publicInput witness) =
        some proof →
      proof.openings.length = 3 ∧ ∀ o ∈ proof.openings, Spec.Frame.wellFormed o.1 = true ∧
        Id.run (LeanPcs.verifyBytesWith (M := Id) (fun x ↦ pure (g x)) Spec.Frame.logInvRate o.1 o.2) = true

/-- A deployment's π1 shape is a reference shape. -/
theorem pi1Shape_mem {F : Fold} {d : Spec.Recursion.Deployment} (hd : d ∈ deployments F) :
    d.pi1Shape ∈ Security.Pi1.shapes := by
  rcases List.mem_cons.mp hd with rfl | hd
  · exact List.mem_cons_self
  · rcases List.mem_singleton.mp hd with rfl
    exact List.mem_cons_of_mem _ List.mem_cons_self

/-- **The deployments' circuits of a fold** at every π1 setup commitment: the facts soundness takes
(`Pi2.Sound.Facts`), the fold, its rows (`Pi2.Sound.foldLogRow`: 8 for the fold values, 32 for the block fold), three
reads, each a claim's hash. -/
structure Deployed (F : Fold) : Prop where
  facts : ∀ d ∈ deployments F, ∀ st : Setup, Pi2.Sound.Facts (instanceAt d st)
  fold : ∀ d ∈ deployments F, ∀ s : LeanPcs.Commitment, (VerifierSpec.of (circuitAt d s)).fold = F
  reads : ∀ d ∈ deployments F, ∀ s : LeanPcs.Commitment, (circuitAt d s).reads = List.replicate 3 .hash
  logRow : ∀ d ∈ deployments F, ∀ s : LeanPcs.Commitment,
    (VerifierSpec.of (circuitAt d s)).logRow = Pi2.Sound.foldLogRow F
  blockDiag : ∀ d ∈ deployments F, ∀ s : LeanPcs.Commitment, Pi2.Sound.blockCheck F (circuitAt d s) = true

open Pi2.Complete in
/-- **What a reduction of the honest stream gives**: it names `W`'s and `Q`'s commitments, reads the reads' hashes,
and its three claims hold on the committed words (`Pi2.Complete.AlgebraFacts`' second half). -/
def ClaimsHold (inst : Instance) (reads : Bytes)
    (wCom : LeanPcs.Prover.Committed inst.circuit.witnessShape)
    (qCom : LeanPcs.Prover.Committed ⟨(stackVars inst.circuit.logN).2.1, Spec.Frame.logInvRate⟩)
    (reduced : Reduced) : Prop :=
  reduced.witnessRoot = LeanPcs.digestBytes wCom.commitment.root ∧
    reduced.witnessOod = wCom.commitment.oodValue ∧
    reduced.quotientRoot = LeanPcs.digestBytes qCom.commitment.root ∧
    reduced.quotientOod = qCom.commitment.oodValue ∧
    reduced.hashes.flatten = reads.take (40 * reduced.hashes.length) ∧
    reduced.witness.1.length = inst.circuit.witnessShape.n ∧
    reduced.witness.2 = (wCom.claimAt (Membership.toPoint _ reduced.witness.1)).value ∧
    reduced.setup.1.length = inst.circuit.setupShape.n ∧
    reduced.setup.2 =
      LeanVM.Protocol.Verifier.multilinearEval ((setupWords inst.circuit).toList.map ofK) reduced.setup.1 ∧
    reduced.quotient.1.length = (stackVars inst.circuit.logN).2.1 ∧
    reduced.quotient.2 = (qCom.claimAt (Membership.toPoint _ reduced.quotient.1)).value

open Pi2.Complete Pi2.Sound in
/-- **The algebra's claims half, for a fold**: an instance of the fold, shaped (`Facts`, three hash reads, its rows,
`blockCheck`), a witness holding π2's relation with every public term and of nonzero polynomial, the honest stream at a
permutation `g` (with the block fold, its polynomial nonzero): off a degenerate `α`, any reduction of it gives `ClaimsHold`. From `AlgebraFacts .values`
(`algebraClaims_values`) and `AlgebraFactsBlock` (`algebraClaims_block`). -/
def AlgebraClaims (F : Fold) : Prop :=
  ∀ (inst : Instance) (g : KeccakState → KeccakState) (claim reads : Bytes) (w : Array K) (publicInput : Bytes)
    stream wCom qCom head,
    inst.spec.fold = F → Facts inst → Spec.Pi2.publicInputOf claim = some publicInput →
    inst.spec.reads = [.hash, .hash, .hash] → inst.spec.logRow = foldLogRow F → blockCheck F inst.circuit = true →
    reads.length = 120 → (∀ i < 2 ^ inst.circuit.logN, inst.circuit.sigma.getD i 0 < 2 ^ extBasis) →
    Holds inst.circuit w (scalarsOf inst.spec publicInput reads) →
    SatAll inst.circuit (fun i ↦ inst.circuit.sigma.getD i 0) (scalarsOf inst.spec publicInput reads)
      (wPoly inst.circuit.logN w) → (F = .block → wPoly inst.circuit.logN w ≠ 0) →
    Id.run (streamWith (fun x ↦ pure (g x)) inst claim reads w) = some (stream, wCom, qCom) →
    headOf (fun x ↦ pure (g x)) inst claim stream = some head → head.alpha ∉ alphaBad inst.circuit →
    ∀ reduced, Id.run (inst.verifyWith (fun x ↦ pure (g x)) claim stream) = some reduced →
      ClaimsHold inst reads wCom qCom reduced

/-- **D8t's claims half** from its algebra's facts. -/
theorem algebraClaims_values (ha : Pi2.Complete.AlgebraFacts .values) : AlgebraClaims .values := by
  intro inst g claim reads w publicInput stream wCom qCom head hf hF hp hr hl _ hrl hs hh hsat _ hstr hhd ha' reduced hv
  obtain ⟨_, -, hA⟩ := ha
  exact (hA inst g claim reads w publicInput stream wCom qCom head hf hF hp hr hl hrl hs hh hsat hstr hhd ha').2
    reduced hv

/-- **The block fold's claims half** from its algebra's facts. -/
theorem algebraClaims_block (ha : Pi2.Complete.AlgebraFactsBlock) : AlgebraClaims .block := by
  intro inst g claim reads w publicInput stream wCom qCom head hf hF hp hr hl hb hrl hs hh hsat hnz hstr hhd ha'
    reduced hv
  obtain ⟨_, _, -, -, hA⟩ := ha
  exact (hA inst g claim reads w publicInput stream wCom qCom head hf hF hp hr hl hb hrl hs hh hsat (hnz rfl) hstr hhd
    ha').2 reduced hv

/-- **The honest witness's polynomial is not zero** at the block fold's deployments, whenever π1's recorded graph accepts
(the block fold's algebra takes it); nothing at the fold values. -/
def WitnessNonzero (F : Fold) : Prop :=
  F = .block → ∀ d ∈ deployments F, ∀ (s : LeanPcs.Commitment) (publicInput stream : Bytes) (claims : List Bytes),
    publicInput.length = 32 →
    (Spec.Pi1.record d.pi1Shape s).run (Spec.Pi1.contractIv d.pi1Shape programIv s) publicInput stream =
      some claims →
    let plan := planAt d.fold d.pi1Shape programIv s
    Pi2.Complete.wPoly (adapt plan.layout).logN (plan.witness (plan.words publicInput stream)) ≠ 0

/-- At the fold values, nothing. -/
theorem witnessNonzero_values : WitnessNonzero .values := fun h ↦ nomatch h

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

/-- info: 'Recursion.Complete.algebraClaims_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.algebraClaims_values

/-- info: 'Recursion.Complete.algebraClaims_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.algebraClaims_block

/-- info: 'Recursion.Complete.completeness_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.completeness_iff

end
