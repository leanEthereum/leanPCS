module

public import VerifierCircuit.Proof.FinishWhirUClassesLevelRows
public import VerifierCircuit.Proof.FinishWhirUPoolClassesOpening
public import VerifierCircuit.Proof.FinishWhirUAddressesEmpty
import VerifierCircuit.Proof.FinishPoolReady

/-! # Copy classes and the empty queue of the pool openings of WHIR

The pool openings keep the copy classes of the input words (`OpeningsClasses`) for each walk predicate that grows
with the builder. An opening keeps the sponge, so it keeps an empty queue (`EmptyQueueKept`).
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit
attribute [local instance] growthInvariant

/-- The pool openings keep the copy classes of the input words, with `PoolReachedU W` as the bound of the pool. -/
theorem poolOpeningsClasses {W : Builder → Word → Prop}
    (hW : ∀ {i : Word} {s t : Builder}, W s i → ForestReady s → RecordingGrowth s t → InputClassesKept s t → W t i) :
    OpeningsClasses Universal.Merkle.openings (PoolReachedU W) W :=
  ⟨fun h hs g k => h.grow @hW hs g k, @hW, PoolReachedU.empty W, open_classesU @hW, Pool.close_inputU @hW⟩

/-- A pool opening keeps an empty queue (the hypothesis `opens` of `verifyWhirU_empty`). -/
theorem poolOpenings_empty (pool : Universal.Merkle.openings.Pool) (tree : Universal.Merkle.Tree) (queries : List Val)
    (rowWords : OneHot) (leafWords : Nat) (fold : List Word → Build Val) :
    EmptyQueueKept (Universal.Merkle.openings.open pool tree queries rowWords leafWords fold) :=
  SpongePost.bind ⟨fun hp run => (entries_run run).2.1 ▸ hp⟩ fun ⟨_, _⟩ => SpongePost.lift _

end VerifierCircuit.Proof
