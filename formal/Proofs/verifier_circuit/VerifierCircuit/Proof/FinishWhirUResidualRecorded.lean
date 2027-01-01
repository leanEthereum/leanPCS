module

public import VerifierCircuit.Proof.AsmUTraceBounds
public import VerifierCircuit.Proof.FinishWhirUResidualLevel
public import VerifierCircuit.Proof.FinishWhirUResidualLadder

/-! # The residual entries of a front recording have new cells

The front recording of the range of a capacity runs the size gadget, whose ladder has a level that writes each residual
entry (`readAnnouncedU_residualLevel`), and the Merkle openings of the pool keep the growth of the recording. So after
the levels of WHIR on the pool, the residual entries have allocated cells with pairwise different first limbs
(`recordedU_residualCells`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal (Range)
open Security.Pi1 (Input)
attribute [local instance] growthInvariant

/-- After the levels of WHIR on the pool, the residual entries of each front recording of the range of a capacity have
allocated cells with pairwise different first limbs. -/
theorem recordedU_residualCells : ∀ {code : List K} {cap : Nat} {r : Range} {l : LeanVM.Protocol.Verifier.Layout},
    Range.ofCapacity code cap = some r → r.layout code = some l → ∀ {i : Input} {u : Bytes} {f : FrontTraceU},
    recordedFrontU l r code i u f → ResidualCells Universal.Merkle.openings f.result.opening := by
  intro code cap r l _ hr i u f front
  obtain ⟨ws, b, t, a, pub, seed, walk⟩ := frontU_parts front
  obtain ⟨counts, rows, t₁, a₁, sizes, ladderEq⟩ := walk_ladder walk
  obtain ⟨alloc, ready, -⟩ := initial_prefix pub seed rfl
  refine residualCells_of poolOpeningsPorts ?_
  rw [ladderEq]
  exact readAnnouncedU_residualLevel hr alloc ready sizes ((readAnnouncedU_constantStack l r).run sizes)

end VerifierCircuit.Proof
