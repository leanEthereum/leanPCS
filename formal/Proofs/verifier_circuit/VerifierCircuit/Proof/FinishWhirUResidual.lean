module

public import VerifierCircuit.Proof.FinishWhirUFinalEval

/-! # The residual entries after the levels have new cells

The levels of WHIR add the residual of the last level of each class to the residual of the fold state. A level with a
last selector that is not the constant 0 writes the outputs of its residual blocks, which are new front words or new
products. `ResidualCells` says that after the levels each residual entry has allocated cells, and that the first limbs
of the entries are pairwise different.
-/

@[expose] public section

namespace VerifierCircuit.Proof
open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- After the levels, the residual entries have allocated cells with pairwise different first limbs. -/
def ResidualCells (merkle : Whir.Openings) (opening : Universal.Opening) : Prop :=
  ∀ {s b : Builder} {t u : Transcript} {state : Whir.FoldState} {pool : merkle.Pool},
    (((List.range opening.ladder.levels.length).foldlM
      (fun ((state, pool) : Whir.FoldState × merkle.Pool) level => state.level merkle pool opening.ladder level)
      (Whir.FoldState.new opening, merkle.default)).run t).run s = some (((state, pool), u), b) →
    FirstCells state.residual b.values.size

end VerifierCircuit.Proof
