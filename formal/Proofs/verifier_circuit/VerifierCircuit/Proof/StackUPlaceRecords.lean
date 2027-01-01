module

public import VerifierCircuit.Proof.StackUPlaceReplay
public import VerifierCircuit.Proof.WhirRunsMerkle

open LeanPCS

/-! # The records of the placements

`Placements.new st L` records for any hints from any allocated builder where the cells of the stacking are bounded and
its data fits (`placements_records`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanPCS.Spec.Verifier (Layout)

/-- `Placements.new st L` records for any hints, and its placements are bounded and in shape. It needs the cells of the
stacking bounded and its data to fit (`NewFits`). -/
theorem placements_records {s : Builder} (hs : Allocated s) (st : Stacking) (L : Layout) (bound : StackingBound st s)
    (fits : NewFits st L) :
    Records s (Placements.new st L) (fun P t => PlacementsBound P t ∧ PlacementsShape st L P) :=
  let ⟨P, t, hrun, ht, kt, hB, _⟩ := placements_honestly hs (pre := fun _ => False) st L bound fits fun _ _ h => h.elim
  ⟨P, t, hrun, ht, kt.size, hB⟩

end VerifierCircuit.Proof
