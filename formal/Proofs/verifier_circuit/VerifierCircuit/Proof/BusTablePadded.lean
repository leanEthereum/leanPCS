module

public import Spec.Verifier.Bus

/-! # The table sumcheck at a padded equality point

`tableWeights` reads the equality point with zero past its end. So zeros appended to the point change no weight and no
run of `tableSumcheck`. -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakHash (digestHalves)

theorem tableWeights_padded (heights : List Nat) (ep point : List E) (n : Nat) :
    tableWeights heights (ep ++ List.replicate n 0) point = tableWeights heights ep point := by
  have getD : ∀ coord, (ep ++ List.replicate n 0).getD coord 0 = ep.getD coord 0 := by
    intro coord
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append]
    split
    · rfl
    · simp only [List.getElem?_replicate]
      split <;> simp_all
  simp only [tableWeights, getD]

theorem tableSumcheck_padded (heights : List Nat) (forms : List (List Form)) (fp ep : List E) (n : Nat)
    (target : E) :
    tableSumcheck heights forms fp (ep ++ List.replicate n 0) target =
      tableSumcheck heights forms fp ep target := by
  simp only [tableSumcheck, tableWeights_padded]

end VerifierCircuit.Proof
