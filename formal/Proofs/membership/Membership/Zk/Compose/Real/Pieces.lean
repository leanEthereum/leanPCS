-- New here: the masked prover's pieces at a fixed function for the permutation, where the deployed run reports no
-- degenerate challenge.
module

public import Membership.Zk.Compose.Real.Deployed

/-!
# The masked pieces are the deployed ones off the degenerate runs

At a function for the permutation and the tree hash (the monad `Id`), for any masked layout:

* `maskedCommitH_eq`: the masked commitment is the honest commitment of the layout's table;
* `zkProveStopH_eq_proveH`: where the point hides the data, the opening is made and the verifier's run on it gives
  fold values none of level `0` in `K` (`openBad` false at the layout's point), the stopped opening is the honest one
  at the layout's point (`zkProveH_eq_stop`).

Pieces of `DeployedCoupled`.
-/

@[expose] public section

namespace Membership.Zk.Compose

open LeanPcs Spec.LeanPcs LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization
  LeanPcs.Zk.Masked Spec.LeanPcs.Prover LeanPcs.Prover

variable {L : ZkLayout} (H : List UInt8 → Id Digest320) (π : KeccakState → Id KeccakState)

/-- **The masked commitment is the honest commitment of its layout's table** on an admitted layout. -/
theorem maskedCommitH_eq {n logInvRate : Nat} (hv : L.Valid n logInvRate)
    (data : Vector K (L.dataLen n)) (m0 : Vector K (2 ^ (n + 2))) :
    maskedCommitH L (M := Id) H logInvRate data m0 = commitH H ⟨n + 2, logInvRate⟩ (L.table data m0) := by
  have hmin : ¬ n + 2 < Spec.LeanPcs.Zk.minVariables := not_lt.2 hv.zk.2
  simp only [maskedCommitH, hmin, ↓reduceIte]

/-- **The stopped opening is the honest one where the run is not degenerate.** -/
theorem zkProveStopH_eq_proveH {n logInvRate : Nat} (hv : L.Valid n logInvRate)
    (c : Committed ⟨n + 2, logInvRate⟩) (p : Vector E n) (fuel : Nat) {proof : Spec.Bytes}
    (hp : L.hides p = true)
    (hproof : proveH (M := Id) H π c (L.point p) fuel = some proof) {folds : List E}
    (hfolds : verifyFoldsH (M := Id) H π ⟨n + 2, logInvRate⟩ c.commitment (c.claimAt (L.point p)) proof =
      some folds)
    (hk : (folds.take LeanVM.Parameters.Whir.initialFold).all (fun x ↦ !inK x) = true) :
    zkProveStopH L (M := Id) H π c p fuel = some proof := by
  rw [← zkProveH_eq_stop H π hv c p fuel]
  simp only [maskedProveH, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [show (proveH H π c (L.point p) fuel : Option Spec.Bytes) = some proof from hproof]
  simp only [bind, pure]
  rw [show (verifyFoldsH H π ⟨n + 2, logInvRate⟩ c.commitment (c.claimAt (L.point p)) proof :
    Option (List E)) = some folds from hfolds]
  simp only [hk, ↓reduceIte]

end Membership.Zk.Compose

end
