-- New here: the masked prover's pieces at a fixed function for the permutation, where the deployed run reports no
-- degenerate challenge.
module

public import Membership.Zk.Compose.Real.Deployed

/-!
# The masked pieces are the deployed ones off the degenerate runs

At a function for the permutation and the tree hash (the monad `Id`), for any masked layout:

* `maskedCommitH_first`: where the first attempt's commitment has an out-of-domain point with no coordinate in `K`
  (`oodBad` false), the masked commitment is that attempt's;
* `zkProveStopH_eq_proveH`: where the point hides the data, the opening is made and the verifier's run on it gives
  fold values none of level `0` in `K` (`openBad` false at the layout's point), the stopped opening is the honest one
  at the layout's point (`zkProveH_eq_stop`).

Pieces of `DeployedCoupled`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
-- The layouts are instances of leanPCS's development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace Membership.Zk.Compose

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanPcs LeanPcs.Zk.Masked LeanPcs.Prover

variable [ZkLayout] (H : List UInt8 → Id Digest320) (π : KeccakState → Id KeccakState)

/-- **The masked commitment is its first attempt where that attempt is not refused.** -/
theorem maskedCommitH_first {n logInvRate : Nat} (hv : ZkLayout.Valid n logInvRate)
    (data : Vector K (ZkLayout.dataLen n)) (m0 : Vector K (2 ^ (n + 2))) (rest : List (Vector K (2 ^ (n + 2))))
    {c : Committed ⟨n + 2, logInvRate⟩} (hc : commitH H π ⟨n + 2, logInvRate⟩ (ZkLayout.table data m0) = some c)
    (hall : (oodPointWith (M := Id) π ⟨n + 2, logInvRate⟩ c.commitment.root).all (fun x ↦ !inK x) = true) :
    maskedCommitH (M := Id) H π logInvRate data (m0 :: rest) = some c := by
  have hmin : ¬ n + 2 < LeanPcs.Zk.minVariables := not_lt.2 hv.zk.2
  simp only [maskedCommitH, hmin, ↓reduceIte]
  rw [show (commitH H π ⟨n + 2, logInvRate⟩ (ZkLayout.table data m0) : Option _) = some c from hc]
  simp only [bind, pure, hall, ↓reduceIte]

/-- **The stopped opening is the honest one where the run is not degenerate.** -/
theorem zkProveStopH_eq_proveH [ZkLayoutFacts] {n logInvRate : Nat} (hv : ZkLayout.Valid n logInvRate)
    (c : Committed ⟨n + 2, logInvRate⟩) (p : Vector E n) (fuel : Nat) {proof : Spec.Bytes}
    (hp : ZkLayout.hides p = true)
    (hproof : proveH (M := Id) H π c (ZkLayout.point p) fuel = some proof) {folds : List E}
    (hfolds : verifyFoldsH (M := Id) H π ⟨n + 2, logInvRate⟩ c.commitment (c.claimAt (ZkLayout.point p)) proof =
      some folds)
    (hk : (folds.take Whir.initialFold).all (fun x ↦ !inK x) = true) :
    zkProveStopH (M := Id) H π c p fuel = some proof := by
  rw [← zkProveH_eq_stop H π hv c p fuel]
  simp only [maskedProveH, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [show (proveH H π c (ZkLayout.point p) fuel : Option Spec.Bytes) = some proof from hproof]
  simp only [bind, pure]
  rw [show (verifyFoldsH H π ⟨n + 2, logInvRate⟩ c.commitment (c.claimAt (ZkLayout.point p)) proof :
    Option (List E)) = some folds from hfolds]
  simp only [hk, ↓reduceIte]

/-- info: 'Membership.Zk.Compose.maskedCommitH_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms maskedCommitH_first

/-- info: 'Membership.Zk.Compose.zkProveStopH_eq_proveH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms zkProveStopH_eq_proveH

end Membership.Zk.Compose

end
