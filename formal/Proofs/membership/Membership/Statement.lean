-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Membership.F1.Wiring
public import Spec.Membership.Circuit
public import Spec.Membership.Verifier

/-!
# What the circuit, the claims and knowledge soundness share

A leanPCS claim holding of words (`Claims.Holds`) and a statement's pinned values, F1's statement (`F0.stmtOf`): the
circuit (`Membership.F0`), the claims (`Membership.Claims`) and the soundness argument (`Membership.Soundness`), built
apart, read them from here.
-/

@[expose] public section

open LeanVM.Parameters LeanVM.Protocol.Verifier Spec.Membership

/-- **A claim holds of words**: the multilinear extension of the words at the claim's point is its value
(leanPCS's `PcsClaim.Holds` on a `Spec.Membership.Claim`). -/
def Membership.Claims.Holds {n : ℕ} (words : Vector K (2 ^ n)) (c : Claim) : Prop :=
  multilinearEval (words.toList.map ofK) c.point = c.value

/-- The statement's pinned values: its eight words, then `0`, `1`, `3`. -/
def Membership.F0.stmtOf (s : Statement) : Membership.F1.Params.Stmt K := fun k ↦ anchorValues s.words k.val

end
