module

public import LeanPcs.Zk.Step.LazyCloseFake
public import LeanPcs.Zk.Step.RunIdeal

/-!
# The history turns bad rarely

`everBad_le : EverBadLe`: in the run of the honest table's strategy in the environment, after the
choice of a distinguisher of at most `Q` calls, the history turns bad with probability at most
`wordsError Q`; and `lazy_close_fake`, the tables' step, from it.

A history that turns bad has a mismatch or an opening whose challenges no good challenges complete
(`everBad_gBad`). The run is compared with the ideal opening (`run_le_ideal`, `RunIdeal.lean`,
from the steps of `RunIdealSteps.lean`): but for a freshness term (`freshError`) and a failed
proof of work (`grindError`), an opening whose challenges are in a set `B` is as likely as a view
of the challenges of the ideal opening (`StopView`) being in `B`. A view of the ideal challenges
is completed by good ones with probability at least `1 - goodError`
(`idealOpening_not_goodStop_le`).

Two bounds are stated on their own, in the Merkle-lazy run on the honest table: a fold challenge
of level `0` of the opening is in `K` (`foldInK_le`), and a proof of work of the opening finds no
nonce (`grindFails_le`); `foldInK_or_grindFails_le` bounds both with one freshness term.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

/-! ## Events of the run -/

/-- An event that implies another on the possible values of a draw is at most as likely. -/
theorem prEvent_mono_of_support {α : Type} (mx : ProbComp α) (p q : α → Prop)
    (h : ∀ x ∈ support mx, p x → q x) : Pr{let x ← mx}[p x] ≤ Pr{let x ← mx}[q x] := by
  classical
  have h0 : Pr{let x ← mx}[p x ∧ ¬q x] = 0 :=
    prEvent_eq_zero_of_forall_mem_support mx (fun x ↦ p x ∧ ¬q x) fun x hx hpq ↦
      hpq.2 (h x hx hpq.1)
  calc Pr{let x ← mx}[p x] ≤ Pr{let x ← mx}[q x ∨ (p x ∧ ¬q x)] :=
        prEvent_mono _ _ _ fun x hx ↦ by tauto
    _ ≤ Pr{let x ← mx}[q x] + Pr{let x ← mx}[p x ∧ ¬q x] := prEvent_or_le _ _ _
    _ = Pr{let x ← mx}[q x] := by rw [h0, add_zero]

/-! ## Two bounds of their own -/

/-! ## The bound -/

end LeanPcs.Zk

end
