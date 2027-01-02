module

public import LeanPcs.Zk.Step.LazyCloseFake
public import LeanPcs.Zk.Step.RunIdeal

/-!
# Events of the run

`prEvent_mono_of_support`: an event that implies another on the possible values of a draw is at most as
likely. The bound on the bad histories and the tables' step from it are `LeanPcs.Zk.Masked.Step.EverBad`'s.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol LeanVM.Protocol
  LeanVM.Protocol.KeccakHash
  LeanPcs.Field LeanPcs.Protocol.Compile LeanVM.Protocol.Verifier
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

end LeanPcs.Zk

end
