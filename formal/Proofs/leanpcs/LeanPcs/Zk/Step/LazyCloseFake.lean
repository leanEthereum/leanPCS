module

public import LeanPcs.Zk.Step.FixedAnswer

/-!
# An event after a bounded tail

`prEvent_bind_le_add_of_tail`: the tables' step (`lazy_close_fake_of`, `LeanPcs.Zk.Masked.Step.LazyCloseFake`)
reads an event after a computation whose every tail is within a bound.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol LeanVM.Protocol
  LeanVM.Protocol.KeccakHash
  LeanPcs.Field LeanPcs.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

/-- Two computations after a common draw are within `ε`, if after each value of the draw they
are within an event of a third whose probability after the draw is at most `ε`. -/
theorem prEvent_bind_le_add_of_tail {γ σ : Type} {mx : ProbComp γ} {f g : γ → ProbComp (Bool × σ)}
    {k : γ → ProbComp Prop} {ε : ℝ≥0∞}
    (h : ∀ c, Pr{let x ← f c}[x.1 = true] ≤ Pr{let x ← g c}[x.1 = true] + Pr{let b ← k c}[b])
    (hb : Pr{let b ← mx >>= k}[b] ≤ ε) :
    Pr{let x ← mx >>= f}[x.1 = true] ≤ Pr{let x ← mx >>= g}[x.1 = true] + ε := by
  have h' := prEvent_bind_le_add_of_forall_le mx f g k (fun x ↦ x.1 = true) (fun x ↦ x.1 = true)
    (fun b ↦ b) (by simpa only [id_map'] using h)
  simp only [id_map'] at h'
  exact h'.trans (add_le_add le_rfl hb)

end LeanPcs.Zk

end
