module

public import LeanPcs.Zk.Step.FixedAnswer

/-!
# The tables' step

`lazy_close_fake_of`: the Merkle-lazy worlds on the honest table and on the simulator's output
`true` with probabilities within `wordsError Q` (`LazyCloseFake`), from the bound on the bad
histories (`EverBadLe`), which `Step/EverBad.lean` proves.

Each world is the distinguisher's choice, then the masks, the game's strategy in the environment
and the end (`lazyWorld_eq_strategyWorld`). The strategies of the two tables, cut at the first bad
history, are fixed-answer equivalent (`gameStrategy_fixedAnswerEquiv`), so the two worlds are
within the probability that the history of the run turns bad
(`Common.Interactive.adaptive_equiv_untilBad`), which is the same on the two tables
(`prEvent_turnsBad_eq`). The step follows from a bound on that probability (`EverBadLe`,
`lazy_close_fake_of`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier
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
