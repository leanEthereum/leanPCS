module

public import VerifierCircuit.Proof.ComposeUVerifier

/-! # The witness generator of a capacity

The generator `Universal.build` at the range of the capacity replays each accepted proof within the capacity. It
returns the circuit of `Statement.circuit` and a witness that satisfies it (`buildReplays`).
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof.ComposeU

open Spec.VerifierCircuit
open LeanPCS.Spec.LeanIsa (bytecodeWords)

/-- The generator returns the circuit of the capacity and a satisfying witness for each accepted proof within the
capacity. -/
theorem buildReplays
    (facts : ∀ p cap, Statement.Admitted p cap → ∀ r l, Universal.Range.ofCapacity (bytecodeWords p) cap = some r →
      r.layout (bytecodeWords p) = some l → ∃ entry, WalkFacts p cap r l entry)
    (p : Spec.LeanIsa.LeanIsaProgram) (cap : Security.Middle.Capacity) (admitted : Statement.Admitted p cap) :
    ∃ c e, Statement.circuit (bytecodeWords p) cap = some (c, e) ∧
      ∀ i u, Security.Middle.acceptsU p i u = true → Security.Middle.fits p cap u = true →
        ∃ w, (do Universal.build (bytecodeWords p) (← Universal.Range.ofCapacity (bytecodeWords p) cap) i u) =
            some (c, w) ∧
          Statement.satisfied p c i w := by
  obtain ⟨r,l,hc,hr⟩ := capacityRange_of_admitted admitted.1 admitted.2
  obtain ⟨entry,walk⟩ := facts p cap admitted r l hc hr
  obtain ⟨f,hf⟩ := walk.existsRun
  obtain ⟨o,ho⟩ := walk.empty hf
  refine ⟨o.builder.finishWithWires.circuit,encodedU f o,
    by rw [Statement.circuit,hc]; exact circuit_of_trace hr (trace_of_phases hf ho),?_⟩
  intro i u accept fit
  obtain ⟨ff,oo,trace,finish,same,satisfied,-⟩ := honest_replay hc hr walk hf ho accept fit
  refine ⟨oo.builder.finishWithWires.witness,?_,satisfied⟩
  simp [hc,Universal.build,run_eq,hr,trace,finish,same.finished.1]

end VerifierCircuit.Proof.ComposeU
