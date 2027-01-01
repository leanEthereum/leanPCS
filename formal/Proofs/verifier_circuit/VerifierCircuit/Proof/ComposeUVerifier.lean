module

public import VerifierCircuit.Proof.ComposeUCorrect
public import VerifierCircuit.Proof.SizesUAnnouncedFactsRange

/-! # The circuit of each admitted capacity is correct

`circuitCorrect` proves `Statement.CircuitCorrect` from the facts of the walk of the range of each admitted capacity
(`WalkFacts`). An admitted capacity has a range with a layout (`capacityRange_of_admitted`).
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof.ComposeU

open Spec.VerifierCircuit
open LeanPCS.Spec.LeanIsa (bytecodeWords)

/-- The circuit of each admitted capacity implements stock verifier acceptance and replay within the capacity. -/
theorem circuitCorrect
    (facts : ∀ p cap, Statement.Admitted p cap → ∀ r l, Universal.Range.ofCapacity (bytecodeWords p) cap = some r →
      r.layout (bytecodeWords p) = some l → ∃ entry, WalkFacts p cap r l entry) :
    Statement.CircuitCorrect := by
  intro p cap admitted
  obtain ⟨r,l,hc,hr⟩ := capacityRange_of_admitted admitted.1 admitted.2
  obtain ⟨entry,walk⟩ := facts p cap admitted r l hc hr
  obtain ⟨c,e,built,correct⟩ := circuitCorrect_at hc hr walk
  exact ⟨c,e,by rw [Statement.circuit,hc]; exact built,correct⟩

end VerifierCircuit.Proof.ComposeU
