module

public import VerifierCircuit.Proof.ComposeUVerifier
public import VerifierCircuit.Proof.AsmUWalkFacts
public import VerifierCircuit.Proof.FinishWhirUFinalRecorded
public import VerifierCircuit.Proof.FinishWhirUHeightProductsRecorded
public import VerifierCircuit.Proof.FinishWhirUHeightsRecorded

/-! # The circuit of each admitted capacity is correct

`ComposeU.circuitCorrect` with the walk facts of the assembly (`walkFacts_of_pending`) and the records of the unit
selectors, the heights and the rows of the recordings (`pendingRecordsU`).
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

/-- The records of the unit selectors, the heights and the rows of the recordings. -/
theorem pendingRecordsU : PendingRecords :=
  ⟨recordedU_unitCells, recordedU_heightProducts, recordedU_rowAddresses⟩

/-- The circuit of each admitted capacity implements stock verifier acceptance and replay within the capacity. -/
theorem circuitCorrectU : Statement.CircuitCorrect :=
  ComposeU.circuitCorrect (walkFacts_of_pending pendingRecordsU)

end VerifierCircuit.Proof

end
