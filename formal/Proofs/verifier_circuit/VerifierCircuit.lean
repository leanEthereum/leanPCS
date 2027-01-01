module

public import VerifierCircuit.Statement
public import VerifierCircuit.Proof.ComposeUClosed
public import VerifierCircuit.Proof.ComposeUGenerator
public import VerifierCircuit.Proof.ComposeUGuards
public import VerifierCircuit.Proof.FinishComputedTranscript
public import VerifierCircuit.Proof.FinishReplayPrimitives
public import VerifierCircuit.Proof.SerializeRow
public import VerifierCircuit.Proof.SizesURowCountReplay
public import VerifierCircuit.Proof.WhirQueriesUForward

/-!
# The verifier circuit

`VerifierCircuit.Statement.CircuitCorrect` states that the circuit of the stock verifier is correct at each capacity
that `Statement.Admitted` accepts. `VerifierCircuit.Proof.circuitCorrectU` proves it.
-/
