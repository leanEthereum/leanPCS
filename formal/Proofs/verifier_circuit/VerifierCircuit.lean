module

public import VerifierCircuit.Statement
public import VerifierCircuit.Count.Library
public import VerifierCircuit.Count.Bus
public import VerifierCircuit.Count.Keccak
public import VerifierCircuit.Count.Merkle
public import VerifierCircuit.Count.Placements
public import VerifierCircuit.Count.Stacking
public import VerifierCircuit.Count.Walk
public import VerifierCircuit.Count.WellFormed
public import VerifierCircuit.Count.Whir
public import VerifierCircuit.Count.ZeroPins
public import VerifierCircuit.Count.ZeroPinsBits
public import VerifierCircuit.Count.ZeroPinsFront
public import VerifierCircuit.Count.ZeroPinsOneHot
public import VerifierCircuit.Count.ZeroPinsRecorded
public import VerifierCircuit.Count.ZeroPinsSizes
public import VerifierCircuit.Count.ZeroPinsSteps
public import VerifierCircuit.Count.ZeroPinsWhir
public import VerifierCircuit.Proof.ComposeUClosed
public import VerifierCircuit.Proof.ComposeUGenerator
public import VerifierCircuit.Proof.ComposeUGuards
public import VerifierCircuit.Proof.FinishComputedTranscript
public import VerifierCircuit.Proof.FinishReplayPrimitives
public import VerifierCircuit.Proof.LeafSelectedChecked
public import VerifierCircuit.Proof.LeafSelectedDependencies
public import VerifierCircuit.Proof.LeafSelectedReplay
public import VerifierCircuit.Proof.MerkleAbsorb
public import VerifierCircuit.Proof.SerializeRow
public import VerifierCircuit.Proof.SizesURowCountReplay
public import VerifierCircuit.Proof.WhirLevelUNatural
public import VerifierCircuit.Proof.WhirLevelUNaturalWeights
public import VerifierCircuit.Proof.WhirQueriesUForward

/-!
# The verifier circuit

`VerifierCircuit.Statement.CircuitCorrect` states that the circuit of the stock verifier is correct at each capacity
that `Statement.Admitted` accepts. `VerifierCircuit.Proof.circuitCorrectU` proves it.
-/
