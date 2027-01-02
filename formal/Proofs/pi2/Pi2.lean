module

public import Pi2.Bytes
public import Pi2.Piop
public import Pi2.Circuit
public import Pi2.Contract.Entry
public import Pi2.Contract.Block
public import Pi2.Contract
public import Pi2.Sound
public import Pi2.Complete

/-!
# Pi2

π2v12's proofs, both folds. `Pi2.Piop`: the PIOP's soundness at the polynomial level. `Pi2.Circuit`: what a witness
satisfying the compiled circuit computes. `Pi2.Sound`: π2's soundness in the recursion. `Pi2.Contract`: π2's verifier
replayed against a contract's recorded graph. `Pi2.Complete`: π2's honest prover's facts, for the recursion's
completeness.
-/
