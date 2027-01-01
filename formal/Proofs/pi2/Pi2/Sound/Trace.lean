module

public import Security.Recursion

/-!
# The traced frame check: what it reads and the block's verdict

A traced frame check returns, besides the verdict, what it reads from the permutation (`Reads`): π2's verifier's
reduction and the openings' verdicts. `blockOk` is the block's verdict on the openings and their verdicts.
`TraceOutcome` is a traced experiment's outcome: the setups, the frame, the calls and what the check read.
-/

@[expose] public section

open Security

namespace Pi2.Sound

open Spec LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization
open Security.Recursion

/-- **What the frame check reads from the permutation**: π2's verifier's reduction (none where it rejects), and,
where the contract's statement is the frame's, the openings' verdicts. -/
structure Reads where
  reduced : Option Spec.Pi2.Reduced
  verdicts : Option (List Bool)

/-- **The block's verdict** (`Spec.Frame.blockProvesWith` at Keccak-f[1600]) on the openings and their verdicts. -/
def blockOk (statement : Bytes) (openings : List (Bytes × Bytes)) (verdicts : List Bool) : Bool :=
  decide (1 ≤ (openings.map Prod.fst).length) &&
    decide ((openings.map Prod.fst).length ≤ Spec.Frame.maxPcsClaimsPerStatement) &&
    (openings.map Prod.fst).all Spec.Frame.wellFormed && verdicts.all id &&
    Spec.Frame.pcsStatement (openings.map Prod.fst) == statement

/-- **A traced outcome**: the setups, the frame, the calls of the setups and the adversary, what the check read. -/
structure TraceOutcome where
  setup : Option Setup
  attempt : Security.Frame.Attempt
  log : Rpm.Log
  reads : Option Reads

/-- The frame's declared claims. -/
def TraceOutcome.declared (o : TraceOutcome) : List Bytes := o.attempt.openings.map Prod.fst

/-- π2's verifier's reduction, where it was run and accepted. -/
def TraceOutcome.reduced (o : TraceOutcome) : Option Spec.Pi2.Reduced := o.reads.bind (·.reduced)

end Pi2.Sound

end
