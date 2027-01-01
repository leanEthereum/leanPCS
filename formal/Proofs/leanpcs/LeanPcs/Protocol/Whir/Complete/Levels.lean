/-
  LeanPcs.Protocol.Whir.Complete.Levels

  The rows that the verifier reads at a WHIR level.
-/

module

public import LeanVM.Protocol.Whir.Complete.Levels
public import LeanPcs.Protocol.Compile.Prover
public import LeanPcs.Protocol.Compile.Prog

namespace LeanPcs.Protocol.Whir.Complete

open LeanVM.Parameters LeanVM.Protocol.Verifier

@[expose] public section

/-- The rows the verifier reads at level `index`. -/
def lanesOfV (index : ℕ) (row : List K) : List E :=
  if index = 0 then row.map ofK else extRow row

end
end LeanPcs.Protocol.Whir.Complete
