module

public import LeanPCS.Security.Middle.Honest
public meta import Stock.Transport
import Security.LeanVmCompleteness
import LeanVM.Arithmetization.Completeness.Skeletons

/-! # Stock games and prover on the chain’s Lean representations -/

@[expose] public section
stock_check_model LeanVM.KnowledgeSoundness LeanVM.Completeness
stock_transport LeanVM.KnowledgeSoundness LeanVM.Completeness LeanVM.Arithmetization.tableOpcode
end
