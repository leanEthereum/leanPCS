module

public import LeanPcs.Sound.Verifier
public import LeanPcs.Sound.VerifierReal
public import LeanPcs.Sound.VerifierDuplex
public import LeanPcs.Sound.VerifierCost

/-!
# leanPCS's verifier, as the transfer takes it
-/

@[expose] public section

namespace LeanPcs

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Compile.Rom LeanPcs.Protocol.Verifier LeanPcs.RpmVcv
open OracleComp OracleSpec
open Common (lazyRandomPermutationOracles)

/-- **leanPCS's verifier, as the transfer to the random-oracle model takes it.** -/
def pcsVerifier : PcsVerifier verifierCallBound := ⟨pcsV, pcsV_real, pcsV_duplex, pcsV_cost⟩


end LeanPcs

end
