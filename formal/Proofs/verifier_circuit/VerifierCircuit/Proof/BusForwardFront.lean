module

public import VerifierCircuit.Proof.BusForwardBytecode

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

theorem indexMle_forward {s : Builder} (t : Transcript) {pt : List Val} {xs : List E} (hp : ListBound pt s)
    (vp : NamedValue s (fun w => List.map (eval w)) pt xs) :
    Forward s t (liftM (indexMle pt)) (pure (LeanVM.Protocol.Verifier.indexMle xs)) ValBound (fun w a y => eval w a=y)
                                                                                                            :=
  Forward.lift _ _ (fun hs => indexMle_replay hs _ hp) (fun w base hw => (indexMle_reads w base pt).imp
    fun _ h => h.trans (congrArg _ (vp w hw)))

end VerifierCircuit.Proof
