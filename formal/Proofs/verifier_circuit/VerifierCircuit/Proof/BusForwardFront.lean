module

public import VerifierCircuit.Proof.BusForwardBytecode

open LeanPCS

@[expose] public section
namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit Spec.Verifier.Compile

theorem indexMle_forward {s : Builder} (t : Transcript) {pt : List Val} {xs : List E} (hp : ListBound pt s)
    (vp : NamedValue s (fun w => List.map (eval w)) pt xs) :
    Forward s t (liftM (indexMle pt)) (pure (Spec.Verifier.indexMle xs)) ValBound (fun w a y => eval w a=y) :=
  Forward.lift _ _ (fun hs => indexMle_replay hs _ hp) (fun w base hw => (indexMle_reads w base pt).imp
    fun _ h => h.trans (congrArg _ (vp w hw)))

end VerifierCircuit.Proof
