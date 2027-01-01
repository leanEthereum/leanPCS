module

public import VerifierCircuit.Proof.WalkForwardAssert

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

theorem polyEval_forward {s : Builder} (t : Transcript) {cs : List Val} {ys : List E} {r : Val} {z : E}
    (hc : ListBound cs s) (hr : ValBound r s) (vc : NamedValue s (fun w => List.map (eval w)) cs ys)
    (vr : NamedValue s eval r z) :
    Forward s t (liftM (polyEval cs r)) (pure (LeanVM.Protocol.Verifier.polyEval ys z)) ValBound (fun w a x => eval w
                                                                                                                a=x) :=
  Forward.lift _ _ (fun hs => polyEval_replay hs _ hc _ hr) (fun w base hw =>
    (polyEval_reads w base cs r).imp fun _ h => h.trans (congrArg₂ _ (vc w hw) (vr w hw)))

end VerifierCircuit.Proof
