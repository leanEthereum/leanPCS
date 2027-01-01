module

public import VerifierCircuit.Proof.BusForwardGkrStep
import LeanVM.Protocol.Verifier.EqKernel

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

private theorem kernel {s : Builder} (t : Transcript) {pt : List Val} {xs : List E} (hp : ListBound pt s)
    (vp : NamedValue s (fun w => List.map (eval w)) pt xs) :
    Forward s t (liftM (eqKernel pt)) (pure (LeanVM.Protocol.Verifier.eqKernel xs)) ListBound (fun w a y => a.map (eval
                                                                                                                    w)=y) :=
  Forward.lift _ _ (fun hs => eqKernel_replay hs _ hp) (fun w base hw => (eqKernel_reads w base pt).imp
    fun _ h => h.trans (congrArg _ (vp w hw)))

theorem dot_forward {s : Builder} (t : Transcript) {a b : List Val} {x y : List E}
    (ha : ListBound a s) (hb : ListBound b s) (len : a.length=b.length)
    (ea : NamedValue s (fun w => List.map (eval w)) a x) (eb : NamedValue s (fun w => List.map (eval w)) b y) :
    Forward s t (liftM (dot a b)) (pure (LeanVM.Protocol.Verifier.dot x y)) ValBound (fun w a y => eval w a=y) :=
  Forward.lift _ _ (fun hs => dot_replay hs _ _ ha hb len) (fun w base hw => (dot_reads w base a b).imp fun _ h =>
    h.trans (congrArg₂ _ (ea w hw) (eb w hw)))

theorem mul_forward {s : Builder} (t : Transcript) {a b : Val} {x y : E} (ha : ValBound a s) (hb : ValBound b s)
    (ea : NamedValue s eval a x) (eb : NamedValue s eval b y) :
    Forward s t (liftM (a.mul b)) (pure (x*y)) ValBound (fun w a y => eval w a=y) :=
  Forward.lift _ _ (fun hs => mul_replay hs _ _ ha hb) (fun w base hw => (mul_reads w base.oneExt base.zeroExt a b).imp
    fun _ h => h.trans (congrArg₂ (·*·) (ea w hw) (eb w hw)))

end VerifierCircuit.Proof
