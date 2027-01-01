module

public import VerifierCircuit.Proof.WalkForwardOn
public import VerifierCircuit.Proof.WalkForwardAssert

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

theorem sumcheckSized_forward {s : Builder} (t : Transcript) (count : Nat) {c : Val} {x : E}
    (hc : ValBound c s) (ec : NamedValue s eval c x) (os : List (Option Val)) (es : List (Option E))
    (bounds : ∀ o ∈ os, ∀ r ∈ o, ValBound r s) (names : NamedValue s (fun w => List.map (Option.map (eval w))) os es) :
    Forward s t (sumcheck c count os) (LeanVM.Protocol.Verifier.sumcheck x count es)
      (fun (pt,y) b => ListBound pt b ∧ ValBound y b ∧ pt.length=os.length)
      (fun w (pt,y) z => (pt.map (eval w),eval w y)=z) :=
  (sumcheck_forward t count hc ec os es bounds names).strengthen (fun (_pt,_y) _ _ re h =>
      ⟨h.1,h.2,sumcheck_length c count os re⟩)

theorem plainSumcheck_forward {s : Builder} (t : Transcript) (count n : Nat) {a : Val} {x : E}
    (ha : ValBound a s) (va : NamedValue s eval a x) :
    Forward s t (sumcheck a count (List.replicate n none)) (LeanVM.Protocol.Verifier.sumcheck x count (List.replicate n
                                                                                                        none))
      (fun (pt,y) b => ListBound pt b ∧ ValBound y b ∧ pt.length=n)
      (fun w (pt,y) z => (pt.map (eval w),eval w y)=z) := by
  simpa only [List.length_replicate] using sumcheckSized_forward t count ha va (List.replicate n none) (List.replicate n
      none)
    (by simp) (by intro _ _; simp)

end VerifierCircuit.Proof
