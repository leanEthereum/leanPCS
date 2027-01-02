module

public import VerifierCircuit.Proof.BusRowSizes

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout tables)

theorem BusBound.grow {bus : BusResult} {s b : Builder} (h : BusBound bus s) (sb : s.values.size≤b.values.size) :
    BusBound bus b :=
  ⟨fun c hc => ⟨listBound_grow (h.claims c hc).1 sb,valBound_grow (h.claims c hc).2 sb⟩,
    listBound_grow h.bytecodePoint sb,valBound_grow h.bytecodeValue sb,listBound_grow h.point sb,
    fun r hr f hf q hq => valBound_grow (h.forms r hr f hf q hq) sb,listBound_grow h.totals sb⟩

theorem RowsBound.grow {rows : List TableEvaluations} {s b : Builder} (h : RowsBound rows s)
    (sb : s.values.size≤b.values.size) :
    RowsBound rows b := fun r hr => ⟨listBound_grow (h r hr).1 sb,listBound_grow (h r hr).2 sb⟩

end VerifierCircuit.Proof
