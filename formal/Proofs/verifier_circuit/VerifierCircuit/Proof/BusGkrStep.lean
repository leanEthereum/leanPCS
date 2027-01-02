module

public import VerifierCircuit.Proof.WalkMultilinear
public import Spec.VerifierCircuit.Bus
public import VerifierCircuit.Proof.WalkRoundAllocation

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

theorem CheckedWalk.letValue {α β γ δ : Type} {s : Builder} {t : Transcript} {f : Walk α} {g : α → Walk β}
    {v : (Word → UInt64) → α → γ} {out : (Word → UInt64) → β → δ} {b : (Word → UInt64) → γ}
    {P : α → Builder → Prop} {Q : β → Builder → Prop} (k : (Word → UInt64) → γ → VerifierProgram δ)
    (hf : CheckedWalk s t f (fun w => Pure.pure (b w)) v P)
    (hg : ∀ a u d, Allocated d → s.values.size ≤ d.values.size → Ready u d → P a d →
      CheckedWalk d u (g a) (fun w => k w (v w a)) out Q) :
    CheckedWalk s t (f >>= g) (fun w => k w (b w)) out Q := hf.bind hg

private theorem prog_pure_bind {α β : Type} (a : α) (f : α → VerifierProgram β) :
    (Pure.pure a >>= f) = f a := rfl

end VerifierCircuit.Proof
