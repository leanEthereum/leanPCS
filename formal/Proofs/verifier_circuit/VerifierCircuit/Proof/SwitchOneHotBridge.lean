module

public import VerifierCircuit.Proof.SizesUBase
public import VerifierCircuit.Proof.KeccakUMask

/-! # Two readings of a one-hot

`OneHotReads` and `OneHotAt` state the bound of the value in two forms. They are the same fact. -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

theorem oneHotReads_iff_oneHotAt (w : Word → UInt64) (o : OneHot) (k : Nat) :
    OneHotReads w o k ↔ OneHotAt w o k := by
  unfold OneHotReads OneHotAt
  constructor <;> rintro ⟨low, below, values⟩ <;> exact ⟨low, by omega, values⟩

theorem forall₂_oneHotReads_iff_oneHotAt (w : Word → UInt64) (os : List OneHot) (ks : List Nat) :
    List.Forall₂ (OneHotReads w) os ks ↔ List.Forall₂ (OneHotAt w) os ks := by
  exact ⟨.imp fun _ _ => (oneHotReads_iff_oneHotAt w _ _).1, .imp fun _ _ => (oneHotReads_iff_oneHotAt w _ _).2⟩

end VerifierCircuit.Proof
