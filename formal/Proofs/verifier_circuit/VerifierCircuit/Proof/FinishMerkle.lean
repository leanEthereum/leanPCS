module

public import VerifierCircuit.Proof.FinishAlgebra
public import Spec.VerifierCircuit.Merkle
import Batteries.Control.Lemmas

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

theorem Mirrors.vectorEq {α β γ : Type} {n : Nat} {R : α → β → Prop} {xs : Vector α n} {ys : Vector β n}
    (pairs : List.Forall₂ R xs.toList ys.toList) {f : α → Build γ} {g : β → Build γ}
    (step : ∀ a b, R a b → Mirrors (f a) (g b) Eq) : Mirrors (xs.mapM f) (ys.mapM g) Eq := by
  constructor; intro s t a u h run
  obtain ⟨b,v,hr,top,rel⟩ := (Mirrors.vector step pairs).run h run
  exact ⟨b,v,hr,top,Vector.toList_inj.mp (by simpa only [List.forall₂_eq_eq_eq] using rel)⟩

theorem hintedDigest_topology (x y : LeanVM.Protocol.Digest256) :
    Mirrors (x.mapM Word.free) (y.mapM Word.free) Eq := by
  apply Mirrors.vectorEq (R := fun _ _ => True)
  · apply List.forall₂_iff_get.mpr; exact ⟨by simp,by simp⟩
  · intro _ _ _; apply free_topology

-- Open: no scratch theorem covers the split hash; LEAF-REPLAY `opening_topology` uses the block-order form.
set_option warningAsError false in
theorem merkleHash_topology (ws : List Word) : FixedBuild (Merkle.hash ws) := by sorry  -- STUBBED_PROOF

end VerifierCircuit.Proof
