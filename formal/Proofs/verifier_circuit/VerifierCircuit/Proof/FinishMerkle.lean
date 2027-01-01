module

public import VerifierCircuit.Proof.MerkleAbsorb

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

private theorem mix_topology (input : Vector Word 17) (lanes : Lanes) (g : Nat) :
    FixedBuild (Merkle.mix input lanes g) := by
  simp only [Merkle.mix]
  split
  · exact .pure rfl
  · exact (add_topology _ _).bindEq fun _ => (limbs_topology _).bindEq fun _ => .pure rfl

theorem absorb_topology (prev : Option Lanes) (input : Vector Word 17) :
    FixedBuild (Merkle.absorbBlock prev input) := by
  cases prev with
  | none => exact (Mirrors.pure rfl).bindEq fun _ => keccak_topology _
  | some s =>
    exact (Mirrors.foldEq _ s fun i a => mix_topology input a i).bindEq fun _ => keccak_topology _

theorem merkleHash_topology (ws : List Word) : FixedBuild (Merkle.hash ws) := by
  rw [HashBlocks.by_round]
  unfold HashBlocks.pads HashBlocks.hashRound HashBlocks.hashResult
  apply Mirrors.bindEq (Mirrors.mapListEq _ ?_)
  · intro xs
    exact (Mirrors.forInEq _ _ fun i a => (absorb_topology a (HashBlocks.input xs i)).bindEq fun _ =>
      .pure rfl).bindEq fun _ => fixed_option _
  · intro j
    unfold HashBlocks.padWord
    split
    · exact .pure rfl
    · exact constant_topology _

end VerifierCircuit.Proof
