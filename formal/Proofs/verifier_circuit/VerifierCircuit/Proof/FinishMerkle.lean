module

public import VerifierCircuit.Proof.FinishAlgebra
public import LeanPCS.Spec.VerifierCircuit.Merkle
import Batteries.Control.Lemmas

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit Spec.Field

theorem Mirrors.vectorEq {α β γ : Type} {n : Nat} {R : α → β → Prop} {xs : Vector α n} {ys : Vector β n}
    (pairs : List.Forall₂ R xs.toList ys.toList) {f : α → Build γ} {g : β → Build γ}
    (step : ∀ a b, R a b → Mirrors (f a) (g b) Eq) : Mirrors (xs.mapM f) (ys.mapM g) Eq := by
  constructor; intro s t a u h run
  obtain ⟨b,v,hr,top,rel⟩ := (Mirrors.vector step pairs).run h run
  exact ⟨b,v,hr,top,Vector.toList_inj.mp (by simpa only [List.forall₂_eq_eq_eq] using rel)⟩

theorem hintedDigest_topology (x y : Spec.Keccak.Digest256) :
    Mirrors (x.mapM Word.free) (y.mapM Word.free) Eq := by
  apply Mirrors.vectorEq (R := fun _ _ => True)
  · apply List.forall₂_iff_get.mpr; exact ⟨by simp,by simp⟩
  · intro _ _ _; apply free_topology

theorem merkleHash_topology (ws : List Word) : FixedBuild (Merkle.hash ws) := by
  simp only [Merkle.hash, Std.Legacy.Range.forIn_eq_forIn_range']
  apply Mirrors.bindEq
  · apply Mirrors.forInEq; intro i state
    apply Mirrors.bindEq
    · apply Mirrors.vectorEq (R := Eq) (by rw [List.forall₂_eq_eq_eq])
      rintro j _ rfl
      split <;> first | exact .pure rfl | apply constant_topology
    · intro input
      cases state with
      | none => exact (keccak_topology _).bindEq (fun _ => .pure rfl)
      | some state =>
        repeat with_reducible first
          | with_reducible apply keccak_topology | with_reducible apply limbs_topology
          | with_reducible apply add_topology
          | exact Mirrors.pure rfl | apply Mirrors.forInEq | apply Mirrors.bindEq | intro x | split
  · intro state; cases state with
    | none => constructor; intro _ _ _ _ _ run; simp [Option.failure_eq_none] at run
    | some _ => exact .pure rfl

end VerifierCircuit.Proof
