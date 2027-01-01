module

public import VerifierCircuit.Proof.WalkForwardMiddle

open LeanPCS

@[expose] public section
namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit Spec.Verifier.Compile
open LeanPCS.Spec.Verifier (Layout tables tableLogFloors)
open LeanPCS.Spec.LeanIsa (LeanIsaProgram bytecodeWords)

theorem ScalarPrefix.unique {xs ys : List E} {a b c : Bytes} (x : ScalarPrefix xs a b) (y : ScalarPrefix ys a c)
    (length : xs.length=ys.length) : xs=ys ∧ b=c := by
  induction x generalizing ys c with
  | nil => cases y with
    | nil => exact ⟨rfl,rfl⟩
    | cons => simp at length
  | cons first rest ih => cases y with
    | nil => simp at length
    | cons head tail =>
      rw [first] at head
      cases head
      obtain ⟨rfl,rfl⟩ := ih tail (by simpa only [List.length_cons,Nat.succ.injEq] using length)
      exact ⟨rfl,rfl⟩

end VerifierCircuit.Proof
