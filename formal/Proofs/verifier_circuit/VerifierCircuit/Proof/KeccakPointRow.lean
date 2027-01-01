module

public import VerifierCircuit.Proof.KeccakPoint
import LeanVM.Protocol.Whir.Complete.Tables
import LeanVM.Protocol.Verifier.EqKernel
import Mathlib.Tactic.Ring

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Finset LeanPcs.Protocol.Whir.Complete

private theorem range_value {α : Type} (n i : Nat) (hi : i < n) (f : Nat → α) (d : α) :
    ((List.range n).map f).getD i d = f i := by
  have bound : i < (List.range n).length := by simpa using hi
  simp [List.getD,List.getElem?_eq_getElem bound]

private theorem weighted_shifts (terms : List (E × Nat)) (a b : List E) (len : a.length = b.length) :
    shiftedRowAt terms a b = ∑ j ∈ range (2^a.length), (LeanVM.Protocol.Verifier.eqKernel a).getD j 0 *
      ((terms.map (fun (c,s) => c * (LeanVM.Protocol.Verifier.eqKernel b).getD ((j+s)%2^b.length) 0)).sum) := by
  induction terms with
  | nil => simp [shiftedRowAt,sumE_eq]
  | cons term ts ih =>
    rcases term with ⟨c,s⟩
    simp only [shiftedRowAt,sumE_eq,List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib] at ih ⊢
    rw [ih]
    rw [shiftedProducts_eqKernel a b len s]
    rw [Finset.mul_sum]
    apply congrArg (fun x : E => x + _)
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- The compressed at-point evaluator contracts exactly the same 64 slice weights as row evaluation. -/
theorem shiftedRowAt_dot (terms : List (E × Nat)) (a b : List E) (la : a.length = 6) (lb : b.length = 6) :
    shiftedRowAt terms a b = LeanVM.Protocol.Verifier.dot (LeanVM.Protocol.Verifier.eqKernel a)
      (rowValuesShifted terms (LeanVM.Protocol.Verifier.eqKernel b)) := by
  have len : (LeanVM.Protocol.Verifier.eqKernel a).length = 64 := by rw [LeanVM.Protocol.Verifier.eqKernel_length,la];
                                                                      rfl
  rw [weighted_shifts terms a b (la.trans lb.symm),la,lb,show 2^6 = 64 from rfl,
      dot_eq_sum _ _ (by simp [len,rowValuesShifted]),len]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [rowValuesShifted,range_value _ _ (mem_range.mp hj),sumE_eq]

theorem transposedPoint_dot (w : Word → UInt64) (h : BaseWords w) (lanes pt zs localPt scale zEq : List Val)
    (lo : (localPt.take 6).length = 6) (lp : pt.length = 6)
    (weights : zs.map (eval w) = LeanVM.Protocol.Verifier.eqKernel (pt.map (eval w)))
    (localWeights : zEq.map (eval w) = LeanVM.Protocol.Verifier.eqKernel ((localPt.take 6).map (eval w))) :
    Reads w ((Weights.transposed lanes pt zs).atPoint localPt scale zEq) (fun y => eval w y =
      LeanVM.Protocol.Verifier.dot (zEq.map (eval w))
        (rowValuesShifted (positionShifts (lanes.map (eval w)) (scale.map (eval w))) (zs.map (eval w)))) := by
  simpa only [weights,localWeights,shiftedRowAt_dot _ _ _ ((List.length_map ..).trans lo)
      ((List.length_map ..).trans lp)]
    using transposedPoint_reads w h lanes pt zs localPt scale zEq

theorem densePoint_dot (w : Word → UInt64) (h : BaseWords w) (weights localPt scale zEq : List Val) :
    Reads w ((Weights.dense weights).atPoint localPt scale zEq) (fun y => eval w y =
      LeanVM.Protocol.Verifier.dot (zEq.map (eval w)) (rowValuesDense (weights.map (eval w)) (scale.map (eval w)))) :=
          by
  exact Reads.calc (fun xs => LeanVM.Protocol.Verifier.dot (zEq.map (eval w)) xs) (denseRow_stock w h weights scale)
    (fun xs => dot_reads w h zEq xs)

end VerifierCircuit.Proof
