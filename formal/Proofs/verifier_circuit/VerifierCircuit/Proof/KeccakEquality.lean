module

public import VerifierCircuit.Proof.KeccakCorrelation
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Range
import LeanVM.Protocol.Whir.Complete.Tables
import LeanVM.Protocol.EndToEnd.Front.LayoutStack
import LeanVM.ToMathlib.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.Whir.Complete
open Finset

def bitFactors (a b : E) : List E := [(1+a)*(1+b),(1+a)*b,a*(1+b),a*b]

private def bitWeight (xs : List E) (j : Nat) := LeanVM.Protocol.Verifier.eqEval (boolPoint xs.length j) xs

private theorem weight_even (a : E) (xs : List E) (j : Nat) :
    bitWeight (a::xs) (2*j) = (1+a)*bitWeight xs j := by
  simp only [bitWeight,List.length_cons,boolPoint_two_mul,eqEval_cons,add_zero]

private theorem weight_odd (a : E) (xs : List E) (j : Nat) :
    bitWeight (a::xs) (2*j+1) = a * bitWeight xs j := by
  simp only [bitWeight,List.length_cons,boolPoint_two_mul_add_one,eqEval_cons,CharTwo.add_self_eq_zero,zero_add]

private theorem enumerate (a b : List E) (same : a.length = b.length) (s : Nat) :
    shiftedProducts (a.zipWith bitFactors b) s =
      ∑ j ∈ range (2^a.length), bitWeight a j * bitWeight b (j+s) := by
  induction a generalizing b s with
  | nil =>
    obtain rfl : b = [] := List.length_eq_zero_iff.mp same.symm
    simp [shiftedProducts,bitWeight]
  | cons x a ih =>
    cases b with
    | nil => simp at same
    | cons y b =>
      have len : a.length = b.length := by simpa using same
      simp only [List.zipWith_cons_cons,shiftedProducts,List.length_cons,pow_succ,
        mul_comm (2^a.length) 2,sum_range_two_mul,ih b len,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rcases Nat.even_or_odd' s with ⟨k,rfl | rfl⟩
      · have h0 : 2*j + 2*k = 2*(j+k) := by omega
        have h1 : 2*j+1+2*k = 2*(j+k)+1 := by omega
        simp only [h0,h1,weight_even,weight_odd,show 2*k%2=0 by omega,show (2*k+1)%2=1 by omega,
          show (2*k)/2=k by omega,show (2*k+1)/2=k by omega]
        simp [bitFactors,List.getD]; ring
      · have h0 : 2*j+(2*k+1)=2*(j+k)+1 := by omega
        have h1 : 2*j+1+(2*k+1)=2*(j+(k+1)) := by omega
        simp only [h0,h1,weight_even,weight_odd,show (2*k+1)%2=1 by omega,show (2*k+1+1)%2=0 by omega,
          show (2*k+1)/2=k by omega,show (2*k+1+1)/2=k+1 by omega]
        simp [bitFactors,List.getD]; ring

/-- The carry expansion is the cyclic correlation of two stock equality tables, for every
point length, including zero, and every shift. -/
theorem shiftedProducts_eqKernel (a b : List E) (same : a.length = b.length) (s : Nat) :
    shiftedProducts (a.zipWith bitFactors b) s =
      ∑ j ∈ range (2^a.length), (LeanVM.Protocol.Verifier.eqKernel a).getD j 0 *
        (LeanVM.Protocol.Verifier.eqKernel b).getD ((j+s) % 2^b.length) 0 := by
  rw [enumerate a b same s]
  apply Finset.sum_congr rfl
  intro j hj
  rw [getD_eqKernel _ _ (mem_range.mp hj), getD_eqKernel _ _ (Nat.mod_lt _ (Nat.two_pow_pos _)),
    LeanVM.Protocol.EndToEnd.Front.boolPoint_mod]
  rfl

end VerifierCircuit.Proof
