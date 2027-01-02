module

public import VerifierCircuit.Proof.KeccakTranspose
import LeanVM.ToMathlib.Finset
import LeanVM.Protocol.Whir.Complete.Tables
import Mathlib.Tactic.Ring
public import VerifierCircuit.Proof.KeccakRows

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Finset Transpose
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Whir.Complete (sumE_eq)

theorem range_getD {α : Type} (f : Nat → α) (n i : Nat) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  have bound : i < (List.range n).length := by simpa using hi
  simp [List.getD,List.getElem?_eq_getElem bound]

def columnSum (v : Nat → E) (x : Nat) := ∑ y ∈ range 5, v (x+5*y)

private theorem group_lanes (v : Nat → E) :
    ∑ l ∈ range 25, v l = ∑ x ∈ range 5, ∑ y ∈ range 5, v (x+5*y) := by
  rw [← show 5*5=25 from rfl,Finset.sum_range_mul',Finset.sum_comm]

private theorem gather_columns (a f : Nat → E) :
    ∑ l ∈ range 25, a l * f (l%5) = ∑ x ∈ range 5, columnSum a x * f x := by
  rw [group_lanes]
  refine sum_congr rfl fun x hx => ?_
  simp only [columnSum,Finset.sum_mul]
  apply sum_congr rfl
  intro y _
  rw [show (x+5*y)%5=x by have := mem_range.mp hx; omega]

private theorem rotate_columns (a b : Nat → E) (d e : Nat) (inv : (d+e)%5=0) :
    ∑ l ∈ range 25, a l * columnSum b ((l%5+d)%5) =
      ∑ l ∈ range 25, columnSum a ((l%5+e)%5) * b l := by
  rw [gather_columns a (fun x => columnSum b ((x+d)%5))]
  conv_rhs => arg 2; ext l; rw [mul_comm]
  rw [gather_columns b (fun x => columnSum a ((x+e)%5))]
  apply Finset.sum_nbij' (fun x => (x+d)%5) (fun x => (x+e)%5)
  · intro _ _; exact mem_range.mpr (Nat.mod_lt _ (by decide))
  · intro _ _; exact mem_range.mpr (Nat.mod_lt _ (by decide))
  · intro x hx
    simp only [mem_range] at hx
    omega
  · intro x hx
    simp only [mem_range] at hx
    omega
  · intro x hx
    simp only [mem_range] at hx
    rw [show ((x+d)%5+e)%5=x by omega,mul_comm]

def rotatedLane (ls zs : List E) (l z : Nat) : E :=
  ls.getD (keccakPi l) 0 * zs.getD ((z+keccakRho[l]!)%64) 0

def separableWeights (ls zs : List E) : List E :=
  (List.range 1600).map fun j => ls.getD (j/64) 0 * zs.getD (j%64) 0

theorem transpose_separable (ls zs : List E) {l z : Nat} (hl : l < 25) (hz : z < 64) :
    (LeanVM.Protocol.Verifier.keccakLinearTranspose (separableWeights ls zs)).getD (64*l+z) 0 =
      rotatedLane ls zs l z + columnSum (fun j => rotatedLane ls zs j z) ((l%5+1)%5) +
        columnSum (fun j => rotatedLane ls zs j ((z+1)%64)) ((l%5+4)%5) := by
  have atLane (i k : Nat) (hi : i<25) (hk : k<64) : gOf (separableWeights ls zs) (64*i+k) = rotatedLane ls zs i k := by
    have pi : keccakPi i < 25 := by unfold keccakPi; omega
    have rho : keccakRho[i]! = keccakRho.getD i 0 := by
      have ix : i < keccakRho.length := by exact hi
      simp [getElem!_pos keccakRho i ix,List.getD,List.getElem?_eq_getElem ix]
    simp only [gOf,rhoPiDst,separableWeights,rotatedLane,show (64*i+k)/64=i by omega,
      show (64*i+k)%64=k by omega,rho]
    rw [range_getD _ _ _ _ (by omega)]
    congr 2 <;> omega
  rw [keccakLinearTranspose_getD _ (by omega)]
  simp only [thetaT,show (64*l+z)/64=l by omega,show (64*l+z)%64=z by omega,atLane l z hl hz]
  have cols (x k : Nat) (hx : x<5) (hk : k<64) : colL (gOf (separableWeights ls zs)) x k =
      columnSum (fun i => rotatedLane ls zs i k) x := by
    apply sum_congr rfl
    intro y hy
    exact atLane _ k (by have := mem_range.mp hy; omega) hk
  rw [cols _ _ (by omega) hz,cols _ _ (by omega) (by omega)]

private theorem shift_col (scale : List E) (x : Nat) (hx : x<5) : (shiftCols scale).getD x 0 = columnSum
    (scale.getD · 0) x := by
  rw [shiftCols,range_getD _ _ _ _ hx,sumE_eq,← sum_range_list]
  rfl

theorem flat_sum {α β : Type} (xs : List α) (f : α → List β) (g : β → E) :
    ((xs.flatMap f).map g).sum = (xs.map (fun i => ((f i).map g).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem shiftedRow_at (ls zs scale : List E) {z : Nat} (hz : z < 64) :
    (rowValuesShifted (positionShifts ls scale) zs).getD z 0 =
    ∑ l ∈ range 25, ((scale.getD l 0 + columnSum (scale.getD · 0) ((l+4)%5)) * rotatedLane ls zs l z +
      columnSum (scale.getD · 0) ((l+1)%5) * rotatedLane ls zs l ((z+1)%64)) := by
  rw [rowValuesShifted,range_getD _ _ _ _ hz,sumE_eq,positionShifts,flat_sum,← sum_range_list]
  apply sum_congr rfl
  intro l _
  simp only [shiftPair,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,rotatedLane,
    shift_col _ _ (Nat.mod_lt _ (by decide))]
  have e : (z+(keccakRho[l]!+1))%64 = ((z+1)%64+keccakRho[l]!)%64 := by omega
  rw [e]
  ring

/-- The shift list is the weighted row of the stock dense transpose. -/
theorem shiftedRow_transpose (ls zs scale : List E) {z : Nat} (hz : z<64) :
    (rowValuesShifted (positionShifts ls scale) zs).getD z 0 =
      ∑ l ∈ range 25, scale.getD l 0 * (LeanVM.Protocol.Verifier.keccakLinearTranspose (separableWeights ls zs)).getD
      (64*l+z) 0 := by
  rw [shiftedRow_at _ _ _ hz]
  have right := sum_congr (s₁ := range 25) (s₂ := range 25) rfl (fun l hl =>
    congrArg (scale.getD l 0 * ·) (transpose_separable ls zs (mem_range.mp hl) hz))
  rw [right]
  simp only [mul_add,add_mul,Finset.sum_add_distrib]
  have plus := rotate_columns (scale.getD · 0) (fun l => rotatedLane ls zs l z) 1 4 (by decide)
  have minus := rotate_columns (scale.getD · 0) (fun l => rotatedLane ls zs l ((z+1)%64)) 4 1 (by decide)
  simp only [show ∀ l : Nat, (l%5+4)%5 = (l+4)%5 by omega,show ∀ l : Nat, (l%5+1)%5 = (l+1)%5 by omega] at plus minus ⊢
  rw [plus,minus]

end VerifierCircuit.Proof
