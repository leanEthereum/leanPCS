module

public import VerifierCircuit.Proof.KeccakLaneRows
import LeanPcs.Protocol.Keccak.Multilinear
import LeanPcs.Protocol.Whir.Complete.Tables
import LeanPcs.Protocol.Verifier.EqKernel
import LeanVM.ToMathlib.Finset
import Mathlib.Tactic.Ring
public import VerifierCircuit.Proof.KeccakPointRow

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr Finset
open LeanPcs.Protocol.Whir.Complete (dot_eq_sum sumE_eq)
open LeanPcs.Protocol.Verifier (eqKernel_length)

def weightExpansion (w : Word → UInt64) : Weights → List E
  | .dense xs => xs.map (eval w)
  | .transposed lanes _ zs =>
      Spec.Verifier.keccakLinearTranspose (separableWeights (lanes.map (eval w)) (zs.map (eval w)))

def weightShape (w : Word → UInt64) : Weights → Prop
  | .dense xs => xs.length = 1600
  | .transposed _ pt zs => pt.length = 6 ∧ zs.map (eval w) = Spec.Verifier.eqKernel (pt.map (eval w))

def laneRows (weights scale : List E) : List E :=
  (List.range 64).map fun k => ∑ l ∈ range 25, scale.getD l 0 * weights.getD (64*l+k) 0

private theorem dense_sum (w scale : List E) (k : Nat) (n : Nat) (enough : n ≤ scale.length) :
    Spec.Verifier.sumE (((scale.take n).zipIdx).map (fun (v,i) => v * w.getD (64*i+k) 0)) =
      ∑ l ∈ range n, scale.getD l 0 * w.getD (64*l+k) 0 := by
  have len : (scale.take n).length = n := by simp [Nat.min_eq_left enough]
  rw [zipIdx_range,List.map_map,len,sumE_eq,← Transpose.sum_range_list]
  refine sum_congr rfl fun l hl => ?_
  have h1 : l < (scale.take n).length := by rw [len]; exact mem_range.mp hl
  have h2 := Nat.lt_of_lt_of_le (mem_range.mp hl) enough
  simp only [Function.comp_apply,getElem!_pos (scale.take n) l h1,List.getElem_take,List.getD,
      List.getElem?_eq_getElem h2,Option.getD_some]

theorem denseRow_getD (weights scale : List E) (n z : Nat) (len : weights.length = 64*n)
    (enough : n ≤ scale.length) (hz : z<64) : (rowValuesDense weights scale).getD z 0 =
    ∑ l ∈ range n, scale.getD l 0 * weights.getD (64*l+z) 0 := by
  rw [rowValuesDense,range_getD _ _ _ _ hz,len,Nat.mul_div_cancel_left _ (by decide : 0<64)]
  exact dense_sum weights scale z n enough

theorem dense_lanes (w scale : List E) (len : w.length = 1600) (enough : 25 ≤ scale.length) :
    rowValuesDense w scale = laneRows w scale := by
  unfold rowValuesDense laneRows
  apply List.map_congr_left
  intro k _
  simpa only [len] using dense_sum w scale k 25 enough

theorem shifted_lanes (ls zs scale : List E) :
    rowValuesShifted (positionShifts ls scale) zs =
      laneRows (Spec.Verifier.keccakLinearTranspose (separableWeights ls zs)) scale := by
  unfold rowValuesShifted laneRows
  apply List.map_congr_left
  intro k hk
  have hit := shiftedRow_transpose ls zs scale (List.mem_range.mp hk)
  simpa only [rowValuesShifted,range_getD _ _ _ _ (List.mem_range.mp hk)] using hit

theorem weights_row (w : Word → UInt64) (h : BaseWords w) (qs : Weights) (scale : List Val)
    (shape : weightShape w qs) (enough : 25 ≤ scale.length) :
    Reads w (qs.row scale) (fun xs => xs.map (eval w) = laneRows (weightExpansion w qs) (scale.map (eval w))) := by
  cases qs with
  | dense xs =>
    exact (denseRow_stock w h xs scale).imp (fun _ e => e.trans
        (dense_lanes _ _ (by simpa only [weightShape,List.length_map] using shape) (by simpa using enough)))
  | transposed ls p zs => exact (transposedRow_reads w h ls p zs scale).imp (fun _ e => e.trans (shifted_lanes ..))

theorem kernel_split {a b : List E} {l z : Nat} (ha : a.length = 6) (hl : l < 2^b.length) (hz : z<64) :
    (Spec.Verifier.eqKernel (a++b)).getD (64*l+z) 0 =
      (Spec.Verifier.eqKernel b).getD l 0 * (Spec.Verifier.eqKernel a).getD z 0 := by
  have hk : 64*l+z < 2^(a++b).length := by rw [List.length_append,pow_add,ha]; omega
  have h6 : 2^a.length = 64 := by rw [ha]; rfl
  simp only [LeanPcs.Protocol.KeccakGkr.eqKernel_getD,ite_eq_left hk,ite_eq_left hl,ite_eq_left hz,
    LeanPcs.Protocol.KeccakGkr.eqAt_append,h6,show (64*l+z)/64=l by omega]
  rw [LeanPcs.Protocol.KeccakGkr.eqAt_mod a (64*l+z),h6,show (64*l+z)%64=z by omega,mul_comm]

theorem contract_lanes (weights a b : List E) (len : weights.length = 1600) (ha : a.length = 6) (hb : b.length = 5) :
    Spec.Verifier.dot (Spec.Verifier.eqKernel a) (laneRows weights (Spec.Verifier.eqKernel b)) =
      Spec.Verifier.dot ((Spec.Verifier.eqKernel (a++b)).take 1600) weights := by
  have lhs : (Spec.Verifier.eqKernel a).length = 64 := by rw [eqKernel_length,ha]; rfl
  have rhs : ((Spec.Verifier.eqKernel (a++b)).take 1600).length = 1600 := by
    rw [List.length_take,eqKernel_length,List.length_append,ha,hb]; rfl
  rw [dot_eq_sum _ _ (by simp [laneRows,lhs]),lhs,dot_eq_sum _ _ (rhs.trans len.symm),rhs,
    ← show 25*64=1600 from rfl,Finset.sum_range_mul 25 64,Finset.sum_comm]
  apply sum_congr rfl
  intro z hz
  rw [laneRows,range_getD _ _ _ _ (mem_range.mp hz),Finset.mul_sum]
  apply sum_congr rfl
  intro l hl
  have il := mem_range.mp hl
  have iz := mem_range.mp hz
  have bound : 64*l+z < ((Spec.Verifier.eqKernel (a++b)).take 1600).length := by rw [rhs]; omega
  have big : 64*l+z < (Spec.Verifier.eqKernel (a++b)).length := by
    rw [eqKernel_length,List.length_append,ha,hb]; omega
  have get : ((Spec.Verifier.eqKernel (a++b)).take 1600).getD (64*l+z) 0 =
      (Spec.Verifier.eqKernel (a++b)).getD (64*l+z) 0 := by
    simp [List.getD,List.getElem?_eq_getElem bound,List.getElem?_eq_getElem big]
  rw [get,kernel_split ha (by rw [hb]; omega) iz]
  ring

theorem weights_atPoint (w : Word → UInt64) (h : BaseWords w) (ws : Weights) (p laneEq zEq : List Val)
    (shape : weightShape w ws) (size : p.length = 11)
    (lanes : laneEq.map (eval w) = Spec.Verifier.eqKernel ((p.drop 6).map (eval w)))
    (slices : zEq.map (eval w) = Spec.Verifier.eqKernel ((p.take 6).map (eval w))) :
    Reads w (ws.atPoint p laneEq zEq) (fun y => eval w y =
      Spec.Verifier.dot ((Spec.Verifier.eqKernel (p.map (eval w))).take 1600) (weightExpansion w ws)) := by
  let lo := (p.take 6).map (eval w)
  let hi := (p.drop 6).map (eval w)
  have h6 : lo.length = 6 := by simp [lo,size]
  have h5 : hi.length = 5 := by simp [hi,size]
  have enough : 25 ≤ (laneEq.map (eval w)).length := by rw [lanes,eqKernel_length,h5]; decide
  have whole : lo ++ hi = p.map (eval w) := by simp [lo,hi]
  have final (weights : List E) (len : weights.length = 1600) :
      Spec.Verifier.dot (zEq.map (eval w)) (laneRows weights (laneEq.map (eval w))) =
      Spec.Verifier.dot ((Spec.Verifier.eqKernel (p.map (eval w))).take 1600) weights := by
    rw [slices,lanes,← whole]; exact contract_lanes weights lo hi len h6 h5
  cases ws with
  | dense xs =>
    have len : (xs.map (eval w)).length = 1600 := by simpa only [weightShape,List.length_map] using shape
    apply (densePoint_dot w h xs p laneEq zEq).imp
    intro y hy
    exact (hy.trans (congrArg (Spec.Verifier.dot (zEq.map (eval w))) (dense_lanes _ _ len enough))).trans (final _ len)
  | transposed ls pt zs =>
    obtain ⟨hpt,hzs⟩ := shape
    apply (transposedPoint_dot w h ls pt zs p laneEq zEq (by simp [size]) hpt hzs slices).imp
    intro y hy
    exact (hy.trans (congrArg (Spec.Verifier.dot (zEq.map (eval w))) (shifted_lanes ..))).trans
      (final _ (Transpose.keccakLinearTranspose_length _))

end VerifierCircuit.Proof
