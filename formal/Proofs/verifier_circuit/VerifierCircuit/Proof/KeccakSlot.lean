module

public import VerifierCircuit.Proof.KeccakLayerOutput
import LeanVM.Protocol.Whir.Complete.Tables
import Mathlib.Tactic.Ring

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr Finset
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Whir.Complete (sumE_eq)
open Transpose (sum_range_list)

def slotScale (first count : Nat) (seg slots : List E) := (List.range 25).map fun l =>
  LeanVM.Protocol.Verifier.sumE ((List.range count).map (fun j => seg.getD j 0 * slots.getD (25*(first+j)+l) 0))

theorem slotScale_reads (w : Word → UInt64) (h : BaseWords w) (first count : Nat) (seg slots : List Val) :
    Reads w ((List.range 25).mapM (fun l => (List.range count).foldlM (fun (a : Val) j => do
      a.add (← seg[j]!.mul slots[25*(first+j)+l]!)) (.constant 0))) (fun xs =>
        xs.map (eval w) = slotScale first count (seg.map (eval w)) (slots.map (eval w))) := by
  apply Reads.mapList
  intro l
  simpa only [eval_getElem!] using sumProducts_reads w h (List.range count) (fun j => seg[j]!) (fun j =>
      slots[25*(first+j)+l]!)

theorem slotScale_lanes (h : Nat) (c : LeanVM.Protocol.Verifier.KeccakClaim) (first count : Nat) (slots : List E) :
    laneRows c.weights (slotScale first count (LeanVM.Protocol.Verifier.eqKernel (c.point.drop (h-4))) slots) =
        LeanVM.Protocol.Verifier.keccakSlotRow h c first count slots := by
  unfold laneRows LeanVM.Protocol.Verifier.keccakSlotRow
  apply List.map_congr_left
  intro z _
  let seg := LeanVM.Protocol.Verifier.eqKernel (c.point.drop (h-4))
  let t := fun (j l : Nat) => seg.getD j 0 * slots.getD (25*(first+j)+l) 0 * c.weights.getD (64*l+z) 0
  have scale (l : Nat) (hl : l ∈ range 25) :
      (slotScale first count seg slots).getD l 0 * c.weights.getD (64*l+z) 0 = ∑ j ∈ range count, t j l := by
    rw [slotScale,range_getD _ _ _ _ (mem_range.mp hl),sumE_eq,← sum_range_list,Finset.sum_mul]
  change (∑ l ∈ range 25, (slotScale first count seg slots).getD l 0 * c.weights.getD (64*l+z) 0) = _
  rw [sum_congr rfl scale,Finset.sum_comm,sumE_eq]
  have flat := flat_sum (List.range count) (fun j => (List.range 25).map (t j)) id
  simp only [List.map_id] at flat
  have arr (i : Nat) : c.weights.toArray.getD i 0 = c.weights.getD i 0 := by
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  simp only [arr]
  rw [flat,← sum_range_list]
  exact sum_congr rfl (fun j _ => sum_range_list (t j) 25)

theorem slotRow_stock (w : Word → UInt64) (h : BaseWords w) (n : Nat) (c : Claim)
    (first count : Nat) (slots : List Val) (shape : weightShape w c.weights) :
    Reads w (slotRow n c first count slots) (fun xs => xs.map (eval w) =
      LeanVM.Protocol.Verifier.keccakSlotRow n (claimValue w c) first count (slots.map (eval w))) := by
  let segmentPt := c.point.drop (n-4)
  let withSeg := fun (seg : List
      E) => laneRows (weightExpansion w c.weights) (slotScale first count seg (slots.map (eval w)))
  have len (seg : List E) : (slotScale first count seg (slots.map (eval w))).length = 25 := by simp [slotScale]
  apply (eqKernel_reads w h segmentPt).bind (Q := fun sg xs => xs.map (eval w) = withSeg (sg.map (eval w)))
  · intro sg
    apply (slotScale_reads w h first count sg slots).follow
    · intro s
      cases q : c.weights with
      | dense vs => exact (denseRow_stock w h vs s).raw
      | transposed ls pt zs => exact (transposedRow_reads w h ls pt zs s).raw
    · intro s hs
      have size : s.length = 25 := by simpa only [List.length_map] using (congrArg List.length hs).trans (len _)
      exact (weights_row w h c.weights s shape (by omega)).imp (fun _ eq => by rw [eq,hs])
  · intro sg xs hs he
    rw [he,hs]
    simpa only [withSeg,segmentPt,claimValue,List.map_drop] using slotScale_lanes n (claimValue w
        c) first count (slots.map (eval w))

end VerifierCircuit.Proof
