module

import LeanVM.Protocol.Verifier.EqKernel
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import VerifierCircuit.Proof.KeccakWeights

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

def projectedCoeffs {α : Type} (ms : List α) (k : Nat) :=
  (ms.zip LeanVM.Protocol.Verifier.rmfeProject).filterMap fun (m,mask) => if mask.testBit k then some m else none

private theorem eval_coeffs (w : Word → UInt64) (ms : List Val) (k : Nat) :
    (projectedCoeffs ms k).map (eval w) = projectedCoeffs (ms.map (eval w)) k := by
  suffices ∀ (masks : List Nat), ((ms.zip masks).filterMap fun (m,mask) =>
    if mask.testBit k then some m else none).map (eval w) =
      (((ms.map (eval w)).zip masks).filterMap fun (m,mask) => if mask.testBit k then some m else none) from this _
  intro masks
  induction ms generalizing masks with
  | nil => rfl
  | cons x xs ih =>
    cases masks with
    | nil => rfl
    | cons c cs => by_cases hc : c.testBit k <;> simp [hc,ih]

def projectionCells (ms prod : List Val) : Build Val :=
  prod.zipIdx.foldlM (fun acc (v,k) => do
    let f ← sum (projectedCoeffs ms k)
    acc.add (← f.mul v)) (.constant 0)

def projectionValue (ms prod : List E) : E :=
  LeanVM.Protocol.Verifier.sumE ((List.range LeanVM.Protocol.Verifier.productBits).map fun k =>
    LeanVM.Protocol.Verifier.sumE (projectedCoeffs ms k) * prod.getD k 0)

private theorem sumTerms_reads {α : Type} (w : Word → UInt64) (h : BaseWords w) (items : List α) (terms : α → List Val)
    (coeff : α → Val) (reverse : Bool) : Reads w (items.foldlM (fun a i => do
      let f ← sum (terms i)
      let prod ← if reverse then (coeff i).mul f else f.mul (coeff i)
      a.add prod) (.constant 0)) (fun a => eval w a =
        LeanVM.Protocol.Verifier.sumE (items.map (fun i => LeanVM.Protocol.Verifier.sumE ((terms i).map (eval w)) *
                                                            eval w (coeff i)))) := by
  let value := fun i => LeanVM.Protocol.Verifier.sumE ((terms i).map (eval w)) * eval w (coeff i)
  have step (a : Val) (i : α) : Reads w (do
      let f ← sum (terms i)
      let prod ← if reverse then (coeff i).mul f else f.mul (coeff i)
      a.add prod) (fun v => eval w v = eval w a + value i) := by
    apply Reads.calc (v := eval w) (fun f => eval w a + f * eval w (coeff i)) (sum_reads w h (terms i))
    intro f
    cases reverse <;> apply Reads.calc (v := eval w) (eval w a + ·) ?_ (fun y => Emits.reads (add_emits w h.oneExt a y))
    · exact mul_reads w h.oneExt h.zeroExt f (coeff i)
    · simpa only [mul_comm (eval w (coeff i))] using mul_reads w h.oneExt h.zeroExt (coeff i) f
  apply (Reads.fold w _ (eval w) (fun a i => a+value i) step items (.constant 0)).imp
  intro a ha
  simpa only [value,LeanVM.Protocol.Verifier.sumE,List.foldl_map,eval_constant] using ha

theorem projection_stock (w : Word → UInt64) (h : BaseWords w) (ms prod : List Val)
    (len : prod.length = LeanVM.Protocol.Verifier.productBits) :
    Reads w (projectionCells ms prod) (fun v => eval w v = projectionValue (ms.map (eval w)) (prod.map (eval w))) := by
  have t := sumTerms_reads w h prod.zipIdx (fun p => projectedCoeffs ms p.2) Prod.fst false
  apply t.imp
  intro x hx
  simpa only [projectionValue,zipIdx_range,List.map_map,Function.comp_def,eval_getElem!,eval_coeffs,len] using hx

def iotaMask (step j : Nat) := keccakRC[LeanVM.Protocol.Verifier.keccakDepth*(j+1)-step-1]!.toNat

def laneBits (lane : List Val) (step j : Nat) :=
  lane.zipIdx.filterMap fun (l,z) => if (iotaMask step j).testBit z then some l else none

def stockLaneBits (ws : List E) (mask : Nat) := (List.range 64).filterMap fun z =>
  if mask.testBit z then some (ws.getD z 0) else none

private theorem assignedMask (w : Word → UInt64) (lane : List Val) (step j : Nat) (len : lane.length = 64)
    (ws : List E) (row : ∀ z < 64, (lane.map (eval w)).getD z 0 = ws.getD z 0) :
    (laneBits lane step j).map (eval w) = stockLaneBits ws (iotaMask step j) := by
  simp only [laneBits,zipIdx_range,List.filterMap_map,List.map_filterMap,len,stockLaneBits]
  apply List.filterMap_congr
  intro i hi
  change (if _ then some lane[i]! else none).map _ = _
  split
  · exact congrArg some ((eval_getElem! w lane i).trans (row _ (List.mem_range.mp hi)))
  · rfl

def iotaCells (step : Nat) (seg lane : List Val) : Build Val :=
  (seg.take LeanVM.Protocol.Verifier.keccakSegments).zipIdx.foldlM (fun acc (v,j) => do
    let f ← sum (laneBits lane step j)
    acc.add (← v.mul f)) (.constant 0)

def iotaValue (step : Nat) (seg weights : List E) :=
  LeanVM.Protocol.Verifier.sumE ((List.range LeanVM.Protocol.Verifier.keccakSegments).map fun j =>
    seg.getD j 0 * LeanVM.Protocol.Verifier.sumE (stockLaneBits weights (iotaMask step j)))

theorem iota_stock (w : Word → UInt64) (h : BaseWords w) (step : Nat) (seg lane : List Val) (ws : List E)
    (size : LeanVM.Protocol.Verifier.keccakSegments ≤ seg.length) (len : lane.length=64)
    (row : ∀ z < 64, (lane.map (eval w)).getD z 0 = ws.getD z 0) :
    Reads w (iotaCells step seg lane) (fun y => eval w y = iotaValue step (seg.map (eval w)) ws) := by
  let ss := seg.take LeanVM.Protocol.Verifier.keccakSegments
  have n : ss.length = LeanVM.Protocol.Verifier.keccakSegments := by simp [ss,Nat.min_eq_left size]
  apply (sumTerms_reads w h ss.zipIdx (fun p => laneBits lane step p.2) Prod.fst true).imp
  intro y hy
  rw [zipIdx_range,n] at hy
  simp only [iotaValue,hy,List.map_map,Function.comp_def,assignedMask w lane step _ len ws row]
  apply congrArg LeanVM.Protocol.Verifier.sumE
  apply List.map_congr_left
  intro i hi
  have bound : i < ss.length := by rw [n]; exact List.mem_range.mp hi
  have idx : i < seg.length := Nat.lt_of_lt_of_le (List.mem_range.mp hi) size
  simp only [getElem!_pos ss i bound,ss,List.getElem_take,List.getD,List.getElem?_map,List.getElem?_eq_getElem idx,
    Option.map_some,Option.getD_some,mul_comm]

def laneZero : List Val := .constant 1 :: List.replicate 24 (.constant 0)

theorem laneZero_value (w : Word → UInt64) (ws : List E) (z : Nat) (hz : z<64) :
    (laneRows ws (laneZero.map (eval w))).getD z 0 = ws.getD z 0 := by
  rw [laneRows,range_getD _ _ _ _ hz,Finset.sum_eq_single 0]
  · simp [laneZero,List.getD]
  · intro i hi ne
    cases i with
    | zero => contradiction
    | succ i =>
      have bound : i < 24 := by have := Finset.mem_range.mp hi; omega
      simp only [laneZero,List.map_cons,List.map_replicate,List.getD,List.getElem?_cons_succ,List.getElem?_replicate,
        bound,ite_true,Option.getD_some,eval_constant,zero_mul]
  · simp

end VerifierCircuit.Proof
