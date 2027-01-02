module

public import VerifierCircuit.Proof.KeccakClaims
public import VerifierCircuit.Proof.BusRaw

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

theorem sumProducts_reads {α : Type} (w : Word → UInt64) (h : BaseWords w) (xs : List α) (f g : α → Val) :
    Reads w (xs.foldlM (fun a x => do a.add (← (f x).mul (g x))) (.constant 0))
      (fun v => eval w v = LeanVM.Protocol.Verifier.sumE (xs.map (fun x => eval w (f x) * eval w (g x)))) := by
  unfold LeanVM.Protocol.Verifier.sumE
  rw [List.foldl_map]
  apply (Reads.fold w (fun a x => do a.add (← (f x).mul (g x))) (eval w) (fun a x => a + eval w (f x) * eval w (g x)) ?_
      xs (.constant 0)).imp
  · intro _ ha; simpa only [eval_constant] using ha
  intro a x
  apply Reads.calc (v := eval w) (eval w a + ·) (mul_reads w h.oneExt h.zeroExt (f x) (g x))
  exact fun y => Emits.reads (add_emits w h.oneExt a y)

def rowValuesDense (weights scale : List E) : List E :=
  (List.range 64).map fun k => LeanVM.Protocol.Verifier.sumE (((scale.take (weights.length/64)).zipIdx).map fun (s,i) =>
    s * weights.getD (64*i+k) 0)

theorem denseRow_stock (w : Word → UInt64) (h : BaseWords w) (weights scale : List Val) :
    Reads w ((Weights.dense weights).row scale)
    (fun ys => ys.map (eval w) = rowValuesDense (weights.map (eval w)) (scale.map (eval w))) := by
  let xs := (scale.take (weights.length/64)).zipIdx
  apply (Reads.mapList _ (eval w) (fun k : Nat => sumProducts_reads w h xs Prod.fst
      (fun p => weights.toArray[64*p.2+k]!)) (List.range 64)).imp
  intro a ha
  simpa only [xs,rowValuesDense,List.getElem!_toArray,eval_getElem!,List.length_map,← List.map_take,
    List.zipIdx_map,List.map_map,Function.comp_def,Prod.map_fst,Prod.map_snd,id_eq] using ha

def shiftValue (w : Word → UInt64) (p : Val × Nat) : E × Nat := (eval w p.1,p.2)

def shiftCols (scale : List E) : List E :=
  (List.range 5).map fun x => LeanVM.Protocol.Verifier.sumE ((List.range 5).map fun y => scale.getD (x+5*y) 0)

def shiftPair (lanes scale cols : List E) (l : Nat) : List (E × Nat) :=
  let lane := lanes.getD (LeanVM.Parameters.keccakPi l) 0
  let rho := LeanVM.Parameters.keccakRho[l]!
  [(lane * (scale.getD l 0 + cols.getD ((l+4)%5) 0),rho),(lane * cols.getD ((l+1)%5) 0,rho+1)]

def positionShifts (lanes scale : List E) : List (E × Nat) :=
  (List.range 25).flatMap (shiftPair lanes scale (shiftCols scale))

def shiftStep (lanes scale cols : List Val) (a : Array (Val × Nat)) (l : Nat) : Build (Array (Val × Nat)) := do
  let lane := lanes[LeanVM.Parameters.keccakPi l]!
  let rho := LeanVM.Parameters.keccakRho[l]!
  let x ← lane.mul (← scale[l]!.add cols[(l+4)%5]!)
  let y ← lane.mul cols[(l+1)%5]!
  return (a.push (x,rho)).push (y,rho+1)

private theorem shift_step (w : Word → UInt64) (h : BaseWords w) (lanes scale cols : List Val)
    (a : Array (Val × Nat)) (l : Nat) : Reads w (shiftStep lanes scale cols a l) (fun b =>
    b.toList.map (shiftValue w) = a.toList.map (shiftValue w) ++
        shiftPair (lanes.map (eval w)) (scale.map (eval w)) (cols.map (eval w)) l) := by
  let lane := lanes[LeanVM.Parameters.keccakPi l]!
  let read := fun (b : Array (Val × Nat)) => b.toList.map (shiftValue w)
  let out := fun (x y : E) => read a ++ [(x,LeanVM.Parameters.keccakRho[l]!),(y,LeanVM.Parameters.keccakRho[l]!+1)]
  let x := scale[l]!
  let c := cols[(l+4)%5]!
  let d := cols[(l+1)%5]!
  suffices Reads w (shiftStep lanes scale cols a l) (fun b =>
      read b = out (eval w lane * (eval w x + eval w c)) (eval w lane * eval w d)) by
    simpa only [out,read,shiftPair,x,c,d,lane,eval_getElem!] using this
  apply Reads.calc (v := eval w) (fun t => out (eval w lane * t) (eval w lane * eval w d)) (Emits.reads
      (add_emits w h.oneExt x c))
  intro t
  apply Reads.calc (v := eval w) (fun p => out p (eval w lane * eval w d)) (mul_reads w h.oneExt h.zeroExt lane t)
  intro p
  apply Reads.calc (v := eval w) (out (eval w p)) (mul_reads w h.oneExt h.zeroExt lane d)
  intro q
  apply Reads.pure
  simp [read,out,shiftValue]

theorem shifts_grouped (lanes scale : List Val) : shifts lanes scale = (do
    let cols ← (List.range 5).mapM fun x => sum ((List.range 5).map fun y => scale[x+5*y]!)
    let a ← (List.range 25).foldlM (shiftStep lanes scale cols) #[]
    return a.toList) := by
  have loop (cols : List Val) := forIn_fold (m := Build) (shiftStep lanes scale cols) (List.range 25) #[]
  simp only [shiftStep,bind_assoc,pure_bind] at loop
  simp only [shifts,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,
    Nat.div_one,← List.range_eq_range',loop]

private theorem shifts_tail (w : Word → UInt64) (h : BaseWords w) (lanes scale cols : List Val)
    (indices : List Nat) : Reads w (do let a ← indices.foldlM (shiftStep lanes scale cols) #[]; pure a.toList)
    (fun a => a.map (shiftValue w) = indices.flatMap
        (shiftPair (lanes.map (eval w)) (scale.map (eval w)) (cols.map (eval w)))) := by
  let read := fun (a : Array (Val × Nat)) => a.toList.map (shiftValue w)
  let pair := shiftPair (lanes.map (eval w)) (scale.map (eval w)) (cols.map (eval w))
  apply (Reads.fold w _ read (fun a i => a ++ pair i) (shift_step w h lanes scale cols) indices #[]).bind
    (fun a => Reads.pure w a.toList (P := (· = a.toList)) rfl)
  rintro a _ ha rfl
  have flat (xs : List Nat) (init : List (E × Nat)) : xs.foldl (fun a i =>
      a ++ pair i) init = init ++ xs.flatMap pair := by
    induction xs generalizing init with
    | nil => simp
    | cons x xs ih => simp [ih,List.append_assoc]
  simpa only [flat,read,Array.toList_empty,List.map_nil,List.nil_append] using ha

theorem shifts_stock (w : Word → UInt64) (h : BaseWords w) (lanes scale : List Val) :
    Reads w (shifts lanes scale)
    (fun a => a.map (shiftValue w) = positionShifts (lanes.map (eval w)) (scale.map (eval w))) := by
  let col := fun (x : Nat) => (List.range 5).map fun y => scale[x+5*y]!
  rw [shifts_grouped]
  apply (Reads.mapList _ (eval w) (fun x => sum_reads w h (col x)) (List.range 5)).bind (fun cols =>
      shifts_tail w h lanes scale cols (List.range 25))
  intro cols xs hc hx
  simpa only [positionShifts,hc,col,List.map_map,Function.comp_def,eval_getElem!,shiftCols] using hx

def rowValuesShifted (terms : List (E × Nat)) (zs : List E) : List E :=
  (List.range 64).map fun k => LeanVM.Protocol.Verifier.sumE (terms.map fun (c,s) => c * zs.getD ((k+s)%64) 0)

theorem transposedRow_reads (w : Word → UInt64) (h : BaseWords w) (lanes pt zs scale : List Val) :
    Reads w ((Weights.transposed lanes pt zs).row scale) (fun ys => ys.map (eval w) =
      rowValuesShifted (positionShifts (lanes.map (eval w)) (scale.map (eval w))) (zs.map (eval w))) := by
  apply (shifts_stock w h lanes scale).bind (Q := fun terms ys => ys.map (eval w) =
    rowValuesShifted (terms.map (shiftValue w)) (zs.map (eval w)))
  · intro terms
    apply (Reads.mapList _ (eval w) (fun k : Nat => sumProducts_reads w h terms Prod.fst (fun p => zs[(k+p.2)%64]!))
        (List.range 64)).imp
    intro a ha
    simpa only [rowValuesShifted,List.map_map,Function.comp_def,shiftValue,eval_getElem!] using ha
  · exact fun _ _ e h => e ▸ h

end VerifierCircuit.Proof
