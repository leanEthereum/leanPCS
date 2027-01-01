module

import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.WalkFolds
public import Spec.VerifierCircuit.Keccak

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.KeccakGkr

theorem zipIdx_range {α : Type} [Inhabited α] (xs : List α) :
    xs.zipIdx = (List.range xs.length).map (fun i => (xs[i]!,i)) := by
  apply List.ext_getElem (by simp)
  intro i hi _
  have ok : i < xs.length := by simpa using hi
  simp [List.getElem?_eq_getElem ok]

theorem layerPoint_stock (w : Word → UInt64) (h : BaseWords w) (t : Val) :
    Reads w (layerPoint t) (fun v => eval w v = LeanVM.Protocol.Verifier.keccakLayerPoint (eval w t)) := by
  apply Reads.calc (v := eval w) (fun a => (a+eval w
                                             t+LeanVM.Protocol.Verifier.keccakPointOffset)*LeanVM.Protocol.Verifier.yInv)
    (mul_reads w h.oneExt h.zeroExt t t)
  intro a
  apply Reads.calc (v := eval w) (fun b => (b+LeanVM.Protocol.Verifier.keccakPointOffset)*LeanVM.Protocol.Verifier.yInv)
    (Emits.reads (add_emits w h.oneExt a t))
  intro b
  apply Reads.calc (v := eval w) (· * LeanVM.Protocol.Verifier.yInv)
    (by simpa using Emits.reads (add_emits w h.oneExt b (.constant LeanVM.Protocol.Verifier.keccakPointOffset)))
  exact fun c => by simpa using mul_reads w h.oneExt h.zeroExt c (.constant LeanVM.Protocol.Verifier.yInv)

private theorem powers_len (v r : E) (n : Nat) : (LeanVM.Protocol.Verifier.powersFrom v r n).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [LeanVM.Protocol.Verifier.powersFrom,ih]

theorem instanceWeights_stock (w : Word → UInt64) (h : BaseWords w) (s : Val) :
    Reads w (instanceWeights s) (fun ys => ys.map (eval w) = LeanVM.Protocol.Verifier.keccakInstanceWeights (eval w s))
                                            := by
  let selected := fun (ps : List Val) (e : Nat) =>
    ps.zipIdx.filterMap fun (p,i) => if e.testBit i then some p else none
  have masks (ps : List Val) (e : Nat) : (selected ps e).map (eval w) =
      (List.range ps.length).filterMap (fun i => if e.testBit i then some ((ps.map (eval w)).getD i 0) else none) := by
    simp only [selected,zipIdx_range,List.filterMap_map,List.map_filterMap]
    apply List.filterMap_congr
    intro i _
    change (if e.testBit i then some ps[i]! else none).map (eval w) = _
    split
    · exact congrArg some (eval_getElem! w ps i)
    · rfl
  apply (powers_reads w h s LeanVM.Protocol.Verifier.embedBits).bind (fun ps => Reads.mapList
    (fun e => LeanVM.Protocol.Verifier.sumE ((selected ps e).map (eval w))) (eval w) (fun e => sum_reads w h (selected
                                                                                                               ps e))
    LeanVM.Protocol.Verifier.rmfeEmbed)
  intro ps ys hp hy
  have n : ps.length = LeanVM.Protocol.Verifier.embedBits := by
    simpa [LeanVM.Protocol.Verifier.powers,powers_len] using congrArg List.length hp
  simpa only [masks,n,hp,LeanVM.Protocol.Verifier.keccakInstanceWeights] using hy

private def windowStep (w : Val) (win : LeanVM.Protocol.Verifier.Window) (ws : Array Val) (z : Nat) : Build (Array Val)
    := do
  let i := 64 * win.slot + win.fromBit + z
  return ws.set! i (← ws[i]!.add (← w.mul (.constant (eOfNat (2^(win.toBit+z))))))

def stockWindow (x : E) (win : LeanVM.Protocol.Verifier.Window) (ws : Array E) (z : Nat) :=
  ws.modify (64 * win.slot + win.fromBit + z) (· + x * eOfNat (2^(win.toBit+z)))

private theorem window_step (w : Word → UInt64) (h : BaseWords w) (v : Val) (win : LeanVM.Protocol.Verifier.Window)
    (ws : Array Val) (z : Nat) : Reads w (windowStep v win ws z)
      (fun a => a.map (eval w) = stockWindow (eval w v) win (ws.map (eval w)) z) := by
  let i := 64 * win.slot + win.fromBit + z
  let k := eOfNat (2^(win.toBit+z))
  apply (mul_reads w h.oneExt h.zeroExt v (.constant k)).bind
    (Q := fun y a => a.map (eval w) = (ws.map (eval w)).set! i (eval w ws[i]! + eval w y))
  · intro y
    apply (Emits.reads (add_emits w h.oneExt ws[i]! y)).bind
      (fun a => Reads.pure w _ (P := (· = ws.set! i a)) rfl)
    rintro a _ ha rfl
    apply Array.toList_inj.mp
    simp [ha]
  · intro y a hy ha
    rw [ha]
    have ix : i = 64*win.slot+win.fromBit+z := rfl
    unfold stockWindow
    rw [← ix]
    by_cases hi : i < ws.size
    · simp [Array.modify,Array.modifyM,hi,Array.setIfInBounds,hy,k]
    · simp [Array.modify,Array.modifyM,hi,Array.setIfInBounds]

def denseWindows (windows : Nat → List LeanVM.Protocol.Verifier.Window) (ws : List E) (count len : Nat) :=
  ((List.range count).foldl (fun (acc : Array E) i =>
    (windows i).foldl (fun a win => (List.range win.len).foldl (fun acc z => acc.modify
      (64 * win.slot + win.fromBit + z) (· + ws.getD i 0 * eOfNat (2 ^ (win.toBit + z)))) a) acc)
    (Array.replicate len 0)).toList

def stockWindows (wins : Nat → List LeanVM.Protocol.Verifier.Window) (vs : List E) (len : Nat) :=
  denseWindows wins vs vs.length len

theorem weightsOf_stock (w : Word → UInt64) (h : BaseWords w) (windows : Nat → List LeanVM.Protocol.Verifier.Window)
    (ws : List Val) (len : Nat) : Reads w (weightsOf windows ws len)
      (fun ys => ys.map (eval w) = stockWindows windows (ws.map (eval w)) len) := by
  let read := Array.map (eval w)
  let onWin := fun v (ws : Array Val) (win : LeanVM.Protocol.Verifier.Window) => (List.range win.len).foldlM
                                                                                  (windowStep v win) ws
  let onWord := fun (a : Array Val) (p : Val × Nat) => (windows p.2).foldlM (onWin p.1) a
  let runWin := fun v (a : Array E) (win : LeanVM.Protocol.Verifier.Window) => (List.range win.len).foldl (stockWindow
                                                                                                            v win) a
  let runWord := fun (a : Array E) (p : Val × Nat) => (windows p.2).foldl (runWin (eval w p.1)) a
  have perWin (v : Val) (a : Array Val) (win : LeanVM.Protocol.Verifier.Window) : Reads w (onWin v a win)
      (fun ys => read ys = runWin (eval w v) (read a) win) :=
    Reads.fold w _ read _ (window_step w h v win) _ a
  have perWord (a : Array Val) (p : Val × Nat) : Reads w (onWord a p) (fun ys => read ys = runWord (read a) p) :=
    Reads.fold w _ read _ (perWin p.1) _ a
  have inner (v : Val) (win : LeanVM.Protocol.Verifier.Window) (a : Array Val) :=
    forIn_fold (m := Build) (windowStep v win) (List.range win.len) a
  have middle (v : Val) (i : Nat) (a : Array Val) := forIn_fold (m := Build) (onWin v) (windows i) a
  have outer := forIn_fold (m := Build) onWord ws.zipIdx (Array.replicate len (.constant 0))
  simp only [windowStep,bind_assoc,pure_bind] at inner
  simp only [onWin] at middle
  simp only [onWord,onWin] at outer
  simp only [weightsOf,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,
    Nat.div_one,← List.range_eq_range',inner,middle,outer]
  apply (Reads.fold w onWord read runWord perWord ws.zipIdx _).bind (fun a => Reads.pure w _ (P := (· = a.toList)) rfl)
  rintro a _ ha rfl
  have hl := congrArg Array.toList ha
  have sw (v : E) (win : LeanVM.Protocol.Verifier.Window) : stockWindow v win = fun acc z =>
      acc.modify (64*win.slot+win.fromBit+z) (· + v*eOfNat (2^(win.toBit+z))) := rfl
  simpa only [read,Array.toList_map,runWord,runWin,zipIdx_range,List.foldl_map,eval_getElem!,stockWindows,denseWindows,
      sw,
    List.length_map,Array.map_replicate,eval_constant] using hl

theorem outputWeights_stock (w : Word → UInt64) (h : BaseWords w) (ws : List Val)
    (len : ws.length = LeanVM.Protocol.Verifier.keccakOutputWords) : Reads w (outputWeights ws)
      (fun ys => ys.map (eval w) = LeanVM.Protocol.Verifier.keccakOutputWeights (ws.map (eval w))) := by
  let out := LeanVM.Protocol.Verifier.outputWordWindows
  have hit := weightsOf_stock w h out ws LeanVM.Protocol.Verifier.keccakBits
  have e : (ws.map (eval w)).length = LeanVM.Protocol.Verifier.keccakOutputWords := (List.length_map ..).trans len
  have a := congrArg (fun n => denseWindows out (ws.map (eval w)) n LeanVM.Protocol.Verifier.keccakBits) e
  exact hit.imp (fun _ hy => hy.trans a)

end VerifierCircuit.Proof
