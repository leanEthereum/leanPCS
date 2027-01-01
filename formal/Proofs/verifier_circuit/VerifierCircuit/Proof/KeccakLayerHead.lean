module

public import VerifierCircuit.Proof.KeccakProjection
import LeanVM.Protocol.Verifier.EqKernel
public import VerifierCircuit.Proof.KeccakLayerOutput

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

def layerHead (n step : Nat) (c : Claim) (prod : List Val) : Build Val := do
  let p ← projectionCells c.mu prod
  let seg ← eqKernel (c.point.drop (n-4))
  let lane ← c.weights.row laneZero
  let i ← iotaCells step seg lane
  p.add (← i.mul (← sum c.mu))

def headValue (n step : Nat) (c : LeanVM.Protocol.Verifier.KeccakClaim) (prod : List E) : E :=
  projectionValue c.mu prod + iotaValue step (LeanVM.Protocol.Verifier.eqKernel (c.point.drop (n-4))) c.weights *
      LeanVM.Protocol.Verifier.sumE c.mu

private theorem raw_iota (w : Word → UInt64) (h : BaseWords w) (step : Nat) (seg lane : List Val) :
    RawAction w (iotaCells step seg lane) := by
  apply RawAction.fold
  rintro a ⟨v,j⟩
  apply (sum_reads w h (laneBits lane step j)).raw.bind
  intro f; exact (mul_reads w h.oneExt h.zeroExt v f).raw.bind (fun x => (Emits.reads (add_emits w h.oneExt a x)).raw)

private theorem row_raw (w : Word → UInt64) (h : BaseWords w) (qs : Weights) (scale : List Val) :
    RawAction w (qs.row scale) := by
  cases qs with
  | dense xs => exact (denseRow_stock w h xs scale).raw
  | transposed ls pt zs => exact (transposedRow_reads w h ls pt zs scale).raw

private theorem headEnd (w : Word → UInt64) (h : BaseWords w) (mu : List Val) (p i : Val) :
    Reads w (do p.add (← i.mul (← sum mu)))
    (fun y => eval w y = eval w p + eval w i * LeanVM.Protocol.Verifier.sumE (mu.map (eval w))) := by
  apply Reads.calc (v := eval w) (fun y => eval w p + eval w i * y) (sum_reads w h mu)
  intro f
  apply Reads.calc (v := eval w) (eval w p + ·) (mul_reads w h.oneExt h.zeroExt i f)
  exact fun y => Emits.reads (add_emits w h.oneExt p y)

theorem layerHead_stock (w : Word → UInt64) (h : BaseWords w) (n step : Nat) (c : Claim) (prod : List Val)
    (shape : weightShape w c.weights) (len : prod.length = LeanVM.Protocol.Verifier.productBits)
    (segSize : LeanVM.Protocol.Verifier.keccakSegments ≤ 2^(c.point.drop (n-4)).length) :
    Reads w (layerHead n step c prod) (fun y => eval w y = headValue n step (claimValue w c) (prod.map (eval w))) := by
  let vals := c.point.drop (n-4)
  let segs := LeanVM.Protocol.Verifier.eqKernel (vals.map (eval w))
  let tail (p : E) (cs : List E) := p + iotaValue step cs (weightExpansion w c.weights) * LeanVM.Protocol.Verifier.sumE
                                     (c.mu.map
      (eval w))
  have zero (p : Val) (sg lane : List
      Val) : RawAction w (do let i ← iotaCells step sg lane; p.add (← i.mul (← sum c.mu))) :=
    (raw_iota w h step sg lane).bind (fun i => (headEnd w h c.mu p i).raw)
  have body (p : Val) : Reads w (do let seg ← eqKernel vals; let lane ← c.weights.row laneZero
                                    let i ← iotaCells step seg lane; p.add (← i.mul (← sum c.mu)))
      (fun y => eval w y = tail (eval w p) segs) := by
    apply (eqKernel_reads w h vals).follow
    · intro sg; exact (row_raw w h c.weights laneZero).bind (zero p sg)
    intro sg he
    have size : LeanVM.Protocol.Verifier.keccakSegments ≤ sg.length := by
      have l := congrArg List.length he
      simp only [List.length_map,LeanVM.Protocol.Verifier.eqKernel_length] at l
      exact l ▸ segSize
    apply (weights_row w h c.weights laneZero shape (by decide)).follow
    · exact zero p sg
    intro lane row
    have nl : lane.length = 64 := by
      simpa only [List.length_map,laneRows,List.length_range] using congrArg List.length row
    have first (z : Nat) (hz : z < 64) : (lane.map (eval w)).getD z 0 = (weightExpansion w c.weights).getD z 0 := by
      rw [row,laneZero_value _ _ _ hz]
    apply (iota_stock w h step sg lane _ size nl first).bind (fun i => headEnd w h c.mu p i)
    intro i y hi hy
    simpa only [tail,segs,← he,hi] using hy
  apply (projection_stock w h c.mu prod len).bind body
  rintro p y hp hy
  simpa only [headValue,claimValue,tail,segs,vals,List.map_drop,hp] using hy

def chiCells (weight k : Val) (xs : List Val) : Build Val := do
  weight.mul (← (← k.mul xs[0]!).add (← (← k.add xs[1]!).mul xs[2]!))

theorem chiCells_stock (w : Word → UInt64) (h : BaseWords w) (weight k : Val) (xs : List Val) :
    Reads w (chiCells weight k xs) (fun y =>
      let ts := xs.map (eval w)
      eval w y = eval w weight * (eval w k * ts.getD 0 0 + (eval w k + ts.getD 1 0) * ts.getD 2 0)) := by
  let ww := eval w weight
  let kk := eval w k
  have after (a : Val) : Reads w (do weight.mul (← a.add (← (← k.add xs[1]!).mul xs[2]!)))
      (fun v => eval w v = ww * (eval w a + (kk + eval w xs[1]!) * eval w xs[2]!)) := by
    apply Reads.calc (v := eval w) (fun b => ww * (eval w a + b * eval w xs[2]!)) (Emits.reads
        (add_emits w h.oneExt k xs[1]!))
    intro b
    apply Reads.calc (v := eval w) (fun c => ww * (eval w a + c)) (mul_reads w h.oneExt h.zeroExt b xs[2]!)
    intro c
    apply Reads.calc (v := eval w) (ww * ·) (Emits.reads (add_emits w h.oneExt a c))
    exact fun d => mul_reads w h.oneExt h.zeroExt weight d
  apply (mul_reads w h.oneExt h.zeroExt k xs[0]!).bind after
  intro a y ha hy
  simpa only [ww,kk,ha,eval_getElem!] using hy

end VerifierCircuit.Proof
