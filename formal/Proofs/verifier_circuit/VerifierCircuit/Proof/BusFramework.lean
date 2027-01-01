module

public import VerifierCircuit.Proof.WalkFoldAllocation
public import VerifierCircuit.Proof.WalkClaims
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.BusGkrStep

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

theorem assertNonzero_stock {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (a : Val) (ha : ValBound a s) :
    CheckedWalk s t (liftM a.assertNonzero) (fun w => VerifierProgram.require (eval w a ≠ 0))
      (fun _ _ => ()) (fun _ _ => True) := by
  constructor
  intro x u b run
  cases x
  simp only [StateT.run_monadLift,StateT.run_bind,StateT.run_pure] at run
  cases he : a.assertNonzero.run s with
  | none => simp [he] at run
  | some out =>
    obtain ⟨⟨⟩,c⟩ := out
    simp [he] at run
    obtain ⟨rfl,rfl⟩ := run
    let k := (eval (hints s) a)⁻¹
    obtain ⟨inv,d,hi,hd,sd,hinv,_⟩ := val_free_replay hs k
    obtain ⟨prod,q,hm,hq,dq,hprod⟩ := mul_replay hd a inv (ha.lift sd) hinv
    have last : (prod.assertEq (.constant 1)).run q = some ((),c) := by
      simp only [Val.assertNonzero,Val.value,StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure] at he
      change (do let (i,d) ← (Val.free k).run s; let (v,q) ← (a.mul i).run d;
                 (v.assertEq (.constant 1)).run q) = _ at he
      simpa [hi,hm] using he
    have ok := assertEq_spec hq prod (.constant 1) hprod (fun _ e => by cases e)
    rw [last] at ok
    let size := (sd.size.trans dq.size).trans ok.size
    refine ⟨ok.allocated,size,Ready.grow ht size,trivial,?_⟩
    intro w base hw
    obtain ⟨hs,hn⟩ := assertNonzero_reads hs ha he base.oneExt base.zeroExt hw
    refine ⟨hs,?_⟩
    simp only [VerifierProgram.require,ite_eq_left hn]
    exact FrontRun.pure w t ()

def frameworkClaims (m b memory : List Val) (mf bf : Val) : List ColumnClaim :=
  memory.zipIdx.map (fun (v,i) => ⟨i,m,v⟩) ++
    [⟨LeanVM.Protocol.Verifier.memoryFinalCounters,m,mf⟩,⟨LeanVM.Protocol.Verifier.bytecodeFinalCounters,b,bf⟩]

def fingerprints (ws memory inputs : List Val) (mi bi ii value pc ic mc bc : Val) : Build (List Val) := do
  let a ← dot (ws.take 3) [.constant LeanVM.Protocol.Verifier.sepState,pc,.constant 1]
  let i ← dot (ws.take 5) ([.constant LeanVM.Protocol.Verifier.sepMem,ii,ic] ++ inputs)
  let m ← dot (ws.take 6) ([.constant LeanVM.Protocol.Verifier.sepMem,mi,mc] ++ memory)
  let b ← (← dot (ws.take 3) [.constant LeanVM.Protocol.Verifier.sepBytecode,bi,bc]).add value
  return [a,i,m,b]

/-- The stock fingerprints of a side, in upstream's form with three input limbs. -/
def fingerprintsValue (ws memory inputs : List E) (mi bi ii value pc ic mc bc : E) : List E :=
  [LeanVM.Protocol.Verifier.dot (ws.take 3) [LeanVM.Protocol.Verifier.sepState,pc,1],
   LeanVM.Protocol.Verifier.dot (ws.take 6) ([LeanVM.Protocol.Verifier.sepMem,ii,ic] ++ inputs),
   LeanVM.Protocol.Verifier.dot (ws.take 6) ([LeanVM.Protocol.Verifier.sepMem,mi,mc] ++ memory),
   LeanVM.Protocol.Verifier.dot (ws.take 3) [LeanVM.Protocol.Verifier.sepBytecode,bi,bc] + value]

/-- A zero last limb drops its weight. -/
theorem dot_zero_limb (ws : List E) (x y z a b : E) :
    LeanVM.Protocol.Verifier.dot (ws.take 6) [x,y,z,a,b,0] = LeanVM.Protocol.Verifier.dot (ws.take 5) [x,y,z,a,b] := by
  rcases ws with _ | ⟨w0,_ | ⟨w1,_ | ⟨w2,_ | ⟨w3,_ | ⟨w4,_ | ⟨w5,ws⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.take_succ_cons, List.take_zero, List.take_nil, List.zipWith_cons_cons, List.zipWith_nil_left,
      List.zipWith_nil_right, LeanVM.Protocol.Verifier.dot, List.foldl_cons, List.foldl_nil]
  rw [mul_zero, add_zero]

theorem fingerprints_values (w : Word → UInt64) (h : BaseWords w) (ws memory inputs : List Val)
    (mi bi ii value pc ic mc bc : Val) (two : inputs.length = 2) :
    Reads w (fingerprints ws memory inputs mi bi ii value pc ic mc bc)
      (fun vs => vs.map (eval w) = fingerprintsValue (ws.map (eval w)) (memory.map (eval w))
        (inputs.map (eval w) ++ [0]) (eval w mi) (eval w bi) (eval w ii) (eval w value) (eval w pc) (eval w ic)
        (eval w mc) (eval w bc)) := by
  obtain ⟨i0,i1,rfl⟩ : ∃ i0 i1, inputs = [i0,i1] := by
    match inputs, two with
    | [i0,i1], _ => exact ⟨i0,i1,rfl⟩
  let xa := [Val.constant LeanVM.Protocol.Verifier.sepState,pc,.constant 1]
  let xi := [Val.constant LeanVM.Protocol.Verifier.sepMem,ii,ic] ++ [i0,i1]
  let xm := [Val.constant LeanVM.Protocol.Verifier.sepMem,mi,mc] ++ memory
  let xb := [Val.constant LeanVM.Protocol.Verifier.sepBytecode,bi,bc]
  let val := fun (n : Nat) (xs : List Val) => LeanVM.Protocol.Verifier.dot ((ws.take n).map (eval w)) (xs.map (eval w))
  suffices hs : Reads w (fingerprints ws memory [i0,i1] mi bi ii value pc ic mc bc) (fun vs => vs.map (eval w) =
      [val 3 xa,val 5 xi,val 6 xm,val 3 xb + eval w value]) by
    simpa [val,xa,xi,xm,xb,fingerprintsValue,dot_zero_limb] using hs
  apply Reads.calc (v := eval w) (fun a => [a,val 5 xi,val 6 xm,val 3 xb + eval w value])
    (dot_reads w h (ws.take 3) xa)
  intro a
  apply Reads.calc (v := eval w) (fun i => [eval w a,i,val 6 xm,val 3 xb + eval w value])
    (dot_reads w h (ws.take 5) xi)
  intro i
  apply Reads.calc (v := eval w) (fun m => [eval w a,eval w i,m,val 3 xb + eval w value])
    (dot_reads w h (ws.take 6) xm)
  intro m
  apply Reads.calc (v := eval w) (fun b => [eval w a,eval w i,eval w m,b + eval w value])
    (dot_reads w h (ws.take 3) xb)
  intro b
  apply (Emits.reads (add_emits w h.oneExt b value)).bind (fun c => Reads.pure w _ (P := (· = [a,i,m,c])) rfl)
  rintro c _ hc rfl
  simp [hc]

end VerifierCircuit.Proof
