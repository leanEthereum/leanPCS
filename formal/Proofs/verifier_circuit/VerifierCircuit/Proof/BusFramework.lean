module

public import VerifierCircuit.Proof.WalkFoldAllocation
public import VerifierCircuit.Proof.WalkClaims
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.BusGkrStep

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit Spec.Verifier.Compile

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

def bytecodeShare (ws low : List Val) : Walk (Val × List Val × Val) := do
  let share ← Transcript.nextScalar
  let (slots,target) ← sumcheck share 3 (List.replicate Spec.Verifier.busBits none)
  let v ← Transcript.nextScalar
  target.assertEq (← (← dot (← eqKernel slots) ws).mul v)
  return (share,low ++ slots,v)

theorem bytecodeShare_stock {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (ws low : List Val) (hw : ListBound ws s) (hl : ListBound low s) :
    CheckedWalk s t (bytecodeShare ws low)
      (fun w => Spec.Verifier.bytecodeShare (ws.map (eval w)) (low.map (eval w)))
      (fun w (share,pt,v) => (eval w share,pt.map (eval w),eval w v))
      (fun (share,pt,v) b => ValBound share b ∧ ListBound pt b ∧ ValBound v b) := by
  apply (CheckedWalk.ofStage (nextScalar_stage hs ht) (fun w h => nextScalar_stock w h.zero h.oneExt)).bind
  intro share u b hb sb hu hshare
  let eqs := List.replicate Spec.Verifier.busBits (none : Option Val)
  have rounds := sumcheck_stage hb hu 3 share hshare eqs (by simp [eqs])
  have agree (w : Word → UInt64) (base : BaseWords w) :
      WalkReads w (sumcheck share 3 eqs) (Spec.Verifier.sumcheck (eval w share) 3
        (List.replicate Spec.Verifier.busBits none)) (fun (pt,y) => (pt.map (eval w),eval w y)) := by
    simpa only [eqs,List.map_replicate,Option.map_none] using sumcheck_stock w base share 3 eqs
  apply (CheckedWalk.ofStage rounds agree).bind
  rintro ⟨slots,target⟩ v d hd bd hv ⟨hslots,htarget⟩
  apply (CheckedWalk.ofStage (nextScalar_stage hd hv) (fun w h => nextScalar_stock w h.zero h.oneExt)).bind
  intro value q c hc dc hq hv
  let after := fun (w : Word → UInt64) z => do
    VerifierProgram.require (eval w target = z)
    pure (eval w share,low.map (eval w) ++ slots.map (eval w),eval w value)
  apply CheckedWalk.letValue (fun w es => after w (Spec.Verifier.dot es (ws.map (eval w)) * eval w value))
    (CheckedWalk.liftValue hq (eqKernel_replay hc slots (listBound_grow hslots dc))
        (fun w h => eqKernel_reads w h slots))
  intro es q₁ c₁ hc₁ cc₁ hq₁ hes
  apply CheckedWalk.letValue (fun w z => after w (z * eval w value))
    (dot_checked hc₁ hq₁ es ws hes (listBound_grow hw (((sb.trans bd).trans dc).trans cc₁)))
  intro dp q₂ c₂ hc₂ c₁₂ hq₂ hdp
  apply CheckedWalk.letValue after (CheckedWalk.liftValue hq₂
    (mul_replay hc₂ dp value hdp (valBound_grow hv (cc₁.trans c₁₂)))
    (fun w h => mul_reads w h.oneExt h.zeroExt dp value))
  intro prod q₃ c₃ hc₃ c₂₃ hq₃ hprod
  let bc := ((dc.trans cc₁).trans c₁₂).trans c₂₃
  apply (assertEq_stock hc₃ hq₃ target prod (valBound_grow htarget bc) hprod).bind
  intro _ q₄ c₄ hc₄ c₃₄ hq₄ _
  apply CheckedWalk.ret hc₄ hq₄
  · intro w; simp
  · let bd' := bc.trans c₃₄
    refine ⟨valBound_grow hshare (bd.trans bd'),?_,valBound_grow hv (((cc₁.trans c₁₂).trans c₂₃).trans c₃₄)⟩
    intro z hz
    exact (List.mem_append.mp hz).elim (fun hy => valBound_grow (hl z hy) ((sb.trans bd).trans bd'))
      (fun hy => valBound_grow (hslots z hy) bd')

def frameworkClaims (m b memory : List Val) (mf bf : Val) : List ColumnClaim :=
  memory.zipIdx.map (fun (v,i) => ⟨i,m,v⟩) ++
    [⟨Spec.Verifier.memoryFinalCounters,m,mf⟩,⟨Spec.Verifier.bytecodeFinalCounters,b,bf⟩]

def fingerprints (ws memory : List Val) (mi bi share pc mc bc : Val) : Build (List Val) := do
  let a ← dot (ws.take 3) [.constant Spec.Verifier.sepState,pc,.constant 1]
  let m ← dot (ws.take 6) ([.constant Spec.Verifier.sepMem,mi,mc] ++ memory)
  let b ← (← dot (ws.take 3) [.constant Spec.Verifier.sepBytecode,bi,bc]).add share
  return [a,m,b]

def fingerprintsValue (ws memory : List E) (mi bi share pc mc bc : E) : List E :=
  [Spec.Verifier.dot (ws.take 3) [Spec.Verifier.sepState,pc,1],
   Spec.Verifier.dot (ws.take 6) ([Spec.Verifier.sepMem,mi,mc] ++ memory),
   Spec.Verifier.dot (ws.take 3) [Spec.Verifier.sepBytecode,bi,bc] + share]

theorem fingerprints_values (w : Word → UInt64) (h : BaseWords w) (ws memory : List Val)
    (mi bi share pc mc bc : Val) : Reads w (fingerprints ws memory mi bi share pc mc bc)
      (fun vs => vs.map (eval w) = fingerprintsValue (ws.map (eval w)) (memory.map (eval w))
        (eval w mi) (eval w bi) (eval w share) (eval w pc) (eval w mc) (eval w bc)) := by
  let xa := [Val.constant Spec.Verifier.sepState,pc,.constant 1]
  let xm := [Val.constant Spec.Verifier.sepMem,mi,mc] ++ memory
  let xb := [Val.constant Spec.Verifier.sepBytecode,bi,bc]
  let val := fun (n : Nat) (xs : List Val) => Spec.Verifier.dot ((ws.take n).map (eval w)) (xs.map (eval w))
  suffices hs : Reads w (fingerprints ws memory mi bi share pc mc bc) (fun vs => vs.map (eval w) =
      [val 3 xa,val 6 xm,val 3 xb + eval w share]) by
    simpa [val,xa,xm,xb,fingerprintsValue] using hs
  apply Reads.calc (v := eval w) (fun a => [a,val 6 xm,val 3 xb + eval w share]) (dot_reads w h (ws.take 3) xa)
  intro a
  apply Reads.calc (v := eval w) (fun m => [eval w a,m,val 3 xb + eval w share]) (dot_reads w h (ws.take 6) xm)
  intro m
  apply Reads.calc (v := eval w) (fun b => [eval w a,eval w m,b + eval w share]) (dot_reads w h (ws.take 3) xb)
  intro b
  apply (Emits.reads (add_emits w h.oneExt b share)).bind (fun c => Reads.pure w _ (P := (· = [a,m,c])) rfl)
  rintro c _ hc rfl
  simp [hc]

end VerifierCircuit.Proof
