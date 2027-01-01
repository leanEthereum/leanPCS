module

public import VerifierCircuit.Proof.BusForwardGkrStep
import LeanPcs.Protocol.Verifier.EqKernel

open LeanPCS

@[expose] public section
namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit Spec.Verifier.Compile

private theorem kernel {s : Builder} (t : Transcript) {pt : List Val} {xs : List E} (hp : ListBound pt s)
    (vp : NamedValue s (fun w => List.map (eval w)) pt xs) :
    Forward s t (liftM (eqKernel pt)) (pure (Spec.Verifier.eqKernel xs)) ListBound (fun w a y => a.map (eval w)=y) :=
  Forward.lift _ _ (fun hs => eqKernel_replay hs _ hp) (fun w base hw => (eqKernel_reads w base pt).imp
    fun _ h => h.trans (congrArg _ (vp w hw)))

theorem dot_forward {s : Builder} (t : Transcript) {a b : List Val} {x y : List E}
    (ha : ListBound a s) (hb : ListBound b s) (len : a.length=b.length)
    (ea : NamedValue s (fun w => List.map (eval w)) a x) (eb : NamedValue s (fun w => List.map (eval w)) b y) :
    Forward s t (liftM (dot a b)) (pure (Spec.Verifier.dot x y)) ValBound (fun w a y => eval w a=y) :=
  Forward.lift _ _ (fun hs => dot_replay hs _ _ ha hb len) (fun w base hw => (dot_reads w base a b).imp fun _ h =>
    h.trans (congrArg₂ _ (ea w hw) (eb w hw)))

theorem mul_forward {s : Builder} (t : Transcript) {a b : Val} {x y : E} (ha : ValBound a s) (hb : ValBound b s)
    (ea : NamedValue s eval a x) (eb : NamedValue s eval b y) :
    Forward s t (liftM (a.mul b)) (pure (x*y)) ValBound (fun w a y => eval w a=y) :=
  Forward.lift _ _ (fun hs => mul_replay hs _ _ ha hb) (fun w base hw => (mul_reads w base.oneExt base.zeroExt a b).imp
    fun _ h => h.trans (congrArg₂ (·*·) (ea w hw) (eb w hw)))

theorem bytecodeShare_forward {s : Builder} (t : Transcript) (ws low : List Val) (weights bits : List E)
    (hw : ListBound ws s) (hl : ListBound low s) (len : ws.length=2^Spec.Verifier.busBits)
    (weightsEq : NamedValue s (fun w => List.map (eval w)) ws weights)
    (lowEq : NamedValue s (fun w => List.map (eval w)) low bits) :
    Forward s t (bytecodeShare ws low) (Spec.Verifier.bytecodeShare weights bits)
      (fun (v,pt,x) b => ValBound v b ∧ ListBound pt b ∧ ValBound x b)
      (fun w (v,pt,x) z => (eval w v,pt.map (eval w),eval w x)=z) := by
  apply (nextScalar_forward s t).bind
  intro share u b sh sb hsh vsh
  let eqs := List.replicate Spec.Verifier.busBits (none : Option Val)
  have rounds := (sumcheck_forward u 3 hsh vsh eqs (List.replicate Spec.Verifier.busBits none)
    (by simp [eqs]) (by intro _ _; simp [eqs])).strengthen
    (C := fun (pt,y) b => (ListBound pt b ∧ ValBound y b) ∧ pt.length=Spec.Verifier.busBits)
    (fun (pt,y) _ _ re h => ⟨h,by simpa [eqs] using sumcheck_length share 3 eqs re⟩)
  apply rounds.bind
  rintro ⟨pt,target⟩ v d ⟨pt',tar⟩ bd ⟨⟨hpt,bt⟩,length⟩ vals
  apply (nextScalar_forward d v).bind
  intro value z e x de bv vv
  have point : NamedValue e (fun w => List.map (eval w)) pt pt' := fun w h => congrArg Prod.fst (vals w (de.agrees w h))
  have ptLen : pt'.length=Spec.Verifier.busBits := by
    simpa only [List.length_map,length] using (congrArg List.length (point (hints e) (fun _ _ => rfl))).symm
  apply (kernel z (listBound_grow hpt de.size) point).recordValue
  intro es tr j ej hes ves
  have esLen : es.length=ws.length := by
    simpa only [List.length_map,LeanPcs.Protocol.Verifier.eqKernel_length,ptLen,
        len] using congrArg List.length (ves (hints j) (fun _ _ => rfl))
  let sj := (sb.trans bd).trans (de.trans ej)
  apply (dot_forward tr hes (listBound_grow hw sj.size) esLen ves (fun w h => weightsEq w (sj.agrees w h))).recordValue
  intro dp z₂ k jk hdp vdp
  apply (mul_forward z₂ hdp (valBound_grow bv (ej.size.trans jk.size)) vdp
      (fun w h => vv w ((ej.trans jk).agrees w h))).recordValue
  intro y z₃ l kl hy vy
  let dl := (de.trans ej).trans (jk.trans kl)
  apply (assertEq_forward z₃ (valBound_grow bt dl.size) hy (fun w h => congrArg Prod.snd (vals w (dl.agrees w h)))
      vy).bind
  intro _ last f _ lf _ _
  let df := dl.trans lf
  let bf := bd.trans df
  apply Forward.pure (B := fun (v,pt,x) b => ValBound v b ∧ ListBound pt b ∧ ValBound x b) (share,low++pt,value) _
  · exact ⟨valBound_grow hsh bf.size,fun x h => (List.mem_append.mp h).elim
      (fun h => valBound_grow (hl x h) (sb.size.trans bf.size)) (fun h => valBound_grow (hpt x h) df.size),
      valBound_grow bv (((ej.trans jk).trans kl).size.trans lf.size)⟩
  · intro w h
    have pe := congrArg Prod.fst (vals w (df.agrees w h))
    change pt.map (eval w)=pt' at pe
    simp [vsh w (bf.agrees w h),lowEq w ((sb.trans bf).agrees w h),pe,
        vv w ((((ej.trans jk).trans kl).trans lf).agrees w h)]

end VerifierCircuit.Proof
