module

public import VerifierCircuit.Proof.WalkForwardReads

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

abbrev NamedValue {α β : Type} (s : Builder) (v : (Word → UInt64) → α → β) (a : α) (x : β) :=
  ∀ w, Agrees w s → v w a=x

theorem Forward.recordRel {α β γ δ : Type} {s : Builder} {t : Transcript} {f : Build α} {g : α → Walk β}
    {z : γ} {p : VerifierProgram δ} {B : α → Builder → Prop} {C : β → Builder → Prop}
    {rel : (Word → UInt64) → α → γ → Prop} {R : (Word → UInt64) → β → δ → Prop}
    (hf : Forward s t (liftM f) (Pure.pure z) B rel)
    (hg : ∀ a u b, ForwardPrefix s t b u → B a b → (∀ w, Agrees w b → rel w a z) → Forward b u (g a) p C R) :
    Forward s t (liftM f >>= g) p C R := by
  constructor
  intro q q' y sync run
  obtain ⟨a,u,b,step,pre,mid,bound,names⟩ := hf.replay (q' := q) sync rfl
  obtain ⟨v,tr,d,rest,pref,out,bv,val⟩ := (hg a u b pre bound names).replay mid run
  refine ⟨v,tr,d,?_,pre.trans pref,out,bv,val⟩
  change ((((liftM f : Walk α).run t).run s).bind _) = _
  rw [step]
  exact rest

theorem Forward.recordValue {α β γ δ : Type} {s : Builder} {t : Transcript} {f : Build α} {g : α → Walk β}
    {z : γ} {p : VerifierProgram δ} {B : α → Builder → Prop} {C : β → Builder → Prop}
    {value : (Word → UInt64) → α → γ} {R : (Word → UInt64) → β → δ → Prop}
    (hf : Forward s t (liftM f) (Pure.pure z) B (fun w a y => value w a=y))
    (hg : ∀ a u b, ForwardPrefix s t b u → B a b → NamedValue b value a z → Forward b u (g a) p C R) :
    Forward s t (liftM f >>= g) p C R := hf.recordRel hg

private theorem liftedVal {s : Builder} {t : Transcript} {f : Build Val} {y : E}
    (re : Allocated s → Replay s f ValBound)
    (read : ∀ w, BaseWords w → Agrees w s → Reads w f (fun a => eval w a=y)) :
    Forward s t (liftM f) (pure y) ValBound (fun w a y => eval w a=y) := Forward.lift f y re read

private theorem sumF {s : Builder} {t : Transcript} {vs : List Val} {xs : List E} (h : ListBound vs s)
    (eq : NamedValue s (fun w => List.map (eval w)) vs xs) :
    Forward s t (liftM (sum vs)) (pure (LeanVM.Protocol.Verifier.sumE xs)) ValBound (fun w a y => eval w a=y) :=
  liftedVal (fun hs => sum_replay hs vs h) (fun w base hw => (sum_reads w base vs).imp fun _ h =>
      h.trans (congrArg _ (eq w hw)))

private theorem addF {s : Builder} {t : Transcript} {a b : Val} {x y : E} (ha : ValBound a s) (hb : ValBound b s)
    (ea : NamedValue s eval a x) (eb : NamedValue s eval b y) :
    Forward s t (liftM (a.add b)) (pure (x+y)) ValBound (fun w a y => eval w a=y) :=
  liftedVal (fun hs => add_replay hs a b ha hb) (fun w base hw => (Emits.reads (add_emits w base.oneExt a b)).imp
    fun _ h => h.trans (congrArg₂ (·+·) (ea w hw) (eb w hw)))

private theorem mulF {s : Builder} {t : Transcript} {a b : Val} {x y : E} (ha : ValBound a s) (hb : ValBound b s)
    (ea : NamedValue s eval a x) (eb : NamedValue s eval b y) :
    Forward s t (liftM (a.mul b)) (pure (x*y)) ValBound (fun w a y => eval w a=y) :=
  liftedVal (fun hs => mul_replay hs a b ha hb) (fun w base hw => (mul_reads w base.oneExt base.zeroExt a b).imp
    fun _ h => h.trans (congrArg₂ (·*·) (ea w hw) (eb w hw)))

private theorem NamedValue.grow {α β : Type} {s b : Builder} {t u : Transcript} {v : (Word → UInt64) → α → β} {a x}
    (h : NamedValue s v a x) (e : ForwardPrefix s t b u) : NamedValue b v a x := fun w hw => h w (e.agrees w hw)

private theorem consBound {a : Val} {xs : List Val} {s : Builder} (head : ValBound a s)
    (tail : ListBound xs s) : ListBound (a::xs) s := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact head
  · exact tail x hx

theorem sumcheckRoundPoly_forward {s : Builder} (t : Transcript) (count : Nat) {claim : Val} {x : E}
    (hc : ValBound claim s) (ec : NamedValue s eval claim x) (factor : Option Val) (factor' : Option E)
    (hf : ∀ r ∈ factor, ValBound r s) (ef : NamedValue s (fun w => Option.map (eval w)) factor factor') :
    Forward s t (Transcript.sumcheckRoundPoly count claim factor) (LeanVM.Protocol.Verifier.sumcheckRoundPoly count x
                                                                    factor')
      ListBound (fun w a y => a.map (eval w)=y) := by
  cases factor with
  | none =>
    have noneEq := ef (hints s) (fun _ _ => rfl)
    change none=factor' at noneEq; subst factor'
    apply (nextScalar_forward s t).bind
    intro c u b c' sb bc vc
    apply (nextScalars_forward b u (count-2)).bind
    intro tail v d tail' bd bt vt
    apply (sumF bt vt).recordValue
    intro total z e de bs vs
    apply (addF (valBound_grow hc ((sb.size.trans bd.size).trans de.size)) bs
      (((ec.grow sb).grow bd).grow de) vs).recordValue
    intro a tr f ef' ba va
    apply Forward.pure _ _ (consBound (valBound_grow bc ((bd.size.trans de.size).trans ef'.size))
      (consBound ba (listBound_grow bt (de.size.trans ef'.size))))
    intro w hw
    simp [vc w (bd.agrees w (de.agrees w (ef'.agrees w hw))),vt w (de.agrees w (ef'.agrees w hw)),va w hw]
  | some r =>
    let r' := eval (hints s) r
    have chosen : some r'=factor' := ef (hints s) (fun _ _ => rfl)
    subst factor'
    have er : NamedValue s eval r r' := fun w hw => Option.some.inj (ef w hw)
    apply (nextScalars_forward s t (count-1)).bind
    intro tail u b tail' sb bt vt
    apply (sumF bt vt).recordValue
    intro total v d bd bs vs
    apply (mulF (valBound_grow (hf r (by simp)) (sb.size.trans bd.size)) bs ((er.grow sb).grow bd) vs).recordValue
    intro prod z e de bp vp
    apply (addF (valBound_grow hc ((sb.size.trans bd.size).trans de.size)) bp (((ec.grow sb).grow bd).grow de)
        vp).recordValue
    intro a tr f ef' ba va
    apply Forward.pure _ _ (consBound ba (listBound_grow bt ((bd.size.trans de.size).trans ef'.size)))
    intro w hw; simp [va w hw,vt w (bd.agrees w (de.agrees w (ef'.agrees w hw)))]

theorem sumcheck_forward {s : Builder} (t : Transcript) (count : Nat) {c : Val} {x : E}
    (hc : ValBound c s) (ec : NamedValue s eval c x) (eqs : List (Option Val)) (es : List (Option E))
    (bounds : ∀ o ∈ eqs, ∀ r ∈ o, ValBound r s)
    (names : NamedValue s (fun w => List.map (Option.map (eval w))) eqs es) :
    Forward s t (sumcheck c count eqs) (LeanVM.Protocol.Verifier.sumcheck x count es)
      (fun (pt,y) b => ListBound pt b ∧ ValBound y b)
      (fun w (pt,y) stock => (pt.map (eval w),eval w y)=stock) := by
  induction eqs generalizing s t c x es with
  | nil =>
    have empty : []=es := names (hints s) (fun _ _ => rfl)
    subst es
    exact Forward.pure ([],c) ([],x) ⟨by simp [ListBound],hc⟩ (fun w hw => congrArg (Prod.mk []) (ec w hw))
  | cons eq eqs ih =>
    let es' := eqs.map (Option.map (eval (hints s)))
    let eq' := eq.map (eval (hints s))
    have casesEq : eq'::es'=es := names (hints s) (fun _ _ => rfl)
    subst es
    have head : NamedValue s (fun w => Option.map (eval w)) eq eq' := fun w hw => (List.cons.inj (names w hw)).1
    have tail : NamedValue s (fun w => List.map (Option.map (eval
        w))) eqs es' := fun w hw => (List.cons.inj (names w hw)).2
    rw [sumcheck_cons,LeanVM.Protocol.Verifier.sumcheck]
    apply (sumcheckRoundPoly_forward t count hc ec eq eq' (bounds eq (by simp)) head).bind
    intro cs u b ys sb bc vc
    apply (sample_forward b u).bind
    intro r v d r' bd br vr
    have value : Forward d v (liftM (polyEval cs r)) (pure (LeanVM.Protocol.Verifier.polyEval ys r')) ValBound (fun w a
                                                                                                                     z
                                                                                                                         =>
        eval w a=z) :=
      liftedVal (fun hs => polyEval_replay hs cs (listBound_grow bc bd.size) r br)
        (fun w base hw => (polyEval_reads w base cs r).imp fun _ h =>
            h.trans (congrArg₂ _ (vc w (bd.agrees w hw)) (vr w hw)))
    apply value.recordValue
    intro a tr e de ba va
    apply (ih tr ba va es' (fun o ho i hi => valBound_grow (bounds o (by simp [ho]) i hi)
        ((sb.size.trans bd.size).trans de.size))
      (((tail.grow sb).grow bd).grow de)).bind
    rintro ⟨pt,y⟩ z f ⟨qs,final⟩ ef' ⟨hp,hy⟩ vals
    apply Forward.pure (r::pt,y) (r'::qs,final) ⟨consBound (valBound_grow br (de.size.trans ef'.size)) hp,hy⟩
    intro w hw
    obtain ⟨points,val⟩ := Prod.mk.inj (vals w hw)
    simp [vr w (de.agrees w (ef'.agrees w hw)),points,val]

end VerifierCircuit.Proof
