module

public import VerifierCircuit.Proof.ComposePinsWhirUSwitch
public import Spec.VerifierCircuit.Universal.Whir
import Batteries.Control.Lemmas

/-! # The WHIR frame of the universal query slots

The query slots of a level are new values or zero (`QueryVal`). Their bit checks touch only the words of the first
sample and of the switched samples, which are new. The prefix packs, the windows, the selection by the height
one-hot and the selection of the slots past the class count take no cell of a selector.
-/

@[expose] public section

namespace VerifierCircuit.Proof.Pins

open LeanVM.Parameters Spec.VerifierCircuit VerifierCircuit.Proof.Pins.Whir
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- Each new window value `W` of the query samples is a query value, so each list of windows stays one. -/
theorem windows_frame {β : Type} {s₁ q : Builder} {u : Transcript} {items : List (β × List Val)}
    {n : β × List Val → Nat} {W : β × List Val → Nat → Walk Val} (r : Reach [] s₁ q)
    (hi : ∀ x ∈ items, ∀ v ∈ x.2, QueryVal s₁ q v)
    (hw : ∀ x ∈ items, ∀ c q' u', Reach [] s₁ q' → q.parent.size ≤ q'.parent.size →
      WEnds q' u' (W x c) fun v u'' t => u'' = u' ∧ Quiet q' t ∧ QueryVal s₁ t v) :
    WEnds q u (items.mapM fun x => do
      let ws ← (List.range (n x)).mapM fun c => W x c
      pure (x.2 ++ ws)) (fun ys u' t => u' = u ∧ Quiet q t ∧ ∀ y ∈ ys, ∀ v ∈ y, QueryVal s₁ t v) := by
  refine WEnds.mapList _ (fun ys u' t => u' = u ∧ Quiet q t ∧ ∀ y ∈ ys, ∀ v ∈ y, QueryVal s₁ t v)
    ⟨rfl,Quiet.refl _,by simp⟩ fun x m ys u' q' ⟨e',qq',hy⟩ => ?_
  subst u'
  refine WEnds.bind (WEnds.mapList _ (fun vs u'' t => u'' = u ∧ Quiet q' t ∧ ∀ v ∈ vs, QueryVal s₁ t v)
    ⟨rfl,Quiet.refl _,by simp⟩ fun c _ vs u'' t ⟨e'',qq'',hv⟩ => ?_) fun vs u5 q5 ⟨e5,qq5,hv5⟩ => ?_
  · subst u''
    have rt := reach_quiet (reach_quiet r qq') qq''
    refine (hw x m c t u rt (Nat.le_trans qq'.size qq''.size)).imp fun v u6 q6 ⟨e6,qq6,hv6⟩ => ⟨e6,qq''.trans qq6,
      fun v' m' => ?_⟩
    rcases List.mem_append.mp m' with m' | m'
    · exact (hv v' m').grow qq6.size
    · rw [List.mem_singleton.mp m']; exact hv6
  subst u5
  refine WEnds.pure ⟨rfl,qq'.trans qq5,fun y m' v mv => ?_⟩
  rcases List.mem_append.mp m' with m' | m'
  · exact (hy y m' v mv).grow qq5.size
  · rw [List.mem_singleton.mp m'] at mv
    rcases List.mem_append.mp mv with mv | mv
    · exact ((hi x m v mv).grow (Nat.le_trans qq'.size qq5.size))
    · exact hv5 v mv

/-- The query slots of a level are new values or zero, and their bit checks touch only the words of the first sample
and of the switched samples, which are new. -/
theorem queriesU_frame {s₁ s : Builder} {tr : Transcript} {first : Val} {level : Universal.Whir.Level}
    (r : Reach [] s₁ s) (g : Held s₁.parent.size tr) (hf : NewVal s₁.parent.size first) :
    WEnds s tr (Universal.Whir.queries first level) fun qs u t =>
      Frame s₁ s tr t u ∧ (∀ v ∈ qs, QueryVal s₁ t v) ∧ level.queries.length ≤ qs.length := by
  unfold Universal.Whir.queries
  dsimp only
  generalize (List.range' level.height.low level.counts.length).zip level.counts = heights
  refine WEnds.bind (WEnds.loop _ _ _ (fun _ ws u q => Frame s₁ s tr q u ∧ ∀ w ∈ ws, ∀ v ∈ w, QueryVal s₁ q v)
    ⟨.refl r g,by simp⟩ ?step) fun ws u q ⟨fq,hq⟩ => ?_
  case step =>
    rintro pre ⟨sel,i⟩ rest ws u q - ⟨fq,hq⟩
    dsimp only
    generalize heights.map (fun x => (min (i * (192 / x.1)) x.2, min ((i + 1) * (192 / x.1)) x.2)) = slots
    rw [ite_bind]
    refine WEnds.bind (P := fun sample u1 q1 => Frame s₁ q u q1 u1 ∧ NewVal s₁.parent.size sample) ?_ ?_
    · split
      · exact WEnds.pure ⟨.refl fq.reach fq.held,hf⟩
      · exact (switchedSample_held sel fq.reach fq.held).imp fun _ _ _ h => ⟨h.1,h.2.1⟩
    · rintro sample u1 q1 ⟨f1,ns⟩
      have r1 := f1.reach
      refine WEnds.bind (WEnds.liftE (P := fun ls q2 => Quiet q1 q2 ∧ ∀ w ∈ ls.toList, Fine [] s₁ w) ⟨fun h =>
        ⟨Val.limbs_quiet _ h r1.state.size,limbs_cellsP h r1.state (reach_closed r1) (newVal_cells ns fine_grows)⟩⟩)
        fun ls u2 q2 ⟨e2,qq2,fw⟩ => ?_
      subst u2
      have r2 := reach_quiet r1 qq2
      refine WEnds.bind (WEnds.mapList _ (fun bss u' q' => u' = u1 ∧ Reach [] s₁ q' ∧ q2.parent.size ≤ q'.parent.size ∧
        ∀ bs ∈ bss, ∀ b ∈ bs, QueryVal s₁ q' b) ⟨rfl,r2,Nat.le_refl _,by simp⟩ fun w m bss u' q' ⟨e',r',l',hb'⟩ => ?_)
        fun bss u3 q3 ⟨e3,r3,l3,hb3⟩ => ?_
      · subst u'
        refine WEnds.lift ⟨fun {bs q''} h => ?_⟩
        obtain ⟨rb,hbs⟩ := bits_reach h r'.state (List.mem_singleton.mpr rfl)
        refine ⟨rfl,reach_chain r' rb fun w' m' => ?_,Nat.le_trans l' rb.size,fun bs' m' b mb => ?_⟩
        · rw [List.mem_singleton.mp m']; exact fw w (List.mem_of_mem_take m)
        · rcases List.mem_append.mp m' with m' | m'
          · exact (hb' bs' m' b mb).grow rb.size
          · rw [List.mem_singleton.mp m'] at mb
            obtain ⟨w',rfl,lo,hi⟩ := hbs b mb
            exact queryVal_ofWord (Nat.le_trans r'.size lo) hi
      subst u3
      have hbits : ∀ b ∈ bss.flatten, QueryVal s₁ q3 b := fun b m =>
        let ⟨bs,mb,m'⟩ := List.mem_flatten.mp m; hb3 bs mb b m'
      have hw3 : ∀ w ∈ ws, ∀ v ∈ w, QueryVal s₁ q3 v := fun w m v mv =>
        (hq w m v mv).grow (Nat.le_trans f1.size (Nat.le_trans qq2.size l3))
      have window (pf : Array Val) (x : (Nat × Nat) × Nat × Nat) (c : Nat) (q' : Builder) (u' : Transcript)
          (hp : ∀ p ∈ pf, QueryVal s₁ q' p) (r' : Reach [] s₁ q') (l' : q3.parent.size ≤ q'.parent.size) :
          WEnds q' u' (match heights.length with
            | 1 => liftM (pack (List.take x.1.1 (List.drop (c * x.1.1) bss.flatten)) 0)
            | _ => do
              let d ← liftM (pf[c * x.1.1 + x.1.1]!.add pf[c * x.1.1]!)
              liftM (d.mul (Val.constant (gen ^ (c * x.1.1))⁻¹)))
            fun v u'' t => u'' = u' ∧ Quiet q' t ∧ QueryVal s₁ t v := by
        have hp' (i : Nat) : QueryVal s₁ q' pf[i]! :=
          (getElem!_mem_or pf i).elim (fun m => hp _ m) fun e => e ▸ queryVal_zero
        split
        · refine (WEnds.liftE ⟨fun {v t} h => ?_⟩).imp fun _ _ _ ⟨e,h⟩ => ⟨e,h⟩
          have qq := pack_quiet _ _ h r'.state.size
          obtain ⟨o,hc⟩ := pack_cells h r'.state
          refine ⟨qq,(CellsFrom.query (xs := []) (hc.elim .inl fun h => .inr (.inr h)) (qq.state r'.state) r'.size
            (by simp) o)⟩
        · refine WEnds.bind (WEnds.liftE ⟨fun h => add_from h r'.state⟩) fun d u5 q5 ⟨e5,fd,zd,qd⟩ => ?_
          subst u5
          refine (WEnds.liftE ⟨fun h => mul_from_const h (qd.state r'.state) rfl
            (by rw [zd,(hp' _).1,(hp' _).1]; exact add_zero 0)⟩).imp fun v u6 q6 ⟨e6,fv,zv,qv⟩ => ⟨e6,qd.trans qv,?_⟩
          have st6 := (qd.trans qv).state r'.state
          refine CellsFrom.query (fv.bind (xs := [pf[c * x.1.1 + x.1.1]!,pf[c * x.1.1]!]) (fun a ma => ?_) qv
            qd.size) st6 r'.size (fun a ma => ?_) zv
          · rw [List.mem_singleton.mp ma]; exact fd
          · rcases List.mem_cons.mp ma with rfl | ma
            · exact (hp' _).grow (qd.trans qv).size
            · rw [List.mem_singleton.mp ma]; exact (hp' _).grow (qd.trans qv).size
      rw [ite_bind_pure (heights.length > 1) (a := #[Val.constant 0])]
      refine WEnds.bind (P := fun pf u4 q4 => u4 = u1 ∧ Quiet q3 q4 ∧ ∀ p ∈ pf, QueryVal s₁ q4 p) ?_ ?_
      · split
        · refine WEnds.loop _ _ _ (fun _ pf u4 q4 => u4 = u1 ∧ Quiet q3 q4 ∧ ∀ p ∈ pf, QueryVal s₁ q4 p)
            ⟨rfl,Quiet.refl _,by simp [queryVal_zero]⟩ ?_
          rintro pre' x rest' pf u4 q4 hx ⟨e4,qq4,hp⟩
          subst u4
          have hb : QueryVal s₁ q4 x.1 := (hbits _ (List.mem_of_mem_take (List.fst_mem_of_mem_zipIdx
            (by rw [hx]; simp)))).grow qq4.size
          have st4 := qq4.state r3.state
          refine WEnds.bind (WEnds.liftE ⟨fun h => mul_from_const h st4 rfl hb.1⟩) fun m u5 q5 ⟨e5,fm,zm,qm⟩ => ?_
          subst u5
          have hp5 : QueryVal s₁ q5 pf[x.2]! :=
            ((getElem!_mem_or pf x.2).elim (fun m => hp _ m) fun e => e ▸ queryVal_zero).grow qm.size
          refine WEnds.bind (WEnds.liftE ⟨fun h => add_from h (qm.state st4)⟩) fun a u6 q6 ⟨e6,fa,za,qa⟩ => ?_
          subst u6
          refine WEnds.pure ⟨_,rfl,rfl,qq4.trans (qm.trans qa),fun p mp => ?_⟩
          have st6 := (qm.trans qa).state st4
          rcases Array.mem_push.mp mp with mp | rfl
          · exact (hp p mp).grow (qm.trans qa).size
          · refine CellsFrom.query (fa.bind (xs := [pf[x.2]!,x.1]) (fun c mc => ?_) qa qm.size) st6
              (Nat.le_trans r3.size qq4.size) (fun c mc => ?_) (by rw [za,hp5.1,zm]; exact add_zero 0)
            · rcases List.mem_cons.mp mc with rfl | mc
              · exact .self (by simp)
              · rw [List.mem_singleton.mp mc]
                exact fm.bind (fun c' mc' => by rw [List.mem_singleton.mp mc']; exact .self (by simp)) qm
                  (Nat.le_refl _)
            · simp only [List.mem_cons,List.not_mem_nil,or_false] at mc
              rcases mc with rfl | rfl
              · exact hp5.grow qa.size
              · exact (hb.grow qm.size).grow qa.size
        · exact WEnds.pure ⟨rfl,Quiet.refl _,by simp [queryVal_zero]⟩
      rintro pf u4 q4 ⟨e4,qq4,hp⟩
      subst u4
      have r4 := reach_quiet r3 qq4
      refine WEnds.bind (windows_frame (n := fun x => x.1.2.2 - x.1.2.1) r4 (fun x mx v mv => ?_)
        fun x _ c q' u' r' l' => window pf x.1 c q' u' (fun p m => (hp p m).grow l') r' (Nat.le_trans qq4.size l'))
        fun ys u5 q5 ⟨e5,qq5,h5⟩ => ?_
      · exact (hw3 x.2 (List.of_mem_zip mx).2 v mv).grow qq4.size
      · subst u5
        exact WEnds.pure ⟨_,rfl,fq.trans ⟨reach_quiet r4 qq5,Nat.le_trans f1.size (Nat.le_trans qq2.size
          (Nat.le_trans l3 (qq4.trans qq5).size)),f1.held,f1.calm⟩,h5⟩
  have slot (j : Nat) (q' : Builder) (h : ∀ w ∈ ws, ∀ v ∈ w, QueryVal s₁ q' v) :
      ∀ v ∈ ws.map fun w => w.getD j (.constant 0), QueryVal s₁ q' v := fun v m => by
    obtain ⟨w,mw,rfl⟩ := List.mem_map.mp m
    exact (getD_mem_or w j _).elim (h w mw _) fun e => by rw [e]; exact queryVal_zero
  have rq := fq.reach
  refine WEnds.bind (WEnds.liftE ⟨fun h => select_from h rq.state fun a m => (slot 0 q hq a m).1⟩)
    fun f u1 q1 ⟨e1,ff,zf',qf⟩ => ?_
  subst u1
  have st1 := qf.state rq.state
  have hf' : QueryVal s₁ q1 f := ff.query st1 rq.size (fun a m => (slot 0 q hq a m).grow qf.size) zf'
  refine WEnds.bind (WEnds.and (WEnds.mapList _ (fun vs u' t => u' = u ∧ Quiet q1 t ∧ ∀ v ∈ vs, QueryVal s₁ t v)
    ⟨rfl,Quiet.refl _,by simp⟩ fun x _ vs u' t ⟨e',qt,hv⟩ => ?_) (WEnds.mapM_length _ _))
    fun rest u2 q2 ⟨⟨e2,q12,hr⟩,len⟩ => ?_
  · subst u'
    have hq' := fun w m v mv => (hq w m v mv).grow (qf.trans qt).size
    refine WEnds.bind (WEnds.liftE ⟨fun h => select_from h (qt.state st1) fun a m => (slot x.2 t hq' a m).1⟩)
      fun a u3 q3 ⟨e3,fa,za,qa⟩ => ?_
    subst u3
    have st3 := (qt.trans qa).state st1
    have ha : QueryVal s₁ q3 a := fa.query st3 (Nat.le_trans rq.size (qf.trans qt).size)
      (fun b m => (slot x.2 t hq' b m).grow qa.size) za
    refine (WEnds.liftE ⟨fun h => mux_from h st3 za hf'.1⟩).imp fun v u4 q4 ⟨e4,fv,zv,qv⟩ =>
      ⟨e4,qt.trans (qa.trans qv),fun v' m' => ?_⟩
    rcases List.mem_append.mp m' with m' | m'
    · exact (hv v' m').grow (qa.trans qv).size
    · rw [List.mem_singleton.mp m']
      refine fv.query (qv.state st3) (Nat.le_trans rq.size (qf.trans (qt.trans qa)).size) (fun b m => ?_) zv
      rcases List.mem_cons.mp m with rfl | m
      · exact ha.grow qv.size
      · rw [List.mem_singleton.mp m]; exact hf'.grow (qt.trans (qa.trans qv)).size
  · subst u2
    refine WEnds.pure ⟨(fq.quiet qf).quiet q12,fun v m => ?_,by simp [len]; omega⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact hf'.grow q12.size
    · exact hr v m

end VerifierCircuit.Proof.Pins
