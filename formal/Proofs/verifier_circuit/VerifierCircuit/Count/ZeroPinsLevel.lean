module

public import VerifierCircuit.Count.ZeroPinsKeeps
public import VerifierCircuit.Count.ZeroPinsOpen
import Batteries.Control.Lemmas

/-! # The class of word 0 through a WHIR level

The residual cells are alone before the first query sample. The row values are either all zero or all
fresh triples, so a level either keeps the old sums or gives each slot three nonzero alone words.
-/

@[expose] public section

namespace VerifierCircuit.Count

open LeanVM.Parameters Spec.VerifierCircuit Proof Proof.Pins Proof.Pins.Whir
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

section
variable {s t : Builder} {tr : Transcript}

private theorem switched_value {α : Type} [Mux α] {sel : Val} {keep : α} {step : Walk α}
    (R : α → Builder → Prop)
    (body : ∀ u, u.sponge = tr.sponge → WEnds s u step fun y _ c => PinState c ∧ R y c)
    (mix : sel ≠ .constant 1 → sel ≠ .constant 0 → ∀ y c d, PinState c → R y c → Quiet c d →
      Ends d (Mux.mux y sel keep) R) :
    WEnds s tr (Transcript.switched sel keep step) fun x _ t => x = keep ∧ t = s ∨ R x t := by
  refine ⟨fun {x u t} run => ?_⟩
  by_cases one : sel = .constant 1
  · subst one; rw [switched_one] at run; exact .inr ((body tr rfl).run run).2
  by_cases zero : sel = .constant 0
  · subst zero; rw [switched_zero] at run; cases run; exact .inl ⟨rfl,rfl⟩
  obtain ⟨y,v,c,sp,d,hr,hs,ho,_⟩ := switched_run one zero run
  obtain ⟨u',_,h,e,_⟩ := readIf_step hr
  obtain ⟨st,hy⟩ := (body u' e).run h
  exact .inr ((mix one zero y c d st hy (Mux.sponge_quiet _ _ _ hs st.size)).run ho)

private theorem blocks_lone (blocks : List Val) (st : PinState s) :
    WEnds s tr (blocks.mapM fun block =>
      Transcript.switched block (List.replicate 4 (Val.constant 0)) (Transcript.nextScalars 4))
      fun rs _ t => Quiet s t ∧ ∀ v ∈ rs.flatten, v.offset = 0 ∧ Lone t v := by
  refine WEnds.mapList _ _ ⟨Quiet.refl _,by simp⟩ fun sel _ rs u q ⟨qq,old⟩ => ?_
  have sq := qq.state st
  have quiet := switched_quiet sel (List.replicate 4 (Val.constant 0)) (Transcript.nextScalars_quiet 4)
    fun _ => Mux.list_quiet (fun _ _ => Mux.val_quiet _ _ _) _ _
  refine (WEnds.and (WEnds.quiet quiet sq.size fun _ _ _ h => h)
    (switched_value (fun vs t => ∀ v ∈ vs, v.offset = 0 ∧ Lone t v) ?_ ?_)).imp ?_
  · intro u' _
    refine ⟨fun {vs _ t} h => ?_⟩
    obtain ⟨ns,rfl,_,_,hn,qt,_⟩ := Front.nextScalars_run h sq
    refine ⟨qt.state sq,fun v m => ?_⟩
    obtain ⟨n,mn,rfl⟩ := List.mem_map.mp m
    exact ⟨rfl,.inr ⟨_,rfl,(hn n mn).2.2⟩⟩
  · intro one zero y c d sc hy qd
    refine ⟨fun h => ?_⟩
    obtain ⟨_,_,hx,_⟩ := Mux.list_zero h (qd.state sc) one zero (fun v m => (hy v m).1)
      fun _ m => List.eq_of_mem_replicate m
    exact fun v m => ⟨(hx v m).1,(hx v m).2.1⟩
  · rintro vs _ t ⟨qt,h⟩
    refine ⟨qq.trans qt,fun v m => ?_⟩
    rw [List.flatten_append,List.flatten_singleton] at m
    rcases List.mem_append.mp m with m | m
    · exact ⟨(old v m).1,(old v m).2.quiet qt⟩
    rcases h with ⟨rfl,_⟩ | h
    · rw [List.eq_of_mem_replicate m]; exact ⟨rfl,.inl rfl⟩
    · exact h v m

-- The query checks may touch the first sample. Start their reach after the residual is allocated.
private def BeforeSample (s : Builder) (p : List Val × Val) (t : Builder) : Prop :=
  ∃ b, Reach [] s b ∧ Reach [] b t ∧ (∀ v ∈ p.1, v.offset = 0 ∧ Lone b v) ∧
    NewVal b.parent.size p.2 ∧ p.2.offset = 0

private theorem lastBranch_lone (slot : Universal.Whir.Level) (st : PinState s) (zero : ZeroPins s)
    (g : tr.sponge.ground = none) :
    WEnds s tr (Transcript.switched slot.last
      (List.replicate (4 * slot.blocks.length) (Val.constant 0), Val.constant 0) do
        let residual ← slot.blocks.mapM fun block =>
          Transcript.switched block (List.replicate 4 (Val.constant 0)) (Transcript.nextScalars 4)
        Transcript.grindCheckIf slot.last LeanVM.Parameters.Whir.queryGrindingBits
        return (residual.flatten, ← Transcript.sample))
      fun p u t => u.sponge.ground = none ∧ ZeroPins t ∧ BeforeSample s p t := by
  refine (WEnds.and (lastBranch_frame slot (Reach.refl st) g) (switched_value
    (fun p t => ZeroPins t ∧ BeforeSample s p t) ?_ ?_)).imp ?_
  · intro tr' e
    refine WEnds.bind (WEnds.and (blocks_frame slot.blocks (Reach.refl st) (e ▸ g))
      (blocks_lone _ st)) fun rs u b ⟨⟨f,_⟩,qb,hr⟩ => ?_
    refine WEnds.bind (WEnds.and (grindCheckIf_held _ _ (Reach.refl f.reach.state) (f.calm (e ▸ g)))
      ((grindCheckIf_keeps _ _).wends f.reach.state (zero.quiet st qb))) fun _ _ _ ⟨⟨r,_,hg⟩,_,zr⟩ => ?_
    refine WEnds.bind (sample_held r.state hg r.size) fun x _ t ⟨q,hx,z,_⟩ => ?_
    exact WEnds.pure ⟨q.state r.state,zr.quiet r.state q,b,f.reach,reach_quiet r q,hr,hx,z⟩
  · rintro one zero y c d sc ⟨zc,b,rb,rc,hr,_,z⟩ qd
    refine ⟨fun {x t} run => ?_⟩
    change (do return (← Mux.mux y.1 slot.last _,← Mux.mux y.2 slot.last _) : Build _).run d = _ at run
    obtain ⟨a,q,ha,run⟩ := Front.build_bind run
    obtain ⟨v,w,hv,run⟩ := Front.build_bind run
    cases run
    obtain ⟨qa,_,hrows,_⟩ := Mux.list_zero ha (qd.state sc) one zero (fun v m => (hr v m).1)
      fun _ m => List.eq_of_mem_replicate m
    have rq := reach_quiet (rb.trans rc) (qd.trans qa)
    obtain ⟨zv,qv,h⟩ := mux_zero_new hv rq.state one zero z
    refine ⟨zc.quiet sc (qd.trans (qa.trans qv)),q,rq,.of_quiet qv rq.state,
      fun a m => ⟨(hrows a m).1,(hrows a m).2.1⟩,?_,zv⟩
    exact h.elim (fun n _ hx => by rw [n] at hx; cases hx) (·.2)
  · rintro p u t ⟨⟨f,_⟩,hp⟩
    refine ⟨f.calm g,?_⟩
    rcases hp with ⟨rfl,rfl⟩ | h
    · refine ⟨zero,_,.refl st,.refl st,fun v m => ?_,newVal_zero,rfl⟩
      rw [List.eq_of_mem_replicate m]; exact ⟨rfl,.inl rfl⟩
    · exact h

private theorem opened_full {vs : List Val} (h : OpenedValues s t vs) :
    ∀ v ∈ vs, FullFrom s.parent.size t v := by
  obtain ⟨lo,m,hlo,rfl,hal⟩ := h
  intro v hv
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hv
  have al := hal k (List.mem_range.mp hk)
  refine ⟨Front.trip (lo + 6 * k + 3),rfl,Front.trip_alone (al 0 (by decide)) (al 1 (by decide))
    (al 2 (by decide)),fun i => ?_⟩
  match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => simp [Front.trip]; omega

private theorem mux_rows {sel : Val} {on off vs : List Val} {n : Nat}
    (run : (Mux.mux on sel off).run s = some (vs,t)) (st : PinState s)
    (one : sel ≠ .constant 1) (zero : sel ≠ .constant 0) (pos : 0 < n)
    (hon : ∀ a ∈ on, FullFrom n s a) (hoff : ∀ b ∈ off, b = .constant 0) :
    ∀ v ∈ vs, FullFrom n t v := by
  change (do guard (on.length = off.length); (on.zip off).mapM fun (a,b) => Mux.mux a sel b : Build _).run s = _
    at run
  obtain ⟨_,q,hg,h⟩ := Front.build_bind run
  obtain ⟨_,rfl⟩ := (Ends.guard (s := s)).run hg
  refine ((Ends.mapList (R := fun v t => FullFrom n t v) (fun q h => h.quiet q) ?_).run h).2.2
  rintro ⟨a,b⟩ m u qu
  obtain ⟨ma,mb⟩ := List.of_mem_zip m
  obtain rfl := hoff b mb
  refine ⟨fun hv => ⟨Mux.val_quiet _ _ _ hv (qu.values st.size),?_⟩⟩
  obtain ⟨_,_,al,lo⟩ := hon a ma
  have le := Nat.le_of_lt (Nat.lt_of_le_of_lt (lo 0) (Front.AloneCells.bound al st 0))
  exact mux_full hv (qu.state st) zero one ((hon a ma).quiet qu) (fun _ h => by cases h) pos (Nat.le_trans le qu.size)

private theorem rows_full {s₁ : Builder} {pool : Universal.Merkle.openings.Pool}
    {tree : Universal.Merkle.Tree} {positions : List Val}
    {rowWords : OneHot} {fold : List Word → Build Val}
    (r : Reach [] s₁ s) (g : Held s₁.parent.size tr) (hfold : ∀ ws, Quietly (fold ws))
    (hq : ∀ v ∈ positions, QueryVal s₁ s v) (z : ZeroPins s) :
    WEnds s tr (Universal.Whir.rows Universal.Merkle.openings pool tree positions rowWords fold) fun p _ t =>
      ZeroPins t ∧ Reach [] s₁ t ∧ s.parent.size ≤ t.parent.size ∧
        ((∀ v ∈ p.1, FullFrom s.parent.size t v) ∨ ∀ v ∈ p.1, v = .constant 0) := by
  have zeros : ∀ v ∈ positions.map (fun _ => Val.constant 0), v = .constant 0 := by simp
  have keeps := WalkKeeps.switched tree.active (positions.map fun _ => Val.constant 0,pool)
    (open_keeps pool tree positions rowWords fold hfold)
    fun _ => Mux.prod_quiet (Mux.list_quiet (fun _ _ => Mux.val_quiet _ _ _)) (fun _ _ => Quietly.pure _) _ _
  refine (WEnds.and (keeps.wends r.state z) (WEnds.and (rows_frame poolOpeningsPins r g hfold hq)
    (switched_value (fun (p : List Val × Universal.Merkle.openings.Pool) t =>
      ∀ v ∈ p.1, FullFrom s.parent.size t v) ?_ ?_))).imp ?_
  · intro u _
    exact (poolOpeningsPins.open _ _ _ _ _ r.state hfold (fun v m => QueryVal.below (hq v m) r.state)).imp
      fun _ _ _ ⟨rt,_,h,_⟩ => ⟨rt.state,opened_full h⟩
  · intro one zero y c d sc hy qd
    refine ⟨fun {p t} run => ?_⟩
    change (do return (← Mux.mux y.1 tree.active _,← Mux.mux y.2 tree.active _) : Build _).run d = _ at run
    obtain ⟨a,q,ha,run⟩ := Front.build_bind run
    cases run
    have pos := Nat.lt_trans Nat.zero_lt_one r.state.base
    exact mux_rows ha (qd.state sc) one zero pos (fun a m => (hy a m).quiet qd) zeros
  · rintro p u t ⟨⟨_,zt⟩,⟨f,_⟩,h⟩
    exact ⟨zt,f.reach,f.size,h.symm.imp_right fun ⟨e,_⟩ => e ▸ zeros⟩

private theorem sum_keep {last row old p v : Val} {q : Builder}
    (hp : (last.mul row).run s = some (p,q)) (hv : (old.add p).run q = some (v,t))
    (off : last = .constant 0 ∨ row = .constant 0) : v = old := by
  have h : p = .constant 0 := by
    rcases off with rfl | rfl
    · rcases row with ⟨_ | _,_⟩ <;> simp [Val.mul,Val.constant,Val.scale] at hp <;> exact hp.1.symm
    · rcases last with ⟨_ | _,_⟩ <;> simp [Val.mul,Val.constant,Val.scale] at hp <;> exact hp.1.symm
  subst p
  rw [(add_none_right hv rfl).1]
  simp [Val.constant]

private theorem sum_full {last row old p v : Val} {q : Builder} {n : Nat}
    (hp : (last.mul row).run s = some (p,q)) (hv : (old.add p).run q = some (v,t)) (st : PinState s)
    (pos : 0 < n) (le : n ≤ s.parent.size) (hold : Below n old)
    (on : last ≠ .constant 0) (hrow : FullFrom n s row) : Full t v := by
  have prod : FullFrom n q p := by
    by_cases one : last = .constant 1
    · subst last
      obtain ⟨y,hy,al,lo⟩ := hrow
      rcases mul_none_left hp rfl with ⟨e,_⟩ | ⟨x,hx,hs⟩
      · rw [hy] at e; cases e
      rw [hy] at hx; cases hx
      obtain ⟨rfl,rfl⟩ := Front.scale_one hs
      exact ⟨y,rfl,al,lo⟩
    exact (mul_full hp st hrow on one pos).mono le
  obtain ⟨y,hy,al,lo⟩ := prod
  cases hc : old.cells with
  | none =>
    obtain ⟨rfl,rfl⟩ := add_none_left hv hc
    exact FullFrom.full ⟨y,hy,al,lo⟩ pos
  | some x =>
    rcases Front.add_run hv hc hy with ⟨rfl,_⟩ | ⟨_,d,hd,e⟩
    · exact absurd (lo 0) (Nat.not_le_of_lt (hold _ (by simp [cellWords,hc])))
    have ny := inK_false (x := y) (Nat.ne_of_gt (Nat.lt_of_lt_of_le pos (lo 1)))
    have sq := (Val.mul_quiet _ _ hp st.size).state st
    obtain ⟨ad,ld⟩ := gate_full hd sq (by simp [ny])
    exact FullFrom.full ⟨d,e,ad,ld⟩ (Nat.lt_trans Nat.zero_lt_one sq.base)

private theorem residual_sums {xs ys : List Val} {q : Builder} (st : PinState s) (sq : Quiet s q)
    (hx : ∀ x ∈ xs, Lone s x) (hy : ∀ y ∈ ys, Lone s y) :
    WEnds q tr ((xs.zip ys).mapM fun p => liftM (p.1.add p.2)) fun rs _ t =>
      Quiet s t ∧ ∀ v ∈ rs ++ xs.drop ys.length, Lone t v := by
  refine WEnds.mapList _ (fun rs _ t => Quiet s t ∧ ∀ v ∈ rs ++ xs.drop ys.length, Lone t v)
    ⟨sq,fun v m => (hx v (List.mem_of_mem_drop (by simpa using m))).quiet sq⟩ ?_
  rintro p mp rs _ t ⟨qt,prev⟩
  obtain ⟨m₁,m₂⟩ := List.of_mem_zip mp
  refine WEnds.lift ⟨fun {w u} h => ?_⟩
  obtain ⟨fromCells,_,qu⟩ := add_from h (qt.state st)
  have q := qt.trans qu
  refine ⟨q,fun v m => ?_⟩
  rcases List.mem_append.mp m with m | m
  · rcases List.mem_append.mp m with m | m
    · exact (prev v (List.mem_append_left _ m)).quiet qu
    rw [List.mem_singleton.mp m]
    refine fromCells.lone fun a ma => ?_
    rcases List.mem_cons.mp ma with rfl | ma
    · exact (hx _ m₁).quiet q
    · rw [List.mem_singleton.mp ma]; exact (hy _ m₂).quiet q
  · exact (prev v (List.mem_append_right _ m)).quiet qu

-- The level frame keeps the cells alone. The loop only needs to record which sums have three nonzero limbs.
private def FromRows (old vs : List Val) : Prop :=
  vs ⊆ old ∨ ∀ v ∈ vs, ∃ t, Full t v

private theorem tail_rows {state : Universal.Whir.FoldState} {last : Val} {rows : List Val}
    {claim : Val} {root : Digest} {folds : List Val} {glued : List Spec.VerifierCircuit.Whir.Glued}
    {pool : Universal.Merkle.openings.Pool} {residual : List Val} {q : Builder}
    {normalized : List (List Val)} {n : Nat} (st : PinState s) (pos : 0 < n) (le : n ≤ s.parent.size)
    (old : ∀ v ∈ state.values, Below n v)
    (fresh : (∀ v ∈ rows, FullFrom n s v) ∨ ∀ v ∈ rows, v = .constant 0)
    (hr : ResidualAlone s state) (hnew : ∀ v ∈ residual, Lone s v) (z : ZeroPins s) (sq : Quiet s q) :
    WEnds q tr (do
      let rs ← (state.residual.zip residual).mapM fun x => liftM (x.1.add x.2)
      let sums ← forIn (state.values.zip state.normalized).zipIdx (#[] : Array (Val × List Val)) fun x sums => do
        let v ← liftM rows[if x.2 < rows.length then x.2 else 0]?
        let v ← liftM (last.mul v)
        let sum ← liftM (x.1.1.add v)
        let xs ← liftM normalized[if x.2 < rows.length then x.2 else 0]?
        let cs ← (x.1.2.zip xs).mapM fun x => do
          let p ← liftM (last.mul x.2)
          liftM (x.1.add p)
        pure (ForInStep.yield (sums.push (sum, cs ++ x.1.2.drop xs.length)))
      pure ((⟨claim, root, folds, glued, rs ++ state.residual.drop residual.length, sums.toList.map (·.1),
        sums.toList.map (·.2)⟩ : Universal.Whir.FoldState), pool))
      fun r _ t => ZeroPins t ∧ FromRows state.values r.1.values ∧ ResidualAlone t r.1 := by
  refine WEnds.bind (residual_sums st sq hr hnew) fun rs _ c ⟨sc,hrs⟩ => ?_
  let off := last = .constant 0 ∨ ∀ v ∈ rows, v = .constant 0
  let R := fun v => (off → v ∈ state.values) ∧ (¬off → ∃ t, Full t v)
  refine WEnds.bind (WEnds.loop _ _ _ (fun _ (sums : Array (Val × List Val)) _ q => Quiet c q ∧
    ∀ p ∈ sums.toList, R p.1) ⟨Quiet.refl _,by simp⟩ ?step) ?fin
  case fin =>
    rintro sums _ t ⟨q,h⟩
    refine WEnds.pure ⟨z.quiet st (sc.trans q),?_,fun v m => (hrs v m).quiet q⟩
    have hs : ∀ v ∈ sums.toList.map (·.1), R v := by
      intro v m
      obtain ⟨p,mp,rfl⟩ := List.mem_map.mp m
      exact h p mp
    by_cases e : off
    · exact .inl fun _ m => (hs _ m).1 e
    · exact .inr fun v m => (hs v m).2 e
  case step =>
    rintro pre ⟨⟨a,coords⟩,j⟩ rest sums u q hxs ⟨cq,prev⟩
    have qq := sc.trans cq
    have ma : a ∈ state.values := (List.of_mem_zip (List.mem_of_getElem? (zipIdx_split hxs).2)).1
    dsimp only
    refine WEnds.bind (WEnds.option _) fun b _ _ ⟨hb,_,e⟩ => ?_
    subst e
    have mb := List.mem_of_getElem? hb
    refine WEnds.bind (WEnds.liftE ⟨fun h => h⟩) fun p _ q₁ ⟨_,hp⟩ => ?_
    refine WEnds.bind (WEnds.liftE ⟨fun h => h⟩) fun v _ q₂ ⟨_,hv⟩ => ?_
    have q₁' := cq.trans (Val.mul_quiet _ _ hp (qq.values st.size))
    have q₂' := q₁'.trans (Val.add_quiet _ _ hv (q₁'.values (sc.values st.size)))
    have h : R v := by
      constructor
      · intro e
        rw [sum_keep hp hv (e.imp_right fun z => z b mb)]
        exact ma
      · intro e
        exact ⟨q₂,sum_full hp hv (qq.state st) pos (Nat.le_trans le qq.size) (old a ma)
          (fun z => e (.inl z)) (((fresh.resolve_right (fun z => e (.inr z))) b mb).quiet qq)⟩
    refine WEnds.bind (WEnds.option _) fun xs _ _ ⟨_,_,e⟩ => ?_
    subst e
    refine WEnds.bind (WEnds.quiet (by repeat quiet_step) (q₂'.values (sc.values st.size)) fun _ _ _ h => h)
      fun cs _ _ q₃ => WEnds.pure ⟨_,rfl,q₂'.trans q₃,?_⟩
    intro p m
    rw [Array.toList_push,List.mem_append,List.mem_singleton] at m
    rcases m with m | rfl
    · exact prev p m
    · exact h

private theorem quiet_bind {α β : Type} {f : Walk α} {k : α → Walk β} {P : β → Transcript → Builder → Prop}
    (st : PinState s) (q : Quiet s t) (hf : WalkQuietly f)
    (h : ∀ x u b, Quiet s b → WEnds b u (k x) P) : WEnds t tr (f >>= k) P :=
  WEnds.bind (WEnds.quiet hf (q.values st.size) fun _ _ _ qt => q.trans qt) h

private theorem level_rows {state : Universal.Whir.FoldState} {pool : Universal.Merkle.openings.Pool}
    {ladder : Universal.Whir.Ladder} {level : Nat} (inv : FoldPins s state) (z : ZeroPins s)
    (g : tr.sponge.ground = none) (sel : ∀ l, ladder.levels[level]? = some l → Below s.parent.size l.active)
    (residual : ResidualAlone s state) :
    WEnds s tr (state.level Universal.Merkle.openings pool ladder level) fun r _ t =>
      ZeroPins t ∧ FromRows state.values r.1.values ∧ ResidualAlone t r.1 := by
  unfold Universal.Whir.FoldState.level
  refine WEnds.bind (WEnds.option _) fun top _ _ ⟨_,rfl,rfl⟩ => ?_
  refine WEnds.bind (WEnds.option _) fun slot _ _ ⟨hslot,rfl,rfl⟩ => ?_
  refine WEnds.bind (WEnds.option _) fun count _ _ ⟨_,rfl,rfl⟩ => ?_
  refine WEnds.bind (foldRounds_frame inv.state g (sel slot hslot) inv.claim) fun acc u₁ t₁ ⟨q₁,g₁,_⟩ => ?_
  refine WEnds.bind (lastBranch_lone slot (q₁.state inv.state) (z.quiet inv.state q₁) g₁)
    fun p₂ u₂ t₂ ⟨g₂,z₂,b,rb,r₂,hr,hf⟩ => ?_
  refine WEnds.bind (WEnds.and (nextBranch_frame slot state.root r₂ g₂ hf)
    (WalkKeeps.wends ?keeps r₂.state z₂)) fun p₃ u₃ t₃ ⟨⟨f₃,⟨hf₃,_⟩,_⟩,_,z₃⟩ => ?_
  case keeps =>
    refine WalkKeeps.switched _ _ ?_ fun _ => by repeat first | apply Mux.prod_quiet | apply Mux.list_quiet | quiet_step
    refine WalkKeeps.bind (WalkQuietly.keeps Transcript.nextDigest_quiet) fun _ =>
      WalkKeeps.bind (WalkQuietly.keeps (WalkQuietly.list _ fun _ =>
        switched_quiet _ _ Transcript.sample_quiet fun _ => Mux.val_quiet _ _ _)) fun _ =>
      WalkKeeps.bind (WalkQuietly.keeps Transcript.nextScalar_quiet) fun _ =>
      WalkKeeps.bind (grindCheckIf_keeps _ _) fun _ => WalkQuietly.keeps (by repeat quiet_step)
  refine WEnds.bind (WEnds.and (queriesU_frame f₃.reach f₃.held hf₃)
    ((queries_keeps _ _).wends f₃.reach.state z₃)) fun positions u₄ t₄ ⟨⟨f₄,hq,_⟩,_,z₄⟩ => ?_
  rw [ite_bind (level = 0)]
  refine WEnds.bind (P := fun _ u t => u = u₄ ∧ ZeroPins t ∧ Reach [] b t ∧ t₄.parent.size ≤ t.parent.size) ?_
    fun rowWords _ t₅ ⟨e,z₅,r₅,l₅⟩ => ?_
  · split
    · exact WEnds.pure ⟨rfl,z₄,f₄.reach,Nat.le_refl _⟩
    · refine WEnds.liftE ⟨fun {o t} h => ?_⟩
      obtain ⟨r,l,_⟩ := Front.oneHot_steps _ _ _ o t h f₄.reach
      exact ⟨(oneHot_keeps _ h f₄.reach.state z₄).2,r,l⟩
  subst e
  refine WEnds.bind (WEnds.liftE (Ends.quiet (eqKernel_quiet _) r₅.state.size fun _ _ h => h))
    fun eq _ _ ⟨e,q₆⟩ => ?_
  subst e
  refine WEnds.bind (WEnds.and (switchedSample_calm slot.next (reach_quiet r₅ q₆) (f₄.calm (f₃.calm g₂)))
    (WEnds.quiet (switched_quiet _ _ Transcript.sample_quiet fun _ => Mux.val_quiet _ _ _)
      (q₆.values r₅.state.size) fun _ _ _ h => h)) fun lam u₇ t₇ ⟨⟨f₇,_⟩,q₇⟩ => ?_
  have weights : Quietly (Universal.Whir.levelWeights level rowWords eq) := by
    unfold Universal.Whir.levelWeights OneHot.mask
    repeat quiet_step
  refine WEnds.bind (WEnds.liftE (Ends.quiet weights f₇.reach.state.size fun _ _ h => h))
    fun factors _ tw ⟨e,qw⟩ => ?_
  subst e
  have fw := f₇.quiet qw
  have q₅w := q₆.trans (q₇.trans qw)
  have lw := Nat.le_trans l₅ q₅w.size
  refine WEnds.bind (rows_full fw.reach fw.held (fun ws => ?_) (fun v m => (hq v m).grow lw)
    (z₅.quiet r₅.state q₅w)) fun p₈ u₈ t₈ ⟨z₈,r₈,l₈,fresh⟩ => ?_
  · dsimp only
    split
    · exact Quietly.bind (Quietly.pure _) fun _ => dot_quiet _ _
    · exact Quietly.bind (Quietly.list _ fun g => by split <;> repeat quiet_step) fun _ => dot_quiet _ _
  have r := (Reach.of_quiet q₁ inv.state).trans rb
  have old : ∀ v ∈ state.values, Below tw.parent.size v := fun v m =>
    (Lone.below (inv.values v m).2 inv.state).grow (Nat.le_trans r.size fw.reach.size)
  have hr' : ResidualAlone t₈ state := fun v m => lone_reach (residual v m) (r.trans r₈)
  have hn : ∀ v ∈ p₂.1, Lone t₈ v := fun v m => lone_reach (hr v m).2 r₈
  have pos := Nat.lt_trans Nat.zero_lt_one fw.reach.state.base
  have st := r₈.state
  refine quiet_bind st (.refl _) (by repeat quiet_step) fun normalized _ _ q₉ => ?_
  split
  case' isTrue => iterate 7 refine quiet_bind st (by assumption) (by repeat quiet_step) fun _ _ _ _ => ?_
  all_goals exact tail_rows st pos l₈ old fresh hr' hn z₈ (by assumption)

private theorem FromRows.values {a b : Universal.Whir.FoldState} (h : FromRows a.values b.values)
    (old : ValuesFull s a) (inv : FoldPins t b) : ValuesFull t b := by
  have restore (v : Val) (m : v ∈ b.values) {q : Builder} (hv : Full q v) : Full t v := by
    refine hv.of_alone ((inv.values v m).2.resolve_left ?_)
    obtain ⟨x,hx,_⟩ := hv
    rw [hx]; simp
  rcases h with sub | fresh
  · exact old.imp (fun h v m => restore v m (h v (sub m))) fun h v m => h v (sub m)
  · exact .inl fun v m => (fresh v m).elim fun _ hv => restore v m hv

end

/-- A WHIR level keeps the pin at zero, the uniform shape of the value slots and the alone residual cells. -/
theorem levelU_zero {s : Builder} {tr : Transcript} {state : Universal.Whir.FoldState}
    {pool : Universal.Merkle.openings.Pool} {ladder : Universal.Whir.Ladder} {level : Nat} (inv : FoldPins s state)
    (zero : ZeroPins s) (g : tr.sponge.ground = none)
    (sel : ∀ l, ladder.levels[level]? = some l → Below s.parent.size l.active ∧ ∀ m ∈ l.queries, Below s.parent.size m)
    (slots : ∀ l, ladder.levels[level]? = some l → l.last = .constant 1 → state.values.length ≤ l.queries.length)
    (values : ValuesFull s state) (residual : ResidualAlone s state) :
    WEnds s tr (state.level Universal.Merkle.openings pool ladder level) fun r _ t =>
      ZeroPins t ∧ ValuesFull t r.1 ∧ ResidualAlone t r.1 := by
  refine (WEnds.and (levelU_frame poolOpeningsPins inv g sel slots)
    (level_rows inv zero g (fun l h => (sel l h).1) residual)).imp ?_
  exact fun _ _ _ ⟨⟨fp,_⟩,z,rows,hr⟩ => ⟨z,rows.values values fp,hr⟩

end VerifierCircuit.Count
