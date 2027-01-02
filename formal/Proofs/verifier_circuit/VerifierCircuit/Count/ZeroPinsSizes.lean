module

public import VerifierCircuit.Count.ZeroPinsOneHot
public import VerifierCircuit.Count.ZeroPinsPlacements
public import VerifierCircuit.Count.ZeroPinsPower
public import VerifierCircuit.Count.ZeroPinsRowCount
public import VerifierCircuit.Count.ZeroPinsStacking
public import VerifierCircuit.Proof.SizesUAnnouncedFactsK
import Batteries.Control.Lemmas

/-! # The copy class of word 0 through the announced sizes

`readAnnounced` keeps `ZeroPins`: the checks of the announced memory log and inverse rate have a transcript read as
one side, and the one-hots, the row counts and the stacking keep it.
-/

@[expose] public section

namespace VerifierCircuit.Count

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal Proof Proof.Pins Proof.Pins.Front
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The entries of a one-hot are in the base field, with a first limb that is not word 0. -/
theorem oneHot_power {s t : Builder} {low high value : Nat} {o : OneHot}
    (run : (OneHot.new low high value).run s = some (o,t)) (st : PinState s) : ∀ x ∈ o.entries, PlacementPower x := by
  have inK := ((OneHot.new_inK low high value).run st.zero run).2
  intro x mx
  obtain ⟨up,c1,c2⟩ := inK x mx
  have base : ∀ e : E, e.c1 = 0 → e.c2 = 0 → e = ofK e.c0 := fun ⟨a,b,c⟩ h1 h2 => by
    simp only at h1 h2; subst h1; subst h2; rfl
  refine ⟨⟨x.offset.c0,base _ c1 c2⟩,fun d hd => ?_⟩
  refine ⟨?_,(up d hd).1,(up d hd).2⟩
  unfold OneHot.new at run
  dsimp only at run
  obtain ⟨_,u1,g1,run1⟩ := build_bind run
  obtain ⟨-,rfl⟩ := guard_run g1
  obtain ⟨_,u2,g2,run2⟩ := build_bind run1
  obtain ⟨-,rfl⟩ := guard_run g2
  obtain ⟨bits,u3,hb,run3⟩ := build_bind run2
  obtain ⟨r3,info⟩ := booleans_reach (old := []) hb st
  obtain ⟨es,u4,he,run4⟩ := build_bind run3
  obtain ⟨_,u5,hl,ret⟩ := build_bind run4
  cases ret
  refine eqKernel_first he r3.state (fun v m => ?_) x (List.mem_of_mem_take mx) d hd
  obtain ⟨w,rfl,lo,hi⟩ := info v m
  refine ⟨rfl,⟨_,rfl,fun i => match i with
    | ⟨0,_⟩ => hi | ⟨1,_⟩ => Nat.lt_trans Nat.zero_lt_one r3.state.base
    | ⟨2,_⟩ => Nat.lt_trans Nat.zero_lt_one r3.state.base⟩,fun d hd => ?_⟩
  cases hd
  exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_trans Nat.zero_lt_one st.base) lo)

theorem countsU_zero {old : List Word} {s₀ s : Builder} {memory rate : OneHot} {heights : List OneHot}
    (l : LeanVM.Protocol.Verifier.Layout) (hm : memory.low ≤ memory.value ∧ Marks (Late s₀.parent.size) s
                                            memory.entries)
    (hh : ∀ o ∈ heights, o.low ≤ o.value ∧ Marks (Late s₀.parent.size) s o.entries) :
    ZBKeeps old s₀ s (Counts.new memory heights rate l) := by
  intro c t run r z
  unfold Counts.new at run
  obtain ⟨st,u,h1,run⟩ := build_bind run
  obtain ⟨r1,-,-⟩ := stackingU_steps l hm hh _ _ h1 r
  have z1 := stackingU_zero l hm hh _ _ h1 r z
  obtain ⟨_,u2,h2,run⟩ := build_bind run
  have q2 := (by repeat quiet_step : Quietly _) h2 r1.state.size
  obtain ⟨_,u3,h3,run⟩ := build_bind run
  have q3 := Whir.Ladder.new_quiet _ _ _ _ h3 (q2.state r1.state).size
  cases run
  exact (z1.quiet r1.state q2).quiet (q2.state r1.state) q3

theorem ZKeeps.list {α β : Type} {old : List Word} {s₀ s : Builder} {tr : Transcript} {xs : List β}
    {f : β → Walk α} {R : Builder → α → Prop}
    (hs : ∀ u tr' x, x ∈ xs → s.parent.size ≤ u.parent.size → Steps old s₀ u tr' (f x) R)
    (hz : ∀ u tr' x, x ∈ xs → s.parent.size ≤ u.parent.size → ZKeeps old s₀ u tr' (f x)) :
    ZKeeps old s₀ s tr (xs.mapM f) := by
  induction xs generalizing s tr with
  | nil => exact ZKeeps.pure _
  | cons x xs ih =>
    rw [List.mapM_cons]
    intro ys tr2 t hrun r g z
    obtain ⟨y,tr1,u,h1,hrun⟩ := walk_bind hrun
    obtain ⟨zs,tr3,w,h2,hrun⟩ := walk_bind hrun
    cases hrun
    obtain ⟨r1,le1,g1,-⟩ := hs s tr x (by simp) (Nat.le_refl _) _ _ _ h1 r g
    exact ih (fun u tr' x m le => hs u tr' x (by simp [m]) (Nat.le_trans le1 le))
      (fun u tr' x m le => hz u tr' x (by simp [m]) (Nat.le_trans le1 le)) _ _ _ h2 r1 g1
      (hz s tr x (by simp) (Nat.le_refl _) _ _ _ h1 r g z)

private theorem reach_news {old : List Word} {s₀ u t : Builder} (a : Reach [] s₀ u) (b : Reach old u t)
    (new : ∀ w ∈ old, s₀.parent.size ≤ w) : Reach [] s₀ t :=
  ((a.weaken fun _ m => absurd m List.not_mem_nil).trans b).weaken fun w m => .inr (new w m)

private theorem mem_trip {n w : Nat} : w ∈ (trip n).toList ↔ n ≤ w ∧ w < n + 3 := by
  simp only [trip,Vector.toList_mk,List.mem_cons,List.not_mem_nil,or_false]; omega

private theorem trip_ne_zero {n : Nat} (pos : 0 < n) : ∀ i : Fin 3, (trip n)[i] ≠ 0 := fun i => match i with
  | ⟨0,_⟩ => Nat.pos_iff_ne_zero.mp pos | ⟨1,_⟩ => Nat.succ_ne_zero _ | ⟨2,_⟩ => Nat.succ_ne_zero _

private theorem reject_quiet {s t : Builder} {tr tr' : Transcript} {x : Unit}
    (run : ((Transcript.reject).run tr).run s = some ((x,tr'),t)) : t = s ∧ tr'.sponge.ground = tr.sponge.ground := by
  unfold Transcript.reject at run; cases run; exact ⟨rfl,rfl⟩

private theorem rows_zero {s₀ : Builder} : ∀ (mid : List Nat) (ps : List (OneHot × Nat)) {u t : Builder}
    {tr tr' : Transcript} {rows : List (List Val)},
    (((((mid.map Front.three).zip ps).mapM fun x => liftM (Universal.rowCount x.1 x.2.1 x.2.2)) :
      Walk (List (List Val))).run tr).run u = some ((rows,tr'),t) →
    Reach [] s₀ u → ZeroPins u → mid.Pairwise (fun a b => a + 3 ≤ b) →
    (∀ n ∈ mid, AloneCells u (trip n) ∧ 0 < n ∧ s₀.parent.size ≤ n) → (∀ p ∈ ps, Shaped p.1) →
    Reach [] s₀ t ∧ u.parent.size ≤ t.parent.size ∧ ZeroPins t
  | [], _, _, _, _, _, _, hrun, r, z, _, _, _ => by cases hrun; exact ⟨r,Nat.le_refl _,z⟩
  | _ :: _, [], _, _, _, _, _, hrun, r, z, _, _, _ => by cases hrun; exact ⟨r,Nat.le_refl _,z⟩
  | n :: mid, p :: ps, u, t, tr, tr', rows, hrun, r, z, order, al, hs => by
    simp only [List.map_cons,List.zip_cons_cons,List.mapM_cons] at hrun
    obtain ⟨row,tr1,u1,h1,hr1⟩ := walk_bind hrun
    obtain ⟨b1,rfl⟩ := lift_run h1
    obtain ⟨an,pos,lo⟩ := al n List.mem_cons_self
    obtain ⟨r1,-,-⟩ := rowCountU_steps rfl an (hs p List.mem_cons_self) p.2 _ _ b1 (Reach.refl r.state)
    have z1 := rowCountU_zero rfl an (trip_ne_zero pos) (hs p List.mem_cons_self) p.2 _ _ b1 (Reach.refl r.state) z
    obtain ⟨rows',tr2,u2,h2,hr2⟩ := walk_bind hr1
    cases hr2
    have po := List.pairwise_cons.mp order
    obtain ⟨r2,le2,z2⟩ := rows_zero mid ps h2 (reach_news r r1 fun w m => Nat.le_trans lo (mem_trip.mp m).1) z1 po.2
      (fun k m => ⟨AloneCells.reach (al k (List.mem_cons_of_mem _ m)).1 r1 fun w wk wn => by
          have := po.1 k m; rw [mem_trip] at wk wn; omega,(al k (List.mem_cons_of_mem _ m)).2⟩)
      fun q m => hs q (List.mem_cons_of_mem _ m)
    exact ⟨r2,Nat.le_trans r1.size le2,z2⟩

/-- `readAnnounced` keeps `ZeroPins`, and the block powers of its stacking are in the base field with a first limb
that is not word 0. -/
theorem readAnnouncedU_zeroBase (l : LeanVM.Protocol.Verifier.Layout) (r : Range) {s₀ s : Builder} {tr : Transcript} :
    ∀ res tr' t, ((Universal.readAnnounced l r).run tr).run s = some ((res,tr'),t) → Reach [] s₀ s →
      tr.sponge.ground = none → ZeroPins s →
      ZeroPins t ∧ ∀ rr ∈ checkedRuns res.1.stacking, ∀ b ∈ rr, PlacementPower b.power := by
  unfold Universal.readAnnounced
  extract_lets size
  have hsize (n low high value : Nat) {v : Val} (ev : v = Front.three n) {u t : Builder} {tr' tr'' : Transcript}
      {o : OneHot} (hrun : ((size low high value v).run tr').run u = some ((o,tr''),t)) (st : PinState u)
      (z : ZeroPins u) (al : AloneCells u (trip n)) (pos : 0 < n) :
      Reach (trip n).toList u t ∧ ZeroPins t ∧ o.low ≤ o.value ∧ Marks (Late u.parent.size) t o.entries ∧
        tr'' = tr' ∧ ∀ x ∈ o.entries, PlacementPower x := by
    subst ev
    have M := late_mark u.parent.size
    simp only [size] at hrun
    obtain ⟨o',tr1,u1,h1,hr1⟩ := walk_bind hrun
    obtain ⟨b1,rfl⟩ := lift_run h1
    obtain ⟨r1,le1,lv,-,mk,-⟩ := oneHot_steps (old := []) (s₀ := u) low high value _ _ b1 (Reach.refl st)
    have z1 := oneHot_zero (old := []) (s₀ := u) low high value _ _ b1 (Reach.refl st) z
    obtain ⟨x,tr2,u2,h2,hr2⟩ := walk_bind hr1
    obtain ⟨b2,rfl⟩ := lift_run h2
    obtain ⟨r2,le2,q2,hx⟩ := BSteps.lateQ (old := []) (s₀ := u) (OneHot.select_quiet _ _) (OneHot.select_marked M mk
      fun v m => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp m; exact Marked.constant _) _ _ b2 r1
    obtain ⟨_,tr3,u3,h3,hr3⟩ := walk_bind hr2
    obtain ⟨b3,rfl⟩ := lift_run h3
    cases hr3
    have al2 : AloneCells u2 (trip n) := (AloneCells.reach al r1 fun _ _ m => absurd m List.not_mem_nil).quiet q2
    have z3 := ZeroPins.assertEq_plain b3 (z1.quiet r1.state q2) r2.state
      (.inl ⟨trip n,rfl,PlainCells.of_alone al2 (trip_ne_zero pos)⟩)
    obtain ⟨r3,le3,-⟩ := assert_alone (old := (trip n).toList) (s₀ := u) (.inl ⟨_,rfl,al2⟩)
      (fun y hy w m => by cases hy; exact .inr (.inl m)) hx.touched _ _ b3
      (r2.weaken fun _ m => absurd m List.not_mem_nil)
    exact ⟨r3,z3,lv,mk.grow (by omega),rfl,oneHot_power b1 st⟩
  intro res tr' t hrun r0 g0 z0
  have st0 := r0.state
  obtain ⟨vs,tr1,b,h1,hr1⟩ := walk_bind hrun
  obtain ⟨ns,rfl,len,order,info,q1,g1⟩ := nextScalars_run h1 st0
  have len' : ns.length = 2 + LeanVM.Protocol.Verifier.tables.length := by simpa using len
  obtain ⟨n0,rest,rfl⟩ :=
    List.exists_cons_of_ne_nil (show ns ≠ [] by rintro rfl; simp only [List.length_nil] at len'; omega)
  obtain ⟨mid,last,rfl⟩ : ∃ mid last, rest = mid ++ [last] :=
    ⟨_,_,(List.dropLast_concat_getLast (show rest ≠ [] by
      rintro rfl; simp only [List.length_cons,List.length_nil] at len'; omega)).symm⟩
  have count : mid.length = LeanVM.Protocol.Verifier.tables.length := by simp at len'; omega
  have pw := List.pairwise_cons.mp order
  have pm := List.pairwise_append.mp pw.2
  have rb : Reach [] s₀ b := r0.trans (Reach.of_quiet q1 st0)
  extract_lets jp at hr1
  have hjp (c : Shape) {u : Builder} {trx : Transcript} (hj : ((jp c).run trx).run u = some ((res,tr'),t))
      (ru : Reach [] s₀ u) (zu : ZeroPins u) (gx : trx.sponge.ground = none)
      (al3 : ∀ k ∈ n0 :: (mid ++ [last]), AloneCells u (trip k) ∧ 0 < k ∧ s₀.parent.size ≤ k) :
      ZeroPins t ∧ ∀ rr ∈ checkedRuns res.1.stacking, ∀ b ∈ rr, PlacementPower b.power := by
    simp only [jp] at hj
    obtain ⟨memory,tr4,u1,h4,hr4⟩ := walk_bind hj
    obtain ⟨r1,z1,lm,mm,e4,pmem⟩ := hsize n0 _ _ _ (by simp) h4 ru.state zu (al3 n0 List.mem_cons_self).1
      (al3 n0 List.mem_cons_self).2.1
    have al1 (k : Nat) (m : k ∈ mid ++ [last]) : AloneCells u1 (trip k) :=
      AloneCells.reach (al3 k (List.mem_cons_of_mem _ m)).1 r1 fun w wk wn => by
        have := pw.1 k m; rw [mem_trip] at wk wn; omega
    obtain ⟨rate,tr5,u2,h5,hr5⟩ := walk_bind hr4
    obtain ⟨r2,z2,-,-,e5,-⟩ := hsize last _ _ _ (by
        simp only [List.map_cons,List.map_append,List.map_nil,getElem!_def]
        rw [Nat.add_comm,List.getElem?_cons_succ,List.getElem?_append_right (by simp [count])]
        simp [count]) h5 r1.state z1 (al1 last (by simp)) (al3 last (by simp)).2.1
    have al2 (k : Nat) (m : k ∈ mid) : AloneCells u2 (trip k) :=
      AloneCells.reach (al1 k (by simp [m])) r2 fun w wk wn => by
        have := pm.2.2 k m last (by simp); rw [mem_trip] at wk wn; omega
    have ru2 : Reach [] s₀ u2 := reach_news (reach_news ru r1 fun w m => Nat.le_trans
      (al3 n0 List.mem_cons_self).2.2 (mem_trip.mp m).1) r2 fun w m => Nat.le_trans (al3 last (by simp)).2.2
        (mem_trip.mp m).1
    obtain ⟨heights,tr6,u3,h6,hr6⟩ := walk_bind hr5
    have g5 : tr5.sponge.ground = none := by rw [e5,e4]; exact gx
    obtain ⟨r3,le3,-,hh⟩ := Steps.list (old := []) (s₀ := u2) (s := u2) (tr := tr5)
      (R := fun t (o : OneHot) => (o.low ≤ o.value ∧ Shaped o ∧ Marks (Late u2.parent.size) t o.entries ∧
        OneHot.Separate t o) ∧ ∀ x ∈ o.entries, PlacementPower x)
      (fun le h => ⟨⟨h.1.1,h.1.2.1,h.1.2.2.1.grow le,h.1.2.2.2.grow le⟩,h.2⟩)
      (fun _ _ _ _ _ => Steps.lift (BSteps.with (oneHot_steps _ _ _) fun _ _ run ps => oneHot_power run ps))
      _ _ _ h6 (Reach.refl ru2.state) g5
    have ru3 := reach_news ru2 r3 fun _ m => absurd m List.not_mem_nil
    have z3 := ZKeeps.list (old := []) (R := fun _ _ => True)
      (fun _ _ _ _ _ => Steps.lift (BSteps.mono (oneHot_steps _ _ _) fun _ _ _ => trivial))
      (fun _ _ _ _ _ => ZKeeps.lift (oneHot_zero _ _ _)) _ _ _ h6 (Reach.refl ru2.state) g5 z2
    have e2 : List.take LeanVM.Protocol.Verifier.tables.length (List.drop 1 ((n0 :: (mid ++ [last])).map Front.three)) =
        mid.map Front.three := by
      simp only [List.map_cons,List.drop_succ_cons,List.drop_zero,List.map_append]
      exact List.take_left' (by simp [count])
    rw [e2] at hr6
    obtain ⟨rows,tr7,u4,h7,hr7⟩ := walk_bind hr6
    obtain ⟨r4,le4,z4⟩ := rows_zero mid (heights.zip LeanVM.Protocol.Verifier.tableLogFloors) h7 ru3 z3 pm.1
      (fun k m => ⟨AloneCells.reach (al2 k m) r3 fun _ _ m => absurd m List.not_mem_nil,(al3 k (by simp [m])).2⟩)
      fun p m => (hh p.1 (List.of_mem_zip m).1).1.2.1
    obtain ⟨counts,tr8,u5,h8,hr8⟩ := walk_bind hr7
    obtain ⟨b8,rfl⟩ := lift_run h8
    cases hr8
    have := r1.size; have := r2.size; have := ru.size; have := ru2.size
    exact ⟨countsU_zero l ⟨lm,fun v m => ((mm v m).older (by omega)).grow (by omega)⟩
      (fun o m => ⟨(hh o m).1.1,fun v mv => (((hh o m).1.2.2.1 v mv).older (by omega)).grow le4⟩) _ _ b8 r4 z4,
      countsU_power b8 r4.state pmem fun o m => (hh o m).2⟩
  obtain ⟨found,tr2,b2,h2,hr2⟩ := walk_bind hr1
  obtain ⟨f2,rfl⟩ := lift_run h2
  have q2 : Quiet b b2 := (by unfold Range.find; repeat quiet_step : Quietly (r.find _ l.bytecode)) f2 rb.state.size
  have rb2 : Reach [] s₀ b2 := rb.trans (Reach.of_quiet q2 rb.state)
  have zb2 : ZeroPins b2 := (z0.quiet st0 q1).quiet rb.state q2
  have alb2 (k : Nat) (m : k ∈ n0 :: (mid ++ [last])) : AloneCells b2 (trip k) ∧ 0 < k ∧ s₀.parent.size ≤ k :=
    ⟨(info k m).2.2.quiet q2,Nat.lt_of_lt_of_le (Nat.lt_trans Nat.zero_lt_one st0.base) (info k m).1,
      Nat.le_trans r0.size (info k m).1⟩
  cases found with
  | some c => exact hjp c hr2 rb2 zb2 (g1.trans g0) alb2
  | none =>
    obtain ⟨_,tr4,b4,h4,hr4⟩ := walk_bind hr2
    obtain ⟨rfl,g4⟩ := reject_quiet h4
    exact hjp r.low hr4 rb2 zb2 ((g4.trans g1).trans g0) alb2

theorem readAnnouncedU_zero (l : LeanVM.Protocol.Verifier.Layout) (r : Range) {s₀ s : Builder} {tr : Transcript} :
    ZKeeps [] s₀ s tr (Universal.readAnnounced l r) :=
  fun res tr' t run r0 g0 z0 => (readAnnouncedU_zeroBase l r res tr' t run r0 g0 z0).1

end VerifierCircuit.Count
