module

public import VerifierCircuit.Proof.ComposePinsUSizesFresh
public import VerifierCircuit.Proof.ComposePinsUSizesStack
public import VerifierCircuit.Proof.ComposePinsUSizesRow
import VerifierCircuit.Proof.ComposePinsUQuietPlace
import Batteries.Control.Lemmas

/-! # Pins of the announced sizes

`Universal.readAnnounced` reads the announced sizes as new transcript words. The check of the memory log, of the inverse
rate and of each row count joins the words of its own size, which are still alone there, because the steps before it
touch no other size. The counts and the row bits are marked, and the stacking gives what the placements read.
-/

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Front

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

section
variable {α : Type} {old : List Word} {s₀ s : Builder} {tr : Transcript} {R : Builder → α → Prop}

/-- A step from its own start with touched words among `old` keeps the reach from `s₀`. -/
private theorem BSteps.rebase {old' : List Word} {f : Build α} (h : BSteps old' s s f R) (sub : ∀ w ∈ old', w ∈ old) :
    BSteps old s₀ s f fun t x => Reach old' s t ∧ R t x :=
  fun x t run r => let ⟨r',le,hx⟩ := h x t run (Reach.refl r.state)
    ⟨r.trans (r'.weaken fun w m => .inl (sub w m)),le,r',hx⟩

private theorem Steps.rebase {old' : List Word} {f : Walk α} (h : Steps old' s s tr f R) (sub : ∀ w ∈ old', w ∈ old) :
    Steps old s₀ s tr f fun t x => Reach old' s t ∧ R t x :=
  fun x tr' t run r g => let ⟨r',le,g',hx⟩ := h x tr' t run (Reach.refl r.state) g
    ⟨r.trans (r'.weaken fun w m => .inl (sub w m)),le,g',r',hx⟩

/-- A step whose old words are new since `s₀` keeps the reach with no old words. -/
theorem Steps.news {news : List Word} {f : Walk α} (h : Steps news s₀ s tr f R)
    (new : ∀ w ∈ news, s₀.parent.size ≤ w) : Steps [] s₀ s tr f R :=
  fun x tr' t run r g => let ⟨r',le,g',hx⟩ := h x tr' t run (r.weaken fun _ m => absurd m List.not_mem_nil) g
    ⟨r'.weaken fun w m => .inr (new w m),le,g',hx⟩

end

/-- Cells new since a builder are new since an older one. -/
theorem Marked.older {m n : Nat} {t : Builder} {v : Val} (h : Marked (Late m) t v) (le : n ≤ m) :
    Marked (Late n) t v :=
  fun x hx => let ⟨nw,bd⟩ := h x hx; ⟨fun i => (nw i).imp_right (Nat.le_trans le),bd⟩

private theorem mem_trip {n w : Nat} : w ∈ (trip n).toList ↔ n ≤ w ∧ w < n + 3 := by
  simp only [trip,Vector.toList_mk,List.mem_cons,List.not_mem_nil,or_false]; omega

private theorem reject_calm : Calm Transcript.reject :=
  ⟨by unfold Transcript.reject; repeat quiet_step,fun _ _ _ _ _ run _ g => by
    unfold Transcript.reject at run; cases run; exact g⟩

section
variable {old : List Word} {s₀ s : Builder}

/-- `Counts.new` of one-hots with marked separate entries keeps the reach. Its counts are marked, and its stacking gives
what the placements read. -/
private theorem countsU_steps (fresh : StackingFresh) {memory rate : OneHot} {heights : List OneHot}
    (l : LeanVM.Protocol.Verifier.Layout) (stack : l.stackLog < 64)
    (hm : memory.low ≤ memory.value ∧ OneHot.Separate s memory ∧ Marks (Late s₀.parent.size) s memory.entries)
    (hh : ∀ o ∈ heights, o.low ≤ o.value ∧ OneHot.Separate s o ∧ Marks (Late s₀.parent.size) s o.entries) :
    BSteps old s₀ s (Counts.new memory heights rate l) fun t c =>
      CountsMarked (Late s₀.parent.size) t c ∧ PlacementsInput (Late s₀.parent.size) t c.stacking ∧
        c.heights = heights := by
  unfold Counts.new
  refine BSteps.bind (BSteps.with (R' := fun t st =>
      (∀ b, [b] ∈ checkedRuns st → b.power.cells = none ∨ AloneVal t b.power) ∧
        (checkedRuns st).Pairwise fun r r' => r'.length = 1 → ∀ b ∈ r, ∀ b' ∈ r', Apart b.power b'.power)
    (stackingU_steps l ⟨hm.1,hm.2.2⟩ fun o m => ⟨(hh o m).1,(hh o m).2.2⟩)
    fun st t run ps => fresh.fresh run ps ⟨hm.1,hm.2.1⟩ (fun o m => ⟨(hh o m).1,(hh o m).2.1⟩) stack)
    fun u st le ⟨⟨hd,hk,hp⟩,al,ap⟩ => ?_
  refine BSteps.bind (BSteps.calm (by repeat quiet_step)) fun u1 _ le1 q1 => ?_
  refine BSteps.bind (BSteps.calm (Whir.Ladder.new_quiet _ _ _ _)) fun u2 _ le2 q2 => ?_
  exact BSteps.pure ⟨⟨hm.2.2.grow (by omega),fun o m => (hh o m).2.2.grow (by omega),hd.grow (by omega)⟩,
    ⟨hk,fun r m b mb => (hp r m b mb).grow (by omega),fun b m => (al b m).imp_right fun a => (a.quiet q1).quiet q2,
      ap⟩,rfl⟩

end

/-- The row counts of apart alone scalars keep the reach, and their bits are marked. -/
private theorem rows_steps {W : List Word} {s₀ : Builder} : ∀ (mid : List Nat) (ps : List (OneHot × Nat)) {u : Builder}
    {tr : Transcript}, s₀.parent.size ≤ u.parent.size → mid.Pairwise (fun a b => a + 3 ≤ b) →
    (∀ n ∈ mid, AloneCells u (trip n) ∧ ∀ w ∈ (trip n).toList, w ∈ W) → (∀ p ∈ ps, Shaped p.1) →
    Steps W s₀ u tr (((mid.map three).zip ps).mapM fun x => liftM (Universal.rowCount x.1 x.2.1 x.2.2))
      fun t rows => ∀ row ∈ rows, Marks (Late s₀.parent.size) t row
  | [], _, _, _, _, _, _, _ => Steps.pure fun _ m => absurd m List.not_mem_nil
  | _ :: _, [], _, _, _, _, _, _ => Steps.pure fun _ m => absurd m List.not_mem_nil
  | n :: mid, p :: ps, u, tr, lo, order, al, hs => by
    simp only [List.map_cons,List.zip_cons_cons,List.mapM_cons]
    have an := al n List.mem_cons_self
    refine Steps.bind (Steps.lift (BSteps.rebase (rowCountU_steps rfl an.1 (hs p List.mem_cons_self) p.2) an.2))
      fun u1 tr1 row le1 ⟨r1,hrow⟩ => ?_
    have po := List.pairwise_cons.mp order
    refine Steps.bind (rows_steps mid ps (by omega) po.2 (fun k m =>
        ⟨AloneCells.reach (al k (List.mem_cons_of_mem _ m)).1 r1 fun w wk wn => by
          have := po.1 k m; rw [mem_trip] at wk wn; omega,(al k (List.mem_cons_of_mem _ m)).2⟩)
      fun q m => hs q (List.mem_cons_of_mem _ m)) fun u2 tr2 rows le2 hrows => ?_
    refine Steps.pure fun row' m => ?_
    rcases List.mem_cons.mp m with rfl | m
    · exact fun v mv => ((hrow v mv).older lo).grow le2
    · exact hrows row' m

/-- `Universal.readAnnounced` keeps the reach from `s₀`. The counts and the row bits are marked, the one-hots of the
heights are separate and at most one for each table, and the stacking gives what the placements read. The caller
gives `fresh` by `stackingFresh`. Its proof needs the stack log below 64 (`stack`), which keeps the exponent sums of
the constant spans below the order `2^64 - 1` of `x`. -/
theorem readAnnouncedU_steps (fresh : StackingFresh) (l : LeanVM.Protocol.Verifier.Layout) (r : Range) (stack :
                                                                                                         l.stackLog <
                                                                                                             64)
    {s₀ s : Builder} {tr : Transcript} :
    Steps [] s₀ s tr (Universal.readAnnounced l r) fun t c =>
      CountsMarked (Late s₀.parent.size) t c.1 ∧ (∀ row ∈ c.2, Marks (Late s₀.parent.size) t row) ∧
        PlacementsInput (Late s₀.parent.size) t c.1.stacking ∧ (∀ h ∈ c.1.heights, OneHot.Separate t h) ∧
        c.1.heights.length ≤ LeanVM.Protocol.Verifier.tables.length := by
  refine Steps.of_size fun lo => ?_
  unfold Universal.readAnnounced
  extract_lets size
  have hsize (n low high value : Nat) {v : Val} (ev : v = three n) {u : Builder} {tr' : Transcript}
      (al : AloneCells u (trip n)) :
      Steps (trip n).toList u u tr' (size low high value v) fun t o =>
        o.low ≤ o.value ∧ OneHot.Separate t o ∧ Marks (Late u.parent.size) t o.entries := by
    subst ev
    have M := late_mark u.parent.size
    simp only [size]
    refine Steps.bind (Steps.lift (BSteps.rebase (oneHot_steps (old := []) low high value)
      fun _ m => absurd m List.not_mem_nil)) fun u1 tr1 o le1 ⟨r1,lv,_,mk,sep⟩ => ?_
    refine Steps.bind (Steps.lift (BSteps.lateQ (OneHot.select_quiet _ _) (OneHot.select_marked M mk
      fun v m => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp m; exact Marked.constant _))) fun u2 tr2 x le2 ⟨q2,hx⟩ => ?_
    have al2 : AloneVal u2 (three n) :=
      ⟨_,rfl,(AloneCells.reach al r1 fun _ _ m => absurd m List.not_mem_nil).quiet q2⟩
    refine Steps.bind (Steps.lift (assert_alone (.inl al2) (fun y hy w m => by cases hy; exact .inr (.inl m))
      hx.touched)) fun u3 tr3 _ le3 _ => ?_
    exact Steps.pure ⟨lv,OneHot.Separate.grow sep (by omega),mk.grow (by omega)⟩
  refine Steps.bind (Steps.with (R' := fun t vs => ∃ ns : List Nat, vs = ns.map three ∧
      ns.length = 2 + LeanVM.Protocol.Verifier.tables.length ∧ ns.Pairwise (fun a b => a + 3 ≤ b) ∧
      ∀ n ∈ ns, s.parent.size ≤ n ∧ n + 3 ≤ t.parent.size ∧ AloneCells t (trip n))
    (Steps.calm (Calm.nextScalars _)) fun vs tr' t run st _ => by
      obtain ⟨ns,e,len,order,info,_⟩ := nextScalars_run run st
      exact ⟨ns,e,by simpa using len,order,info⟩)
    fun b tr1 vs le1 ⟨_,ns,e,len,order,info⟩ => ?_
  subst e
  obtain ⟨n0,rest,rfl⟩ :=
    List.exists_cons_of_ne_nil (show ns ≠ [] by rintro rfl; simp only [List.length_nil] at len; omega)
  obtain ⟨mid,last,rfl⟩ : ∃ mid last, rest = mid ++ [last] :=
    ⟨_,_,(List.dropLast_concat_getLast (show rest ≠ [] by
      rintro rfl; simp only [List.length_cons,List.length_nil] at len; omega)).symm⟩
  have count : mid.length = LeanVM.Protocol.Verifier.tables.length := by simp at len; omega
  have inW (k : Nat) (m : k ∈ n0 :: (mid ++ [last])) :
      ∀ w ∈ (trip k).toList, w ∈ (n0 :: (mid ++ [last])).flatMap fun n => (trip n).toList :=
    fun w hw => List.mem_flatMap.mpr ⟨k,m,hw⟩
  refine Steps.news (news := (n0 :: (mid ++ [last])).flatMap fun n => (trip n).toList) ?_ fun w m => ?_
  rotate_left
  · obtain ⟨k,hk,m⟩ := List.mem_flatMap.mp m
    exact Nat.le_trans lo (Nat.le_trans (info k hk).1 (mem_trip.mp m).1)
  refine Steps.bind (Steps.lift (BSteps.calm (by unfold Range.find; repeat quiet_step))) fun b2 tr2 found le2 q2 => ?_
  extract_lets jp
  have pw := List.pairwise_cons.mp order
  have pm := List.pairwise_append.mp pw.2
  have hjp (c : Shape) {u : Builder} {tr' : Transcript} (hu : s₀.parent.size ≤ u.parent.size)
      (al : ∀ k ∈ n0 :: (mid ++ [last]), AloneCells u (trip k)) :
      Steps ((n0 :: (mid ++ [last])).flatMap fun n => (trip n).toList) s₀ u tr' (jp c) fun t c =>
        CountsMarked (Late s₀.parent.size) t c.1 ∧ (∀ row ∈ c.2, Marks (Late s₀.parent.size) t row) ∧
          PlacementsInput (Late s₀.parent.size) t c.1.stacking ∧ (∀ h ∈ c.1.heights, OneHot.Separate t h) ∧
          c.1.heights.length ≤ LeanVM.Protocol.Verifier.tables.length := by
    simp only [jp]
    refine Steps.bind (Steps.rebase (hsize n0 _ _ _ (by simp) (al n0 List.mem_cons_self)) (inW n0 List.mem_cons_self))
      fun u1 tr1 memory le1 ⟨r1,lm,sm,mm⟩ => ?_
    have al1 (k : Nat) (m : k ∈ mid ++ [last]) : AloneCells u1 (trip k) :=
      AloneCells.reach (al k (List.mem_cons_of_mem _ m)) r1 fun w wk wn => by
        have := pw.1 k m; rw [mem_trip] at wk wn; omega
    refine Steps.bind (Steps.rebase (hsize last _ _ _ (by
      simp only [List.map_cons,List.map_append,List.map_nil,getElem!_def]
      rw [Nat.add_comm,List.getElem?_cons_succ,List.getElem?_append_right (by simp [count])]
      simp [count]) (al1 last (by simp)))
      (inW last (by simp))) fun u2 tr2 rate le2 ⟨r2,_⟩ => ?_
    have al2 (k : Nat) (m : k ∈ mid) : AloneCells u2 (trip k) :=
      AloneCells.reach (al1 k (by simp [m])) r2 fun w wk wn => by
        have := pm.2.2 k m last (by simp); rw [mem_trip] at wk wn; omega
    refine Steps.bind (Steps.with (R' := fun _ hs => hs.length = (List.range
                                                                   LeanVM.Protocol.Verifier.tables.length).length)
      (Steps.rebase (Steps.list (old := []) (s₀ := u2) (R := fun t (o : OneHot) => o.low ≤ o.value ∧ Shaped o ∧
          Marks (Late u2.parent.size) t o.entries ∧ OneHot.Separate t o)
        (fun le h => ⟨h.1,h.2.1,h.2.2.1.grow le,h.2.2.2.grow le⟩) fun _ _ _ _ _ => Steps.lift (oneHot_steps _ _ _))
        fun _ m => absurd m List.not_mem_nil) fun _ _ _ run _ _ => by exact walk_mapM_length run)
      fun u3 tr3 heights le3 ⟨⟨r3,hh⟩,hlen⟩ => ?_
    have e2 : List.take LeanVM.Protocol.Verifier.tables.length (List.drop 1 ((n0 :: (mid ++ [last])).map three)) =
        mid.map three := by
      simp only [List.map_cons,List.drop_succ_cons,List.drop_zero,List.map_append]
      exact List.take_left' (by simp [count])
    rw [e2]
    refine Steps.bind (rows_steps mid (heights.zip LeanVM.Protocol.Verifier.tableLogFloors) (by omega) pm.1
      (fun k m => ⟨AloneCells.reach (al2 k m) r3 fun _ _ m => absurd m List.not_mem_nil,inW k (by simp [m])⟩)
      fun p m => (hh p.1 (List.of_mem_zip m).1).2.1) fun u4 tr4 rows le4 hrows => ?_
    refine Steps.bind (Steps.lift (countsU_steps fresh l stack
      ⟨lm,OneHot.Separate.grow sm (by omega),fun v m => ((mm v m).older (by omega)).grow (by omega)⟩
      fun o m => ⟨(hh o m).1,(hh o m).2.2.2.grow (by omega),
        fun v mv => (((hh o m).2.2.1 v mv).older (by omega)).grow (by omega)⟩))
      fun u5 tr5 counts le5 ⟨cm,pi,eh⟩ => ?_
    refine Steps.pure ⟨cm,fun row m => Marks.grow (hrows row m) le5,pi,fun h m => ?_,?_⟩
    · rw [eh] at m; exact (hh h m).2.2.2.grow (by omega)
    · rw [eh,hlen]; simp
  have alb2 (k : Nat) (m : k ∈ n0 :: (mid ++ [last])) : AloneCells b2 (trip k) := (info k m).2.2.quiet q2
  split
  · exact Steps.bind (Steps.pure (R := fun t _ => ∀ k ∈ n0 :: (mid ++ [last]), AloneCells t (trip k)) alb2)
      fun u tr' c le al => hjp c (by omega) al
  · exact Steps.bind (Steps.calm reject_calm) fun u tr' _ le q =>
      Steps.bind (Steps.pure (R := fun t _ => ∀ k ∈ n0 :: (mid ++ [last]), AloneCells t (trip k))
        fun k m => (alb2 k m).quiet q) fun u' tr'' c le' al => hjp c (by omega) al

end VerifierCircuit.Proof.Pins.Front
