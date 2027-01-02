module

public import VerifierCircuit.Proof.ComposePinsWhirUSwitch
public import Spec.VerifierCircuit.Universal.Whir
import Batteries.Control.Lemmas

/-! # The WHIR frame of the reads of a universal level

The switched fold rounds perform no join and keep the claim allocated. The last branch reads the residual blocks,
grinds and samples the first query, the next branch reads the root, the OOD samples and the scalar, grinds and
samples the first query. Each branch keeps the frame, its residual values are query values, and its first query
sample is new with offset zero. A switched sample from a transcript without a held challenge is also allocated.
-/

@[expose] public section

namespace VerifierCircuit.Proof.Pins

open LeanVM.Parameters Spec.VerifierCircuit VerifierCircuit.Proof.Pins.Whir
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

section
variable {s t : Builder} {tr u : Transcript} {v : Val}

/-- `Marked Bound` states that the cell words are allocated. -/
theorem marked_bound : Front.Marked Front.Bound s v ↔ ∀ w ∈ cellWords v, w < s.parent.size := by
  constructor
  · intro h w m
    cases hv : v.cells with
    | none => simp [cellWords,hv] at m
    | some x =>
      simp only [cellWords,hv] at m
      obtain ⟨i,rfl⟩ := vec_mem m
      exact h x hv i
  · intro h x hx i
    exact h _ (by simp [cellWords,hx])

/-- A selection of two lists of values of offset zero takes no cell of the selector. -/
theorem Mux.list_from {sel : Val} {on keep vs : List Val} (run : (Mux.mux on sel keep).run s = some (vs,t))
    (st : PinState s) (zon : ∀ a ∈ on, a.offset = 0) (zkeep : ∀ a ∈ keep, a.offset = 0) :
    Quiet s t ∧ ∀ v ∈ vs, CellsFrom s t (on ++ keep) v ∧ v.offset = 0 := by
  change (do guard (on.length = keep.length); (on.zip keep).mapM fun (a, b) => Mux.mux a sel b : Build _).run s = _
    at run
  obtain ⟨⟨_,s1⟩,hg,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨-,e⟩ := (Ends.guard (s := s)).run hg
  subst s1
  suffices h : ∀ (ps : List (Val × Val)) (q : Builder) (vs : List Val) (t : Builder), (∀ p ∈ ps, p ∈ on.zip keep) →
      Quiet s q → (ps.mapM fun ((a, b) : Val × Val) => Mux.mux a sel b).run q = some (vs,t) →
      Quiet q t ∧ ∀ v ∈ vs, CellsFrom s t (on ++ keep) v ∧ v.offset = 0 from
    h _ s vs t (fun _ m => m) (Quiet.refl s) run
  intro ps
  induction ps with
  | nil => intro q vs t _ _ run; cases run; exact ⟨Quiet.refl _,by simp⟩
  | cons p ps ih =>
    intro q vs t hp qq run
    rw [List.mapM_cons] at run
    obtain ⟨⟨a,q1⟩,ha,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨as,q2⟩,has,run⟩ := Option.bind_eq_some_iff.mp run
    cases run
    obtain ⟨m1,m2⟩ := List.of_mem_zip (hp p List.mem_cons_self)
    obtain ⟨fa,za,qa⟩ := mux_from ha (qq.state st) (zon _ m1) (zkeep _ m2)
    obtain ⟨q12,h2⟩ := ih q1 as _ (fun p' m => hp p' (List.mem_cons_of_mem _ m)) (qq.trans qa) has
    refine ⟨qa.trans q12,fun v m => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · refine ⟨(fa.bind (fun c mc => ?_) qa qq.size).quiet q12,za⟩
      rcases List.mem_cons.mp mc with rfl | mc
      · exact .self (List.mem_append_left _ m1)
      · rw [List.mem_singleton.mp mc]; exact .self (List.mem_append_right _ m2)
    · exact h2 v m

/-- A challenge is new, alone or without cells, and has offset zero. -/
theorem challenge_lone (sp : Sponge) (st : PinState s) :
    Ends s sp.challenge fun x t => Quiet s t ∧ NewVal s.parent.size x ∧ x.offset = 0 ∧ Lone t x := by
  refine ⟨fun {x t} run => ?_⟩
  obtain ⟨q,nw,z⟩ := (challenge_frame sp st).run run
  obtain ⟨-,h⟩ := add_cells run st rfl rfl
  exact ⟨q,nw,z,h.elim (fun h => .inl h.1) fun h => .inr h.1⟩

/-- A grind leaves a held challenge of offset zero. -/
theorem absorbNonce_zero (sp : Sponge) (v : Val) (st : PinState s) :
    Ends s (sp.absorbNonce v) fun r _ => ∀ c, r.2.ground = some c → c.offset = 0 := by
  unfold Sponge.absorbNonce
  refine Ends.bind (absorb_frame sp v 4 st) fun sp1 b1 ⟨q1,_⟩ => ?_
  refine Ends.bind (duplex_frame sp1 (q1.state st)) fun sp2 b2 ⟨q2,_,_⟩ => ?_
  refine Ends.bind (challenge_frame sp2 ((q1.trans q2).state st)) fun c b3 ⟨_,_,z⟩ => ?_
  exact Ends.pure fun c' h => by cases h; exact z

/-- A switched grind keeps the held challenges of offset zero. -/
theorem grindCheckIf_zero (sel : Val) (n : Nat) (st : PinState s)
    (g : ∀ c, tr.sponge.ground = some c → c.offset = 0) :
    WEnds s tr (Transcript.grindCheckIf sel n) fun _ u _ => ∀ c, u.sponge.ground = some c → c.offset = 0 := by
  unfold Transcript.grindCheckIf
  split
  · unfold Transcript.grindCheck
    split
    · exact WEnds.pure g
    refine WEnds.bind (next_frame st) fun nonce u1 b1 ⟨q1,_,_,_,_⟩ => ?_
    refine WEnds.bind WEnds.get fun x u t ⟨e1,e2,e3⟩ => ?_
    subst x u t
    refine WEnds.bind (WEnds.liftE (absorbNonce_zero _ nonce (q1.state st))) fun ⟨w,sp⟩ u2 b2 ⟨_,h⟩ => ?_
    refine WEnds.bind (WEnds.set _) fun _ u3 b3 ⟨e1,e2⟩ => ?_
    subst u3 b3
    exact WEnds.discard (P := fun u _ => ∀ c, u.sponge.ground = some c → c.offset = 0) (WEnds.lift ⟨fun _ => h⟩)
  refine WEnds.bind WEnds.guard fun _ u0 b0 ⟨_,e1,e2⟩ => ?_
  subst u0 b0
  refine WEnds.bind (next_frame st) fun nonce u1 b1 ⟨q1,_,_,_,_⟩ => ?_
  refine WEnds.bind WEnds.get fun x u t ⟨e1,e2,e3⟩ => ?_
  subst x u t
  refine WEnds.bind (WEnds.liftE (absorbNonce_zero _ nonce (q1.state st))) fun ⟨w,sp⟩ u2 b2 ⟨_,h⟩ => ?_
  refine WEnds.bind (WEnds.set _) fun _ u3 b3 ⟨e1,e2⟩ => ?_
  subst u3 b3
  refine WEnds.bind (WEnds.lift (P := fun _ u _ => u = { u1 with sponge := sp }) ⟨fun _ => rfl⟩) fun _ u4 _ e4 => ?_
  subst e4
  refine WEnds.bind (WEnds.loop _ _ _ (fun _ _ u _ => u = { u1 with sponge := sp }) rfl
    fun _ _ _ _ _ _ _ e => ?_) fun _ u _ e => WEnds.pure (by subst e; exact h)
  subst e
  exact WEnds.bind (WEnds.lift (P := fun _ u _ => u = { u1 with sponge := sp }) ⟨fun _ => rfl⟩) fun _ _ _ e =>
    WEnds.pure ⟨_,rfl,e⟩

/-- A switched grind from a transcript without a held challenge keeps each alone word alone and holds a new
challenge of offset zero. -/
theorem grindCheckIf_held {s₁ : Builder} (sel : Val) (n : Nat) (r : Reach [] s₁ s) (g : tr.sponge.ground = none) :
    WEnds s tr (Transcript.grindCheckIf sel n) fun _ u t =>
      Reach [] s₁ t ∧ s.parent.size ≤ t.parent.size ∧ Held s₁.parent.size u := by
  refine (WEnds.and (grindCheckIf_frame (s₁ := s) sel n (Reach.refl r.state) fun c h => by rw [g] at h; cases h)
    (grindCheckIf_zero sel n r.state fun c h => by rw [g] at h; cases h)).imp fun _ u t ⟨⟨rt,gt⟩,zt⟩ =>
      ⟨r.trans rt,rt.size,fun c h => ⟨(gt c h).mono r.size,zt c h⟩⟩

/-- A sample of a transcript without a held challenge is new, alone or without cells, and has offset zero. -/
theorem sample_calm (st : PinState s) (g : tr.sponge.ground = none) :
    WEnds s tr Transcript.sample fun x u t =>
      Quiet s t ∧ NewVal s.parent.size x ∧ x.offset = 0 ∧ Lone t x ∧ u.sponge.ground = none := by
  unfold Transcript.sample
  refine WEnds.bind WEnds.get fun x u t ⟨e1,e2,e3⟩ => ?_
  subst x u t
  have h : Ends s tr.sponge.sample fun r t =>
      Quiet s t ∧ r.2.ground = none ∧ NewVal s.parent.size r.1 ∧ r.1.offset = 0 ∧ Lone t r.1 := by
    unfold Sponge.sample
    rw [g]
    refine Ends.bind (duplex_frame _ st) fun sp' b1 ⟨q1,gr,_⟩ => ?_
    refine Ends.bind (challenge_lone sp' (q1.state st)) fun x b2 ⟨q2,nw,z,l⟩ => ?_
    exact Ends.pure ⟨q1.trans q2,gr.trans g,nw.mono q1.size,z,l⟩
  refine WEnds.bind (WEnds.liftE h) fun ⟨x,sp⟩ u1 b1 ⟨_,q1,gn,h⟩ => ?_
  refine WEnds.bind (WEnds.set _) fun _ u2 b2 ⟨e1,e2⟩ => ?_
  subst e1 e2
  exact WEnds.pure ⟨q1,h.1,h.2.1,h.2.2,gn⟩

/-- A switched sample of a transcript without a held challenge keeps the frame and gives a new value of offset zero,
alone or without cells. -/
theorem switchedSample_calm {s₁ : Builder} (sel : Val) (r : Reach [] s₁ s) (g : tr.sponge.ground = none) :
    WEnds s tr (Transcript.switched sel (.constant 0) Transcript.sample) fun x u t =>
      Frame s₁ s tr t u ∧ NewVal s₁.parent.size x ∧ x.offset = 0 ∧ Lone t x := by
  refine switched_held (R := fun x t => NewVal s₁.parent.size x ∧ x.offset = 0 ∧ Lone t x)
    (fun q h => ⟨h.1,h.2.1,h.2.2.quiet q⟩) r (held_none g) (fun _ => ⟨newVal_zero,rfl,.inl rfl⟩)
    (fun tr' e => ?_) (fun _ => Mux.val_quiet _ _ _) fun _ _ y t rt _ hy => ⟨fun {x t'} h => ?_⟩
  · refine (sample_calm r.state (e ▸ g)).imp fun x u t ⟨q,nw,z,l,gn⟩ =>
      ⟨⟨reach_quiet r q,q.size,held_none gn,fun _ => gn⟩,nw.mono r.size,z,l⟩
  · obtain ⟨f,z,q⟩ := mux_from h rt.state hy.2.1 rfl
    refine ⟨f.newVal rt.size fun a m => ?_,z,f.lone fun a m => ?_⟩
    · rcases List.mem_cons.mp m with rfl | m
      · exact hy.1
      · rw [List.mem_singleton.mp m]; exact newVal_zero
    · rcases List.mem_cons.mp m with rfl | m
      · exact hy.2.2.quiet q
      · rw [List.mem_singleton.mp m]; exact .inl rfl

/-- The switched fold rounds of a level perform no join, keep a transcript without a held challenge and keep the
claim allocated where the selector is allocated. -/
theorem foldRounds_frame {sel claim : Val} {folds : List Val} {count : Nat} (st : PinState s)
    (g : tr.sponge.ground = none) (hs : ∀ w ∈ cellWords sel, w < s.parent.size)
    (hc : ∀ w ∈ cellWords claim, w < s.parent.size) :
    WEnds s tr (forIn [:count] (claim, folds) fun _ (acc : Val × List Val) => do
      let x ← Transcript.switched sel (Val.constant 0, acc.1) do
        let message ← Transcript.sumcheckRoundPoly 3 acc.1 none
        let alpha ← Transcript.sample
        return (alpha, ← polyEval message alpha)
      pure (ForInStep.yield (x.2, acc.2 ++ [x.1])))
      fun r u t => Quiet s t ∧ u.sponge.ground = none ∧ ∀ w ∈ cellWords r.1, w < t.parent.size := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine WEnds.loop _ _ _ (fun _ (acc : Val × List Val) u q => Quiet s q ∧ u.sponge.ground = none ∧
    ∀ w ∈ cellWords acc.1, w < q.parent.size) ⟨Quiet.refl _,g,hc⟩ fun pre x rest acc u q _ ⟨qq,gq,hq⟩ => ?_
  have stq := qq.state st
  refine WEnds.bind (P := fun (p : Val × Val) u' t => Quiet q t ∧ u'.sponge.ground = none ∧
    ∀ w ∈ cellWords p.2, w < t.parent.size) ⟨fun {p u' t} h => ?_⟩ fun p u' t ⟨q',g',h'⟩ =>
      WEnds.pure ⟨_,rfl,qq.trans q',g',h'⟩
  have qt := (switched_quiet _ _ (by repeat quiet_step) fun _ => by repeat quiet_step) u h stq.size
  obtain ⟨g',-,hp⟩ := Front.switchedRound_marked Front.bound_mark
    (marked_bound.mpr fun w m => Nat.lt_of_lt_of_le (hs w m) qq.size) (marked_bound.mpr hq) (fun _ e => by cases e)
    _ _ _ h stq trivial gq
  exact ⟨qt,g',marked_bound.mp hp⟩

/-- The switched residual blocks keep the frame and read query values. -/
theorem blocks_frame {s₁ : Builder} (blocks : List Val) (r : Reach [] s₁ s) (g : tr.sponge.ground = none) :
    WEnds s tr (blocks.mapM fun block =>
      Transcript.switched block (List.replicate 4 (Val.constant 0)) (Transcript.nextScalars 4))
      fun rs u t => Frame s₁ s tr t u ∧ ∀ vs ∈ rs, ∀ v ∈ vs, QueryVal s₁ t v := by
  have block (sel : Val) (q : Builder) (u : Transcript) (rq : Reach [] s₁ q) (gq : u.sponge.ground = none) :
      WEnds q u (Transcript.switched sel (List.replicate 4 (Val.constant 0)) (Transcript.nextScalars 4))
        fun vs u' t => Frame s₁ q u t u' ∧ ∀ v ∈ vs, QueryVal s₁ t v := by
    refine switched_held (R := fun vs t => ∀ v ∈ vs, QueryVal s₁ t v) (fun q h v m => (h v m).grow q.size) rq
      (held_none gq) (fun _ v m => by rw [List.eq_of_mem_replicate m]; exact queryVal_zero) (fun u' e => ?_)
      (fun _ => Mux.list_quiet (fun _ _ => Mux.val_quiet _ _ _) _ _) fun _ _ y t rt _ hy => ⟨fun {x t'} h => ?_⟩
    · refine (scalars_frame _ rq.state).imp fun vs u'' t ⟨qt,_,hv,gt⟩ =>
        ⟨⟨reach_quiet rq qt,qt.size,held_none (gt (.inl (by simp))),fun _ => gt (.inl (by simp))⟩,fun v m => ?_⟩
      obtain ⟨k,rfl,lo,hi⟩ := hv v m
      refine ⟨rfl,fun w mw => .inr ?_⟩
      simp only [cellWords,Val.fromLimbs,Vector.toList_mk,List.mem_cons,List.not_mem_nil,or_false] at mw
      have := rq.size
      rcases mw with rfl | rfl | rfl <;> constructor <;> word_omega
    · obtain ⟨q',hx⟩ := Mux.list_from h rt.state (fun a m => (hy a m).1) fun a m => by
        rw [List.eq_of_mem_replicate m]; rfl
      refine fun v m => (hx v m).1.query (q'.state rt.state) rt.size (fun a ma => ?_) (hx v m).2
      rcases List.mem_append.mp ma with ma | ma
      · exact (hy a ma).grow q'.size
      · rw [List.eq_of_mem_replicate ma]; exact queryVal_zero
  refine WEnds.mapList _ (fun rs u t => Frame s₁ s tr t u ∧ ∀ vs ∈ rs, ∀ v ∈ vs, QueryVal s₁ t v)
    ⟨.refl r (held_none g),by simp⟩ fun sel _ rs u q ⟨fq,hq⟩ => ?_
  refine (block sel q u fq.reach (fq.calm g)).imp fun vs u' t ⟨ft,hv⟩ => ⟨fq.trans ft,fun ws m v mv => ?_⟩
  rcases List.mem_append.mp m with m | m
  · exact (hq ws m v mv).grow ft.size
  · rw [List.mem_singleton.mp m] at mv; exact hv v mv

/-- The last branch of a level keeps the frame. Its residual values are query values, and its first query sample is
new with offset zero. -/
theorem lastBranch_frame {s₁ : Builder} (slot : Universal.Whir.Level) (r : Reach [] s₁ s)
    (g : tr.sponge.ground = none) :
    WEnds s tr (Transcript.switched slot.last
      (List.replicate (4 * slot.blocks.length) (Val.constant 0), Val.constant 0) do
        let residual ← slot.blocks.mapM fun block =>
          Transcript.switched block (List.replicate 4 (Val.constant 0)) (Transcript.nextScalars 4)
        Transcript.grindCheckIf slot.last LeanVM.Parameters.Whir.queryGrindingBits
        return (residual.flatten, ← Transcript.sample))
      fun p u t => Frame s₁ s tr t u ∧ (∀ v ∈ p.1, QueryVal s₁ t v) ∧ NewVal s₁.parent.size p.2 ∧ p.2.offset = 0 := by
  refine switched_held (R := fun (p : List Val × Val) t =>
    (∀ v ∈ p.1, QueryVal s₁ t v) ∧ NewVal s₁.parent.size p.2 ∧ p.2.offset = 0)
    (fun q h => ⟨fun v m => (h.1 v m).grow q.size,h.2⟩) r (held_none g)
    (fun _ => ⟨fun v m => by rw [List.eq_of_mem_replicate m]; exact queryVal_zero,newVal_zero,rfl⟩) (fun tr' e => ?_)
    (fun _ => Mux.prod_quiet (fun _ _ => Mux.list_quiet (fun _ _ => Mux.val_quiet _ _ _) _ _)
      (fun _ _ => Mux.val_quiet _ _ _) _ _) fun _ _ y t rt _ hy => ⟨fun {x t'} h => ?_⟩
  · refine WEnds.bind (blocks_frame slot.blocks r (e ▸ g)) fun rs u1 q1 ⟨f1,h1⟩ => ?_
    refine WEnds.bind (grindCheckIf_held slot.last _ f1.reach (f1.calm (e ▸ g))) fun _ u2 q2 ⟨r2,l2,g2⟩ => ?_
    refine WEnds.bind (sample_held r2.state g2 r2.size) fun x u3 q3 ⟨q3',nw,z,gn⟩ => ?_
    refine WEnds.pure ⟨⟨reach_quiet r2 q3',Nat.le_trans f1.size (Nat.le_trans l2 q3'.size),held_none gn,
      fun _ => gn⟩,fun v m => ?_,nw,z⟩
    obtain ⟨vs,mvs,mv⟩ := List.mem_flatten.mp m
    exact (h1 vs mvs v mv).grow (Nat.le_trans l2 q3'.size)
  · change (do return (← Mux.mux y.1 slot.last _,← Mux.mux y.2 slot.last _) : Build _).run t = _ at h
    obtain ⟨⟨a,t1⟩,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨b,t2⟩,hb,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨qa,fa⟩ := Mux.list_from ha rt.state (fun v m => (hy.1 v m).1) fun v m => by
      rw [List.eq_of_mem_replicate m]; rfl
    have sta := qa.state rt.state
    have qb := Mux.val_quiet _ _ _ hb sta.size
    refine ⟨fun v m => ?_,mux_newVal hb sta (Nat.le_trans rt.size qa.size) ⟨hy.2.1,hy.2.2⟩ ⟨newVal_zero,rfl⟩⟩
    refine ((fa v m).1.query sta rt.size (fun c mc => ?_) (fa v m).2).grow qb.size
    rcases List.mem_append.mp mc with mc | mc
    · exact (hy.1 c mc).grow qa.size
    · rw [List.eq_of_mem_replicate mc]; exact queryVal_zero

/-- The next branch of a level keeps the frame. Its first query sample is new with offset zero, and its value has
offset zero and is allocated. -/
theorem nextBranch_frame {s₁ : Builder} (slot : Universal.Whir.Level) (root : Digest) {first : Val}
    (r : Reach [] s₁ s) (g : tr.sponge.ground = none) (hf : NewVal s₁.parent.size first ∧ first.offset = 0) :
    WEnds s tr (Transcript.switched slot.next
      ((root, List.replicate slot.ood.length (Val.constant 0)), Val.constant 0, first) do
        let root ← Transcript.nextDigest
        let ood ← slot.ood.mapM fun sample => Transcript.switched sample (Val.constant 0) Transcript.sample
        let value ← Transcript.nextScalar
        Transcript.grindCheckIf slot.next LeanVM.Parameters.Whir.queryGrindingBits
        return ((root, ood), (value, ← Transcript.sample)))
      fun p u t => Frame s₁ s tr t u ∧ (NewVal s₁.parent.size p.2.2 ∧ p.2.2.offset = 0) ∧ p.2.1.offset = 0 ∧
        Below t.parent.size p.2.1 := by
  refine switched_held (R := fun (p : (Digest × List Val) × Val × Val) t =>
    (NewVal s₁.parent.size p.2.2 ∧ p.2.2.offset = 0) ∧ p.2.1.offset = 0 ∧ Below t.parent.size p.2.1)
    (fun q h => ⟨h.1,h.2.1,fun w m => Nat.lt_of_lt_of_le (h.2.2 w m) q.size⟩) r
    (held_none g) (fun _ => ⟨hf,rfl,fun w m => by simp [cellWords,Val.constant] at m⟩) (fun tr' e => ?_)
    (fun _ => Mux.prod_quiet (fun _ _ => Mux.prod_quiet (fun _ _ => Mux.vector_quiet _ _ _)
      (fun _ _ => Mux.list_quiet (fun _ _ => Mux.val_quiet _ _ _) _ _) _ _)
      (fun _ _ => Mux.prod_quiet (fun _ _ => Mux.val_quiet _ _ _) (fun _ _ => Mux.val_quiet _ _ _) _ _) _ _)
    fun _ _ y t rt _ hy => ⟨fun {x t'} h => ?_⟩
  · refine WEnds.bind (nextDigest_frame r.state) fun d u1 q1 ⟨q1',_,g1⟩ => ?_
    have r1 := reach_quiet r q1'
    refine WEnds.bind (WEnds.mapList _ (fun _ u t => Frame s₁ q1 u1 t u) (.refl r1 (held_none g1))
      fun sel _ _ u q fq => (switchedSample_held sel fq.reach fq.held).imp fun _ _ _ h => fq.trans h.1)
      fun ood u2 q2 f2 => ?_
    refine WEnds.bind (nextScalar_frame f2.reach.state) fun v u3 q3 ⟨q3',ev,hi,_,g3⟩ => ?_
    have r3 := reach_quiet f2.reach q3'
    refine WEnds.bind (grindCheckIf_held slot.next _ r3 g3) fun _ u4 q4 ⟨r4,l4,g4⟩ => ?_
    refine WEnds.bind (sample_held r4.state g4 r4.size) fun x u5 q5 ⟨q5',nw,z,gn⟩ => ?_
    refine WEnds.pure ⟨⟨reach_quiet r4 q5',Nat.le_trans q1'.size (Nat.le_trans f2.size (Nat.le_trans q3'.size
      (Nat.le_trans l4 q5'.size))),held_none gn,fun _ => gn⟩,⟨nw,z⟩,by rw [ev]; rfl,fun w m => ?_⟩
    subst ev
    simp only [cellWords,Val.fromLimbs,Vector.toList_mk,List.mem_cons,List.not_mem_nil,or_false] at m
    have := Nat.le_trans l4 q5'.size
    rcases m with rfl | rfl | rfl <;> word_omega
  · change (do return (← Mux.mux y.1 slot.next _,← Mux.mux y.2 slot.next _) : Build _).run t = _ at h
    obtain ⟨⟨a,t1⟩,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨b,t2⟩,hb,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have qa := (Mux.prod_quiet (fun _ _ => Mux.vector_quiet _ _ _)
      (fun _ _ => Mux.list_quiet (fun _ _ => Mux.val_quiet _ _ _) _ _) _ _) ha rt.state.size
    have sta := qa.state rt.state
    change (do return (← Mux.mux y.2.1 slot.next _,← Mux.mux y.2.2 slot.next _) : Build _).run t1 = _ at hb
    obtain ⟨⟨c,t3⟩,hc,hb⟩ := Option.bind_eq_some_iff.mp hb
    obtain ⟨⟨d,t4⟩,hd,hb⟩ := Option.bind_eq_some_iff.mp hb
    cases hb
    obtain ⟨fc,zc,qc⟩ := mux_from hc sta hy.2.1 rfl
    have stc := qc.state sta
    refine ⟨mux_newVal hd stc (Nat.le_trans rt.size (qa.trans qc).size) hy.1 hf,zc,fun w m => ?_⟩
    refine Nat.lt_of_lt_of_le (fc.below stc (fun a ma w' mw => ?_) w m) (Mux.val_quiet _ _ _ hd stc.size).size
    rcases List.mem_cons.mp ma with rfl | ma
    · exact Nat.lt_of_lt_of_le (hy.2.2 w' mw) (qa.trans qc).size
    · rw [List.mem_singleton.mp ma] at mw; simp [cellWords,Val.constant] at mw

end

end VerifierCircuit.Proof.Pins
