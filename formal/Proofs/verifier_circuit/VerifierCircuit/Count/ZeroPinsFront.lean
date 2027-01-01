module

public import VerifierCircuit.Count.ZeroPinsBus
public import VerifierCircuit.Count.ZeroPinsKeccak
public import VerifierCircuit.Count.ZeroPinsSizes
public import VerifierCircuit.Proof.AsmUBase
public import VerifierCircuit.Proof.FinishWhirUProductRecorded
public import VerifierCircuit.Proof.ComposePinsUWalk
import Batteries.Control.Lemmas

/-! # The copy class of word 0 after the front

The recording of the public words, the transcript seed and the walk of a range keeps `ZeroPins`. The walk follows
`Pins.Front.walkU_pins`; each phase with assertions supplies `ZeroSafe` or plain cells at its assertions.
-/

@[expose] public section

namespace VerifierCircuit.Count

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Spec.VerifierCircuit.Universal Proof Proof.Pins
open Proof.Pins.Front
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

theorem vector_inv {α β : Type} {n : Nat} (v : Vector α n) (f : α → Build β) {I : Builder → Prop}
    (h : ∀ x, ∀ {s y t}, (f x).run s = some (y,t) → I s → I t) :
    ∀ {s y t}, (v.mapM f).run s = some (y,t) → I s → I t := by
  intro s y t run hs
  have eq : Array.toList <$> (Vector.toArray <$> v.mapM f) = v.toList.mapM f := by
    rw [Vector.toArray_mapM, Array.toList_mapM]; rfl
  have list : (v.toList.mapM f).run s = some (y.toList,t) := by rw [← eq]; simp only [StateT.run_map,run]; rfl
  clear run eq
  generalize v.toList = xs at list
  generalize y.toList = ys at list
  induction xs generalizing s ys with
  | nil => simp at list; obtain ⟨-,rfl⟩ := list; exact hs
  | cons x xs ih =>
    rw [List.mapM_cons] at list
    obtain ⟨z, u, hx, rest⟩ := build_bind list
    obtain ⟨zs, u', hxs, done⟩ := build_bind rest
    cases done
    exact ih (h x hx hs) zs hxs

theorem publicWords_zero {i : Vector UInt8 32} {ws : Digest} {b : Builder}
    (run : (publicWords i).run {} = some (ws,b)) :
    ZeroPins b := by
  refine (vector_inv _ _ (I := fun s => PinState s ∧ ZeroPins s) (fun k s y t run ⟨st, hs⟩ => ?_) run
    ⟨initial_pinState, ZeroPins.initial⟩).2
  obtain ⟨w, s1, hw, run⟩ := build_bind run
  obtain ⟨_, s2, he, run⟩ := build_bind run
  obtain ⟨bs, s3, hb, run⟩ := build_bind run
  obtain ⟨p, s4, hp, run⟩ := build_bind run
  obtain ⟨l, s5, hl, done⟩ := build_bind run
  cases done
  have q1 := Pins.Word.free_quiet _ hw st.size
  have st1 := q1.state st
  have fresh : w = s.parent.size ∧ s1.constants = s.constants ∧ s1.parent.size = s.parent.size + 1 := by
    simp only [Word.free, StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind] at hw
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hw)
    exact ⟨st.size.symm, rfl, by simp⟩
  have al1 : Alone s1 w := alone_new q1 st (Nat.le_of_eq fresh.1.symm)
    (by rw [fresh.2.2, fresh.1]; exact Nat.lt_succ_self _)
    (fun k hk => by rw [fresh.2.1] at hk; have := st.cached k w hk; rw [fresh.1] at this; exact Nat.lt_irrefl _ this)
  have q2 := Pins.Word.expose_quiet _ he st1.size
  have st2 := q2.state st1
  have st3 := (bits_reach (old := [w]) hb st2 (by simp)).1.state
  have z3 := bits_zero hb st2 ((hs.quiet st q1).quiet st1 q2) (al1.quiet q2)
  have q4 := Pins.pack_quiet _ _ hp st3.size
  have q5 := Pins.Val.limbs_quiet _ hl (q4.state st3).size
  exact ⟨(q4.trans q5).state st3, z3.quiet st3 (q4.trans q5)⟩

private theorem exposeCalm (v : Val) : Calm (do
    let limbs ← (liftM v.limbs : Walk Ext)
    for w in limbs do (liftM (Word.expose w) : Walk Unit)
    return limbs) := by
  refine Calm.bind (Calm.lift (Val.limbs_quiet v)) fun e => ?_
  let step (i : Word) (_ : PUnit) : Walk (ForInStep PUnit) := do liftM (Word.expose i); pure (.yield ())
  change Calm (do let _ ← forIn e.toArray PUnit.unit step; pure e)
  rw [← Array.forIn_toList]
  exact Calm.bind (Calm.loop fun i _ => Calm.bind (Calm.lift (Word.expose_quiet i)) fun _ => Calm.pure _)
    fun _ => Calm.pure _

/-- The walk of a range from a separate builder with `ZeroPins` and a transcript without a held challenge ends with
`ZeroPins`. The steps follow `Pins.Front.walkU_pins`. -/
theorem walkU_zero {l : LeanVM.Protocol.Verifier.Layout} {r : Range} {ws : Digest} {tr tr' : Transcript} {s t : Builder}
    {res : Universal.WalkResult} (stack : l.stackLog < 64) (st : PinState s) (z : ZeroPins s)
    (g : tr.sponge.ground = none) (run : ((Universal.walk l r ws).run tr).run s = some ((res,tr'),t)) :
    ZeroPins t := by
  unfold Universal.walk at run
  obtain ⟨⟨counts,rows⟩,tr1,s1,h1,k1⟩ := walk_bind run
  obtain ⟨r1,_,g1,hc,_,hin,hdist,len⟩ := readAnnouncedU_steps stackingFresh l r stack _ _ _ h1 (Reach.refl st) g
  obtain ⟨z1,base⟩ := readAnnouncedU_zeroBase l r _ _ _ h1 (Reach.refl st) g z
  obtain ⟨placements,tr2,s2,h2,k2⟩ := walk_bind k1
  obtain ⟨h2,e2⟩ := lift_run h2
  obtain ⟨r2,le2,_⟩ := placementsU_steps (s₀ := s) l hin _ _ h2 r1
  have z2 := placementsU_zero_of_base (s₀ := s) l hin base _ _ h2 r1 z1
  obtain ⟨root,tr3,s3,h3,k3⟩ := walk_bind k2
  obtain ⟨q3,cells,g3⟩ := (Pins.Whir.nextDigest_frame r2.state).run h3
  obtain ⟨ood,tr4,s4,h4,k4⟩ := walk_bind k3
  clear run k1 k2 k3
  have M := fenced_mark (List.range s2.parent.size) s3.parent.size
  have o := fencedOk (List.range s2.parent.size) (n := s3.parent.size)
  obtain ⟨r4,le4,g4,q4⟩ := Steps.calm (readOodU_calm _) _ _ _ h4 (Reach.refl (q3.state r2.state)) g3
  have z4 := (z2.quiet r2.state q3).quiet (q3.state r2.state) q4
  have fb {v : Val} (h : Marked (Late s.parent.size) s1 v) :
      Marked (Fenced (List.range s2.parent.size) s3.parent.size) s4 v :=
    (h.imp fun _ h => h.2).fence_below le2 (q3.size.trans q4.size)
  have sel (u9 : Builder) (ev : List TableEvaluations)
      (hev : ∀ r ∈ ev, Marks (Fenced (List.range s2.parent.size) s3.parent.size) u9 r.1 ∧
        Marks (Fenced (List.range s2.parent.size) s3.parent.size) u9 r.2) :
      Marks (Fenced (List.range s2.parent.size) s3.parent.size) u9 ev[LeanVM.Protocol.Verifier.opKeccak]!.1 ∧
        Marks (Fenced (List.range s2.parent.size) s3.parent.size) u9 ev[LeanVM.Protocol.Verifier.opKeccak]!.2 := by
    by_cases hin : LeanVM.Protocol.Verifier.opKeccak < ev.length
    · rw [getElem!_pos ev _ hin]; exact hev _ (List.getElem_mem hin)
    · rw [getElem!_neg ev _ hin]; constructor <;> intro _ m <;> cases m
  refine busTablesU_zero (R := fun _ _ => True) l counts placements rows len (fun v m => fb (hc.depth v m))
    (fun h m v mv => fb (hc.heights h m v mv)) (fun h m => (hdist h m).distinct)
    (fun u9 tr9 bus ev le9 hpt hev => ?steps) (fun u9 tr9 bus ev le9 hpt hev => ?keep) _ _ _ k4 r4 g4 z4
  case steps =>
    have sl := sel u9 ev hev
    generalize ev[LeanVM.Protocol.Verifier.opKeccak]! = e at sl ⊢
    obtain ⟨pt,vs⟩ := e
    refine Steps.bind (Steps.calm Calm.sample) fun u10 tr10 c le10 q10 => ?_
    refine Steps.bind (Steps.calm (by repeat calm_step)) fun u11 tr11 claims le11 q11 => ?_
    have q911 := q10.trans q11
    refine Steps.bind (Steps.markQ (keccakClaims_quiet _ _) (fun u le => o u le) (keccakClaims_marked M
      (fun v m => (sl.2 v (List.mem_of_mem_drop (List.mem_of_mem_take m))).quiet M q911)
      (fun v m => (sl.2 v (List.mem_of_mem_drop (List.mem_of_mem_take m))).quiet M q911)))
      fun u12 tr12 ⟨⟨out,ov⟩,ins,iv⟩ le12 ⟨q12,hk⟩ => ?_
    dsimp only
    split
    · next height hh =>
      have hm : Marks (Fenced (List.range s2.parent.size) s3.parent.size) u12 height.entries := fun v m =>
        (fb (hc.heights height (List.mem_of_getElem? hh) v m)).fenced_grow (by omega)
      refine Steps.bind (keccakU_steps height _ hm (sl.1.quiet M (q911.trans q12)) hk.1 hk.2.1 hk.2.2.2)
        fun u13 tr13 ks le13 _ => ?_
      refine Steps.bind (Steps.calm (ringSwitchU_calm _ _ _)) fun u14 tr14 rs le14 _ => ?_
      refine Steps.bind (Steps.calm (by exact Calm.list fun v => exposeCalm v)) fun u15 tr15 bp le15 _ => ?_
      refine Steps.bind (Steps.calm (exposeCalm _)) fun u16 tr16 bv le16 _ => ?_
      refine Steps.bind (Steps.calm (Calm.guard _)) fun u17 tr17 _ le17 _ => ?_
      refine Steps.bind (Steps.calm Calm.sample) fun u18 tr18 a le18 _ => ?_
      refine Steps.bind (Steps.calm (Calm.lift (powers_quiet _ _))) fun u19 tr19 scales le19 _ => ?_
      refine Steps.bind (Steps.calm (Calm.lift (dot_quiet _ _))) fun u20 tr20 target le20 _ => ?_
      exact Steps.pure trivial
    · intro _ _ _ run; simp [StateT.run_failure,Option.failure_eq_none] at run
  case keep =>
    have sl := sel u9 ev hev
    generalize ev[LeanVM.Protocol.Verifier.opKeccak]! = e at sl ⊢
    obtain ⟨pt,vs⟩ := e
    refine ZKeeps.bind (Steps.calm Calm.sample) (ZKeeps.calm Calm.sample) fun u10 tr10 c le10 q10 => ?_
    refine ZKeeps.bind (Steps.calm (by repeat calm_step)) (ZKeeps.calm (by repeat calm_step))
      fun u11 tr11 claims le11 q11 => ?_
    have q911 := q10.trans q11
    refine ZKeeps.bind (Steps.markQ (keccakClaims_quiet _ _) (fun u le => o u le) (keccakClaims_marked M
      (fun v m => (sl.2 v (List.mem_of_mem_drop (List.mem_of_mem_take m))).quiet M q911)
      (fun v m => (sl.2 v (List.mem_of_mem_drop (List.mem_of_mem_take m))).quiet M q911)))
      (ZKeeps.quiet (keccakClaims_quiet _ _)) fun u12 tr12 ⟨⟨out,ov⟩,ins,iv⟩ le12 ⟨q12,hk⟩ => ?_
    dsimp only
    split
    · next height hh =>
      have hm : Marks (Fenced (List.range s2.parent.size) s3.parent.size) u12 height.entries := fun v m =>
        (fb (hc.heights height (List.mem_of_getElem? hh) v m)).fenced_grow (by omega)
      refine ZKeeps.bind (keccakU_steps height _ hm (sl.1.quiet M (q911.trans q12)) hk.1 hk.2.1 hk.2.2.2)
        (keccakU_zero height _ hm (sl.1.quiet M (q911.trans q12)) hk.1 hk.2.1 hk.2.2.2) fun u13 tr13 ks le13 _ => ?_
      refine ZKeeps.calm_bind (ringSwitchU_calm _ _ _) fun u14 tr14 rs => ?_
      refine ZKeeps.calm_bind (by exact Calm.list fun v => exposeCalm v) fun u15 tr15 bp => ?_
      refine ZKeeps.calm_bind (exposeCalm _) fun u16 tr16 bv => ?_
      refine ZKeeps.calm_bind (Calm.guard _) fun u17 tr17 _ => ?_
      refine ZKeeps.calm_bind Calm.sample fun u18 tr18 a => ?_
      refine ZKeeps.calm_bind (Calm.lift (powers_quiet _ _)) fun u19 tr19 scales => ?_
      refine ZKeeps.calm_bind (Calm.lift (dot_quiet _ _)) fun u20 tr20 target => ?_
      exact ZKeeps.pure _
    · intro _ _ _ run; simp [StateT.run_failure,Option.failure_eq_none] at run

/-- The front recording of a range with its layout ends with `ZeroPins`, for any input and proof hints. -/
theorem recordedFrontU_zeroPins {l : LeanVM.Protocol.Verifier.Layout} {r : Range} {code : List K} {i : Vector UInt8 32}
    {u : LeanVM.Protocol.Compile.Bytes} {f : FrontTraceU} (hr : r.layout code = some l)
    (front : recordedFrontU l r code i u f) : ZeroPins f.builder := by
  obtain ⟨ws, b, t, a, pub, seed, walk⟩ := frontU_parts front
  have p1 := (publicWords_pins _ pub initial_pinState).state
  have q := Pins.Transcript.new_quiet _ _ _ seed p1.size
  have g : t.sponge.ground = none := by
    unfold Transcript.new at seed
    obtain ⟨sp,_,hsp,e⟩ := build_bind seed
    cases e
    unfold Sponge.new at hsp
    obtain ⟨_,_,_,hsp⟩ := build_bind hsp
    obtain ⟨_,_,_,hsp⟩ := build_bind hsp
    cases hsp; rfl
  have stack := (range_layout_window hr).1.2
  exact walkU_zero (by unfold LeanVM.Parameters.Whir.maxLogStack at stack; omega) (q.state p1)
    ((publicWords_zero pub).quiet p1 q) g walk

end VerifierCircuit.Count
