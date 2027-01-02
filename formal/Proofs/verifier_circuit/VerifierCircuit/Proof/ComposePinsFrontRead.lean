module

public import VerifierCircuit.Proof.ComposePinsFrontMark
import LeanPcs.Field
import Batteries.Control.Lemmas

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Front

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The three consecutive words from `n` on. -/
def trip (n : Nat) : Ext := #v[n, n + 1, n + 2]

/-- A transcript read whose cells are the three words from `n` on. -/
def three (n : Nat) : Val := Val.fromLimbs (trip n)

theorem walk_bind {α β : Type} {f : Walk α} {g : α → Walk β} {tr tr' : Transcript} {s t : Builder} {y : β}
    (run : ((f >>= g).run tr).run s = some ((y,tr'),t)) :
    ∃ x tr1 u, (f.run tr).run s = some ((x,tr1),u) ∧ ((g x).run tr1).run u = some ((y,tr'),t) := by
  rw [StateT.run_bind] at run
  obtain ⟨⟨⟨x,tr1⟩,u⟩,h1,h2⟩ := Option.bind_eq_some_iff.mp run
  exact ⟨x,tr1,u,h1,h2⟩

theorem build_bind {α β : Type} {f : Build α} {g : α → Build β} {s t : Builder} {y : β}
    (run : (f >>= g).run s = some (y,t)) : ∃ x u, f.run s = some (x,u) ∧ (g x).run u = some (y,t) := by
  obtain ⟨⟨x,u⟩,h1,h2⟩ := Option.bind_eq_some_iff.mp run
  exact ⟨x,u,h1,h2⟩

theorem lift_run {α : Type} {f : Build α} {tr tr' : Transcript} {s t : Builder} {x : α}
    (run : ((liftM f : Walk α).run tr).run s = some ((x,tr'),t)) : f.run s = some (x,t) ∧ tr' = tr := by
  obtain ⟨⟨y,u⟩,h1,h2⟩ := Option.bind_eq_some_iff.mp run
  cases h2; exact ⟨h1,rfl⟩

theorem word_run {tr tr' : Transcript} {s t : Builder} {w : Word}
    (run : (Transcript.word.run tr).run s = some ((w,tr'),t)) :
    w = s.values.size ∧ t.values.size = s.values.size + 1 ∧ t.parent.size = s.parent.size + 1 ∧
      t.constants = s.constants ∧ tr'.sponge = tr.sponge := by
  simp [Transcript.word,Transcript.read,Word.free,StateT.run_bind] at run
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := run
  simp

/-- A transcript word is a new alone word. -/
theorem word_alone {tr tr' : Transcript} {s t : Builder} {w : Word}
    (run : (Transcript.word.run tr).run s = some ((w,tr'),t)) (st : PinState s) :
    w = s.parent.size ∧ t.parent.size = s.parent.size + 1 ∧ Alone t w ∧ Quiet s t ∧ tr'.sponge = tr.sponge := by
  obtain ⟨rfl,_,hp,hc,hs⟩ := word_run run
  have q := Transcript.word_quiet tr run st.size
  refine ⟨st.size.symm,hp,alone_new q st (Nat.le_of_eq st.size) (by rw [hp,st.size]; exact Nat.lt_succ_self _)
    fun k h => ?_,q,hs⟩
  rw [hc] at h
  have := st.cached k _ h
  rw [st.size] at this; exact Nat.lt_irrefl _ this

theorem trip_alone {t : Builder} {n : Nat} (h0 : Alone t n) (h1 : Alone t (n + 1)) (h2 : Alone t (n + 2)) :
    AloneCells t (trip n) := by
  intro i
  refine .inr ⟨?_,fun j ne e => ne (Fin.ext ?_)⟩
  · match i with
    | ⟨0,_⟩ => exact h0
    | ⟨1,_⟩ => exact h1
    | ⟨2,_⟩ => exact h2
  · match i, j with
    | ⟨0,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ => rfl
    | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ =>
      simp [trip] at e

/-- Three transcript words are the three new alone words from the old size on. -/
theorem next_run {tr tr' : Transcript} {s t : Builder} {v : Val}
    (run : (Transcript.next.run tr).run s = some ((v,tr'),t)) (st : PinState s) :
    v = three s.parent.size ∧ t.parent.size = s.parent.size + 3 ∧ AloneCells t (trip s.parent.size) ∧ Quiet s t ∧
      tr'.sponge = tr.sponge := by
  unfold Transcript.next at run
  obtain ⟨a,tr1,s1,h1,run⟩ := walk_bind run
  obtain ⟨b,tr2,s2,h2,run⟩ := walk_bind run
  obtain ⟨c,tr3,s3,h3,run⟩ := walk_bind run
  cases run
  obtain ⟨rfl,p1,a1,q1,r1⟩ := word_alone h1 st
  have st1 := q1.state st
  obtain ⟨rfl,p2,a2,q2,r2⟩ := word_alone h2 st1
  have st2 := q2.state st1
  obtain ⟨rfl,p3,a3,q3,r3⟩ := word_alone h3 st2
  rw [p1] at a2 p2; rw [p2] at a3 p3
  refine ⟨by rw [p2,p1]; rfl,by rw [p3],trip_alone ((a1.quiet q2).quiet q3) (a2.quiet q3) a3,
    (q1.trans q2).trans q3,by rw [r3,r2,r1]⟩

theorem duplex_ground {p p' : Sponge} {s t : Builder} (run : p.duplex.run s = some (p',t)) : p'.ground = p.ground := by
  unfold Sponge.duplex at run
  obtain ⟨_,u,_,run⟩ := build_bind run
  obtain ⟨_,w,_,run⟩ := build_bind run
  cases run; rfl

theorem absorb_ground {p p' : Sponge} {v : Val} {tag : UInt64} {s t : Builder}
    (run : (p.absorb v tag).run s = some (p',t)) : p'.ground = p.ground := by
  unfold Sponge.absorb at run
  obtain ⟨_,u,_,run⟩ := build_bind run
  dsimp only at run
  split at run
  · obtain ⟨q,w,hq,run⟩ := build_bind run
    cases run; dsimp only; exact duplex_ground hq
  · cases run; rfl

theorem observe_ground {tr tr' : Transcript} {s t : Builder} {v : Val}
    (run : ((Transcript.observe v).run tr).run s = some (((),tr'),t)) : tr'.sponge.ground = tr.sponge.ground := by
  unfold Transcript.observe at run
  obtain ⟨_,tr1,s1,h1,run⟩ := walk_bind run
  cases h1
  obtain ⟨p,tr2,s2,h2,run⟩ := walk_bind run
  obtain ⟨h3,rfl⟩ := lift_run h2
  cases run
  exact absorb_ground h3

/-- A scalar read is the three new alone words from the old size on. -/
theorem nextScalar_run {tr tr' : Transcript} {s t : Builder} {v : Val}
    (run : (Transcript.nextScalar.run tr).run s = some ((v,tr'),t)) (st : PinState s) :
    v = three s.parent.size ∧ s.parent.size + 3 ≤ t.parent.size ∧ AloneCells t (trip s.parent.size) ∧ Quiet s t ∧
      tr'.sponge.ground = tr.sponge.ground := by
  unfold Transcript.nextScalar at run
  obtain ⟨a,tr1,s1,h1,run⟩ := walk_bind run
  obtain ⟨_,tr2,s2,h2,run⟩ := walk_bind run
  cases run
  obtain ⟨rfl,p1,al,q1,r1⟩ := next_run h1 st
  have q2 := Transcript.observe_quiet _ tr1 h2 (q1.values st.size)
  exact ⟨rfl,by rw [← p1]; exact q2.size,al.quiet q2,q1.trans q2,by rw [observe_ground h2,r1]⟩

/-- Scalar reads are reads at spaced new alone words. -/
theorem nextScalars_run {xs : List Nat} {tr tr' : Transcript} {s t : Builder} {vs : List Val}
    (run : ((xs.mapM fun _ => Transcript.nextScalar).run tr).run s = some ((vs,tr'),t)) (st : PinState s) :
    ∃ ns : List Nat, vs = ns.map three ∧ ns.length = xs.length ∧ ns.Pairwise (fun a b => a + 3 ≤ b) ∧
      (∀ n ∈ ns, s.parent.size ≤ n ∧ n + 3 ≤ t.parent.size ∧ AloneCells t (trip n)) ∧ Quiet s t ∧
      tr'.sponge.ground = tr.sponge.ground := by
  induction xs generalizing tr s vs with
  | nil => cases run; exact ⟨[],rfl,rfl,.nil,by simp,Quiet.refl _,rfl⟩
  | cons x xs ih =>
    rw [List.mapM_cons] at run
    obtain ⟨v,tr1,s1,h1,run⟩ := walk_bind run
    obtain ⟨ws,tr2,s2,h2,run⟩ := walk_bind run
    cases run
    obtain ⟨rfl,b1,a1,q1,g1⟩ := nextScalar_run h1 st
    obtain ⟨ns,rfl,len,pw,hn,q2,g2⟩ := ih h2 (q1.state st)
    refine ⟨s.parent.size :: ns,rfl,by simp [len],List.pairwise_cons.mpr ⟨fun n m => ?_,pw⟩,fun n m => ?_,
      q1.trans q2,by rw [g2,g1]⟩
    · exact Nat.le_trans b1 (hn n m).1
    · rcases List.mem_cons.mp m with rfl | m
      · exact ⟨Nat.le_refl _,Nat.le_trans b1 q2.size,a1.quiet q2⟩
      · obtain ⟨lo,hi,al⟩ := hn n m
        exact ⟨Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 3) b1) lo,hi,al⟩

/-- A sample from a transcript without a held challenge has offset 0 and no cells or a new gate output. -/
theorem sample_run {tr tr' : Transcript} {s t : Builder} {v : Val}
    (run : (Transcript.sample.run tr).run s = some ((v,tr'),t)) (size : s.parent.size = s.values.size)
    (g : tr.sponge.ground = none) :
    v.offset = 0 ∧ (v.cells = none ∨ ∃ u a b c d, Quiet s u ∧ (gate a b c).run u = some (d,t) ∧ v.cells = some d) ∧
      Quiet s t ∧ tr'.sponge.ground = none := by
  have q := Transcript.sample_quiet tr run size
  unfold Transcript.sample at run
  obtain ⟨_,tr1,s1,h1,run⟩ := walk_bind run
  cases h1
  obtain ⟨⟨x,p⟩,tr2,s2,h2,run⟩ := walk_bind run
  obtain ⟨h3,rfl⟩ := lift_run h2
  obtain ⟨_,tr3,s3,h4,run⟩ := walk_bind run
  cases h4; cases run
  unfold Sponge.sample at h3
  rw [g] at h3
  obtain ⟨p1,u,hd,run⟩ := build_bind h3
  obtain ⟨c,w,hc,run⟩ := build_bind run
  cases run
  have qd := Sponge.duplex_quiet _ hd size
  refine ⟨?_,?_,q,by simp [duplex_ground hd,g]⟩
  · rw [add_offset hc]; exact add_zero 0
  · rcases add_run hc rfl rfl with ⟨_,h,_⟩ | ⟨_,d,hd',h⟩
    · exact .inl h
    · exact .inr ⟨u,_,_,_,d,qd,hd',h⟩

section
variable {ok : Builder → Prop} {G : Builder → Ext → Prop} {s : Builder} {tr : Transcript}

theorem nextScalar_marked (M : Mark ok G) : WEnds ok s tr Transcript.nextScalar fun t v => Marked G t v := by
  intro v tr' t run st o g
  obtain ⟨rfl,_,al,q,g'⟩ := nextScalar_run run st
  refine ⟨g'.trans g,?_⟩
  rintro _ ⟨⟩
  exact M.fresh q st o (fun i => .inr (by match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => simp [trip])) al

theorem nextScalars_marked (M : Mark ok G) (n : Nat) :
    WEnds ok s tr (Transcript.nextScalars n) fun t vs => ∀ v ∈ vs, Marked G t v :=
  WEnds.list M (fun q h => h.quiet M q) (fun _ => Transcript.nextScalar_quiet) fun _ _ _ _ _ => nextScalar_marked M

theorem sample_scaler (M : Mark ok G) : WEnds ok s tr Transcript.sample fun t v => Scaler G t v := by
  intro v tr' t run st o g
  obtain ⟨off,cs,_,g'⟩ := sample_run run st.size g
  refine ⟨g',fun _ => off,?_⟩
  rcases cs with h | ⟨u,a,b,c,d,qu,hd,h⟩
  · exact Marked.none h
  · intro x hx; rw [h] at hx; cases hx; exact M.after qu st o hd

theorem samples_scaler (M : Mark ok G) (n : Nat) :
    WEnds ok s tr (Transcript.samples n) fun t vs => ∀ v ∈ vs, Scaler G t v :=
  WEnds.list M (fun q h => h.quiet M q) (fun _ => Transcript.sample_quiet) fun _ _ _ _ _ => sample_scaler M

end

end VerifierCircuit.Proof.Pins.Front
