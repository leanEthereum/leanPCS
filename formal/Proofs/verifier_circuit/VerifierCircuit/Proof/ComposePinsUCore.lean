module

public import VerifierCircuit.Proof.ComposePinsUQuiet
import LeanPcs.Field
import Batteries.Control.Lemmas

/-! # The fence, the selections and the switched steps of the universal walk

After the root the universal walk reads values of earlier steps as selectors, such as the one-hots of the sizes, the row
bits and the placements. `Fenced old n` marks the allocated cells of word 0, of words of `old` and of words from `n`
on. An assertion of fenced sides keeps each alone word outside `old` alone, so the root stays alone where `old` holds
the words before it. A selection of fenced values is fenced. A switched step keeps the frame of its step on both
branches. The switched sumcheck performs no join and returns fenced values, and its claim is alone and new after a
last round that is not switched off.
-/

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Front

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- Word 0, a word of `old` or a word from `n` on. -/
abbrev Fence (old : List Word) (n : Nat) (w : Word) : Prop := w = 0 ∨ w ∈ old ∨ n ≤ w

/-- Allocated cells of word 0, of words of `old` or of words from `n` on. -/
abbrev Fenced (old : List Word) (n : Nat) : Builder → Ext → Prop := fun s x => Off (Fence old n) s x ∧ Bound s x

/-- Word 0 and each word from the size of the builder on lie in the fence. -/
abbrev FencedOk (old : List Word) (n : Nat) : Builder → Prop := fun s => Up (Fence old n) s ∧ True

/-- `Fenced old n` is a mark. -/
theorem fenced_mark (old : List Word) (n : Nat) : Mark (FencedOk old n) (Fenced old n) :=
  (off_mark _).and bound_mark

/-- A builder of size at least `n` satisfies `FencedOk old n`. -/
theorem fencedOk (old : List Word) {n : Nat} (s : Builder) (h : n ≤ s.parent.size) : FencedOk old n s :=
  ⟨⟨.inl rfl,fun _ hw => .inr (.inr (Nat.le_trans h hw))⟩,trivial⟩

section
variable {old : List Word} {n : Nat} {s t : Builder} {v : Val}

/-- Cells new since `n` are fenced. -/
theorem Marked.fenced (h : Marked (Late n) s v) : Marked (Fenced old n) s v :=
  fun x hx => ⟨fun i => ((h x hx).1 i).elim .inl fun le => .inr (.inr le),(h x hx).2⟩

/-- Fenced cells stay fenced in a larger builder. -/
theorem Marked.fenced_grow (h : Marked (Fenced old n) s v) (le : s.parent.size ≤ t.parent.size) :
    Marked (Fenced old n) t v :=
  fun x hx => ⟨(h x hx).1,fun i => Nat.lt_of_lt_of_le ((h x hx).2 i) le⟩

/-- Fenced values stay fenced in a larger builder. -/
theorem Marks.fenced_grow {xs : List Val} (h : Marks (Fenced old n) s xs) (le : s.parent.size ≤ t.parent.size) :
    Marks (Fenced old n) t xs :=
  fun v m => (h v m).fenced_grow le

/-- Cells allocated below `m` are fenced by the words below `m`. -/
theorem Marked.fence_below {m : Nat} (h : Marked Bound s v) (hs : s.parent.size ≤ m) (ht : m ≤ t.parent.size) :
    Marked (Fenced (List.range m) n) t v :=
  fun x hx => ⟨fun i => .inr (.inl (List.mem_range.mpr (Nat.lt_of_lt_of_le (h x hx i) hs))),
    fun i => Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (h x hx i) hs) ht⟩

/-- Fenced cells touch only word 0, old words and new words. -/
theorem Marked.fenced_touched {s₀ : Builder} (h : Marked (Fenced old s₀.parent.size) s v) : Touched old s₀ s v :=
  fun x hx w m => by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
    rcases (h x hx).1 ⟨i,by simpa using hi⟩ with z | o | big
    · exact .inl (by simpa using z)
    · exact .inr (.inl (by simpa using o))
    · exact .inr (.inr (.inl (by simpa using big)))

/-- A quiet walk with fenced results keeps the reach, as `Steps.late` does with late results. -/
theorem Steps.fence {α : Type} {s₀ : Builder} {tr : Transcript} {f : Walk α} {R : Builder → α → Prop}
    (qf : WalkQuietly f) (h : WEnds (FencedOk old s₀.parent.size) s tr f R) : Steps old s₀ s tr f R :=
  fun _ _ _ run r g => Steps.quiet qf h (fencedOk old s r.size) _ _ _ run r g

/-- A quiet action with fenced results keeps the reach, as `BSteps.late` does with late results. -/
theorem BSteps.fence {α : Type} {s₀ : Builder} {f : Build α} {R : Builder → α → Prop} (qf : Quietly f)
    (h : Ends (FencedOk old s₀.parent.size) s f R) : BSteps old s₀ s f R :=
  fun _ _ run r => BSteps.quiet qf h (fencedOk old s r.size) _ _ run r

/-- An assertion of fenced sides with an alone side, or with no cells, keeps the reach. -/
theorem assert_fenced {s₀ : Builder} {a b : Val} (h : AloneVal s a ∨ AloneVal s b ∨ a.cells = none ∧ b.cells = none)
    (ha : Marked (Fenced old s₀.parent.size) s a) (hb : Marked (Fenced old s₀.parent.size) s b) :
    BSteps old s₀ s (a.assertEq b) fun _ _ => True :=
  assert_alone h ha.fenced_touched hb.fenced_touched

end

section
variable {ok : Builder → Prop} {G : Builder → Ext → Prop} {s : Builder}

/-- A selection of marked values by a marked selector is marked. -/
theorem mux_marked (M : Mark ok G) {sel on off : Val} (hs : Marked G s sel) (ho : Marked G s on)
    (hf : Marked G s off) : Ends ok s (mux sel on off) fun t v => Marked G t v := by
  unfold mux
  by_cases one : sel = .constant 1
  · simp only [one,↓reduceIte]; exact Ends.pure ho
  by_cases zero : sel = .constant 0
  · simp only [zero,↓reduceIte,constant_one_ne_zero]; exact Ends.pure hf
  simp only [one,zero,↓reduceIte]
  refine Ends.bind M (Val.add_quiet _ _) (Ends.add M ho hf) fun u d q hd => ?_
  exact Ends.bind M (Val.mul_quiet _ _) (Ends.mul M (hs.quiet M q) hd) fun u' p q' hp =>
    Ends.add M hp (hf.quiet M (q.trans q'))

/-- The `Mux` selection of two marked values by a marked selector is marked. -/
theorem Mux.val_marked (M : Mark ok G) {sel on keep : Val} (hs : Marked G s sel) (ho : Marked G s on)
    (hk : Marked G s keep) : Ends ok s (Mux.mux on sel keep) fun t v => Marked G t v :=
  mux_marked M hs ho hk

/-- The selection of two lists keeps a property that the selection of two elements keeps. -/
theorem Mux.list_ends (M : Mark ok G) {α : Type} [Mux α] {sel : Val} {P : Builder → α → Prop}
    (Pq : ∀ {s t y}, Quiet s t → P s y → P t y) (q : ∀ a b : α, Quietly (Mux.mux a sel b))
    (each : ∀ u a b, Quiet s u → P u a → P u b → Ends ok u (Mux.mux a sel b) P) {on keep : List α}
    (ho : ∀ a ∈ on, P s a) (hk : ∀ a ∈ keep, P s a) :
    Ends ok s (Mux.mux on sel keep) fun t vs => ∀ v ∈ vs, P t v := by
  show Ends ok s (do guard (on.length = keep.length); (on.zip keep).mapM fun (a, b) => Mux.mux a sel b) _
  refine Ends.bind M (Quietly.guard _) (Ends.guard _) fun u _ qu _ => ?_
  exact Ends.list M Pq (fun _ => q _ _) fun u' ⟨a,b⟩ m q' => each u' a b (qu.trans q')
    (Pq (qu.trans q') (ho a (List.of_mem_zip m).1)) (Pq (qu.trans q') (hk b (List.of_mem_zip m).2))

/-- The selection of two pairs keeps the properties that the selections of their sides keep. -/
theorem Mux.prod_ends (M : Mark ok G) {α β : Type} [Mux α] [Mux β] {sel : Val} {P : Builder → α → Prop}
    {Q : Builder → β → Prop} (Pq : ∀ {s t y}, Quiet s t → P s y → P t y) (ql : ∀ a b : α, Quietly (Mux.mux a sel b))
    (qr : ∀ a b : β, Quietly (Mux.mux a sel b)) {on keep : α × β} (left : Ends ok s (Mux.mux on.1 sel keep.1) P)
    (right : ∀ u, Quiet s u → Ends ok u (Mux.mux on.2 sel keep.2) Q) :
    Ends ok s (Mux.mux on sel keep) fun t p => P t p.1 ∧ Q t p.2 := by
  show Ends ok s (do return (← Mux.mux on.1 sel keep.1, ← Mux.mux on.2 sel keep.2)) _
  exact Ends.bind M (ql _ _) left fun u a qu ha =>
    Ends.bind M (qr _ _) (right u qu) fun _ b qu' hb => Ends.pure ⟨Pq qu' ha,hb⟩

/-- The mask of a one-hot with marked entries is marked. -/
theorem OneHot.mask_marked (M : Mark ok G) {o : OneHot} (h : Marks G s o.entries) :
    Ends ok s o.mask fun t vs => Marks G t vs := by
  unfold OneHot.mask
  refine Ends.bind M (by repeat quiet_step)
    (Ends.fold M (R := fun t (p : List Val × Val) => Marks G t p.1 ∧ Marked G t p.2) (fun _ _ => by repeat quiet_step)
      ⟨fun _ m => absurd m List.not_mem_nil,Marked.constant 0⟩ fun u ⟨mask,above⟩ e m q hp => ?_)
    fun u ⟨above,_⟩ q hp => ?_
  · have he := (h e (List.mem_of_mem_drop (List.mem_reverse.mp m))).quiet M q
    refine Ends.bind M (Val.add_quiet _ _) (Ends.add M hp.2 he) fun u' a q' ha => Ends.pure ⟨fun v mv => ?_,ha⟩
    rcases List.mem_cons.mp mv with rfl | mv
    · exact ha
    · exact (hp.1 v mv).quiet M q'
  · refine Ends.pure fun v mv => ?_
    rcases List.mem_append.mp mv with mv | mv
    · exact Marks.constants _ _ v mv
    · exact hp.1 v mv

/-- `OneHot.addTo` of marked pairs, a marked entry and a marked value gives marked pairs. -/
theorem OneHot.addTo_marked (M : Mark ok G) {d : List (Val × Val)} {entry value : Val}
    (hd : ∀ p ∈ d, Marked G s p.1 ∧ Marked G s p.2) (he : Marked G s entry) (hv : Marked G s value) :
    Ends ok s (OneHot.addTo d entry value) fun t d' => ∀ p ∈ d', Marked G t p.1 ∧ Marked G t p.2 := by
  induction d generalizing s with
  | nil => exact Ends.pure fun p m => by simp at m; subst m; exact ⟨hv,he⟩
  | cons p rest ih =>
    rw [OneHot.addTo]
    split
    · exact Ends.bind M (Val.add_quiet _ _) (Ends.add M (hd p (by simp)).2 he) fun u a q ha =>
        Ends.pure fun x mx => by
          rcases List.mem_cons.mp mx with rfl | mx
          · exact ⟨(hd p (by simp)).1.quiet M q,ha⟩
          · exact ⟨((hd x (by simp [mx])).1).quiet M q,((hd x (by simp [mx])).2).quiet M q⟩
    · exact Ends.bind M (OneHot.addTo_quiet _ _ _) (ih (fun x mx => hd x (by simp [mx])) he hv) fun u r q hr =>
        Ends.pure fun x mx => by
          rcases List.mem_cons.mp mx with rfl | mx
          · exact ⟨(hd p (by simp)).1.quiet M q,(hd p (by simp)).2.quiet M q⟩
          · exact hr x mx

/-- A selection by a one-hot with marked entries among marked values is marked. -/
theorem OneHot.select_marked (M : Mark ok G) {o : OneHot} {values : List Val} (h : Marks G s o.entries)
    (hv : Marks G s values) : Ends ok s (o.select values) fun t v => Marked G t v := by
  unfold OneHot.select
  refine Ends.bind M (Quietly.guard _) (Ends.guard _) fun u _ q _ => ?_
  split
  rotate_left
  · exact fun _ _ run => by simp [Option.failure_eq_none] at run
  rename_i first rest
  split
  · exact Ends.pure ((hv first (by simp)).quiet M q)
  refine Ends.bind M (by repeat (first | apply OneHot.addTo_quiet | quiet_step))
    (Ends.fold M (R := fun t (d : List (Val × Val)) => ∀ p ∈ d, Marked G t p.1 ∧ Marked G t p.2)
      (fun _ _ => OneHot.addTo_quiet _ _ _) (fun _ m => by simp at m) fun u' d ⟨e,x⟩ m q' hd =>
        OneHot.addTo_marked M hd ((h e (List.of_mem_zip m).1).quiet M (q.trans q'))
          ((hv x (List.of_mem_zip m).2).quiet M (q.trans q'))) fun u' d q' hd => ?_
  refine Ends.fold M (R := fun t (v : Val) => Marked G t v) (fun _ _ => by repeat quiet_step) (Marked.constant 0)
    fun u'' acc ⟨x,sum⟩ m q'' hacc => ?_
  have hp := hd _ (List.mem_of_mem_filter m)
  exact Ends.bind M (Val.mul_quiet _ _) (Ends.mul M (hp.2.quiet M q'') (hp.1.quiet M q'')) fun _ p q3 hp' =>
    Ends.add M (hacc.quiet M q3) hp'

/-- A switched step that performs no join keeps the property of its step's output and of `keep`, where the selection
of the two keeps it. -/
theorem WEnds.switched (M : Mark ok G) {α : Type} [Mux α] {tr : Transcript} {sel : Val} {keep : α} {step : Walk α}
    {R : Builder → α → Prop} (qs : WalkQuietly step) (Rq : ∀ {s t y}, Quiet s t → R s y → R t y) (hk : R s keep)
    (h : ∀ tr', tr'.sponge = tr.sponge → WEnds ok s tr' step R)
    (each : ∀ u a, Quiet s u → R u a → Ends ok u (Mux.mux a sel keep) R) :
    WEnds ok s tr (Transcript.switched sel keep step) R := by
  intro x u t run st o g
  by_cases one : sel = .constant 1
  · subst one; rw [switched_one] at run; exact h tr rfl x u t run st o g
  by_cases zero : sel = .constant 0
  · subst zero; rw [switched_zero] at run; cases run; exact ⟨g,hk⟩
  obtain ⟨y,v,c,sp,d,hr,hs,ho,rfl⟩ := switched_run one zero run
  obtain ⟨tr',v',run',sponge,-,-,-⟩ := readIf_step hr
  have qc := qs tr' run' st.size
  have hy := (h tr' sponge y v' c run' st o (sponge ▸ g)).2
  have qd := Mux.sponge_quiet _ _ _ hs (qc.values st.size)
  exact ⟨(Mux.sponge_run hs).2.2 g,each d y (qc.trans qd) (Rq qd hy) x t ho ((qc.trans qd).state st)
    (M.ok_quiet (qc.trans qd) o)⟩

end

/-- A switched step keeps the frame of its step, and the property of its output and of `keep` where the selection
of the two keeps it. -/
theorem Steps.switched {α : Type} [Mux α] {old : List Word} {s₀ s : Builder} {tr : Transcript} {sel : Val} {keep : α}
    {step : Walk α} {R : Builder → α → Prop} (Rg : ∀ {u v y}, u.parent.size ≤ v.parent.size → R u y → R v y)
    (hk : R s keep) (h : ∀ tr', tr'.sponge = tr.sponge → Steps old s₀ s tr' step R)
    (each : ∀ u a, s.parent.size ≤ u.parent.size → R u a → BSteps old s₀ u (Mux.mux a sel keep) R) :
    Steps old s₀ s tr (Transcript.switched sel keep step) R := by
  intro x u t run r g
  by_cases one : sel = .constant 1
  · subst one; rw [switched_one] at run; exact h tr rfl x u t run r g
  by_cases zero : sel = .constant 0
  · subst zero; rw [switched_zero] at run; cases run; exact ⟨r,Nat.le_refl _,g,hk⟩
  obtain ⟨y,v,c,sp,d,hr,hs,ho,rfl⟩ := switched_run one zero run
  obtain ⟨tr',v',run',sponge,-,-,-⟩ := readIf_step hr
  obtain ⟨rc,le,-,hy⟩ := h tr' sponge y v' c run' r (sponge ▸ g)
  have qd := Mux.sponge_quiet _ _ _ hs rc.state.size
  obtain ⟨rt,le',hx⟩ := each d y (Nat.le_trans le qd.size) (Rg qd.size hy) x t ho
    (rc.trans (Reach.of_quiet qd rc.state))
  exact ⟨rt,Nat.le_trans le (Nat.le_trans qd.size le'),(Mux.sponge_run hs).2.2 g,hx⟩

/-- A switched step keeps a transcript without a held challenge where its step does. -/
theorem Calm.switched {α : Type} [Mux α] {sel : Val} {keep : α} {step : Walk α} (h : Calm step)
    (each : ∀ a, Quietly (Mux.mux a sel keep)) : Calm (Transcript.switched sel keep step) := by
  refine ⟨switched_quiet sel keep h.quiet each,?_⟩
  intro tr x u s t run size g
  by_cases one : sel = .constant 1
  · subst one; rw [switched_one] at run; exact h.ground _ _ _ _ _ run size g
  by_cases zero : sel = .constant 0
  · subst zero; rw [switched_zero] at run; cases run; exact g
  obtain ⟨y,v,c,sp,d,hr,hs,ho,rfl⟩ := switched_run one zero run
  exact (Mux.sponge_run hs).2.2 g

/-- A scalar read with padding is the three new alone words from the old size on. -/
theorem nextScalarOr_run {padding : E} {tr tr' : Transcript} {s t : Builder} {v : Val}
    (run : ((Transcript.nextScalarOr padding).run tr).run s = some ((v,tr'),t)) (st : PinState s) :
    v = three s.parent.size ∧ s.parent.size + 3 ≤ t.parent.size ∧ AloneCells t (trip s.parent.size) ∧ Quiet s t ∧
      tr'.sponge.ground = tr.sponge.ground := by
  have q := Transcript.nextScalarOr_quiet padding tr run st.size
  unfold Transcript.nextScalarOr at run
  obtain ⟨_,tr1,s1,h1,run⟩ := walk_bind run
  cases h1
  split at run
  · obtain ⟨w,tr2,s2,h2,run⟩ := walk_bind run
    obtain ⟨_,tr3,s3,h3,run⟩ := walk_bind run
    cases run
    obtain ⟨rfl,p,al,q1,g1⟩ := next_run h2 st
    have q2 := Transcript.observe_quiet _ _ h3 (q1.values st.size)
    exact ⟨rfl,by rw [← p]; exact q2.size,al.quiet q2,q,by rw [observe_ground h3,g1]⟩
  · obtain ⟨ws,tr2,s2,h2,run⟩ := walk_bind run
    simp only [pure_bind] at run
    obtain ⟨_,tr3,s3,h3,run⟩ := walk_bind run
    cases run
    have q2 := WalkQuietly.vector (words padding) (fun _ => by repeat (first | apply Word.free_quiet | quiet_step))
      tr h2 st.size
    have q3 := Transcript.observe_quiet _ _ h3 (q2.values st.size)
    simp [words,mapM_three,Word.free,StateT.run_bind,liftM,monadLift,MonadLift.monadLift] at h2
    obtain ⟨⟨hw,rfl⟩,hs2⟩ := h2
    have ew : ws = trip s.parent.size := by
      apply Vector.toArray_inj.mp; rw [← hw, st.size]; rfl
    subst ew
    have size : s2.parent.size = s.parent.size + 3 := by rw [← hs2]; simp
    have cs : s2.constants = s.constants := by rw [← hs2]
    have al (w : Word) (lo : s.parent.size ≤ w) (hi : w < s.parent.size + 3) : Alone s2 w :=
      alone_new q2 st lo (size ▸ hi) fun k h => by
        rw [cs] at h; have := st.cached k w h; word_omega
    exact ⟨rfl,size ▸ q3.size,
      (trip_alone (al _ (Nat.le_refl _) (by word_omega)) (al (s.parent.size + 1) (by word_omega) (by word_omega))
        (al (s.parent.size + 2) (by word_omega) (by word_omega))).quiet q3,
      q,by rw [observe_ground h3]⟩

/-- A scalar read with padding is marked. -/
theorem nextScalarOr_marked {ok : Builder → Prop} {G : Builder → Ext → Prop} {s : Builder} {tr : Transcript}
    (M : Mark ok G) (padding : E) : WEnds ok s tr (Transcript.nextScalarOr padding) fun t v => Marked G t v := by
  intro v tr' t run st o g
  obtain ⟨rfl,_,al,q,g'⟩ := nextScalarOr_run run st
  refine ⟨g'.trans g,?_⟩
  rintro _ ⟨⟩
  exact M.fresh q st o (fun i => .inr (by match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => simp [trip])) al

section
variable {ok : Builder → Prop} {G : Builder → Ext → Prop} {s : Builder} {tr : Transcript}

/-- A switched round of the sumcheck returns a challenge and a claim of marked cells. -/
theorem switchedRound_marked (M : Mark ok G) {sel claim : Val} {count : Nat} {eq : Option Val}
    (hs : Marked G s sel) (hc : Marked G s claim) (he : ∀ r, eq = some r → Marked G s r) :
    WEnds ok s tr (Transcript.switched sel (Val.constant 0, claim) (do
      let cs ← Transcript.sumcheckRoundPoly count claim eq
      let r ← Transcript.sample
      return (r, ← polyEval cs r))) fun t p => Marked G t p.1 ∧ Marked G t p.2 := by
  refine WEnds.switched M (by repeat quiet_step) (fun q h => ⟨h.1.quiet M q,h.2.quiet M q⟩) ⟨Marked.constant 0,hc⟩
    (fun tr' _ => ?_) fun u ⟨a,b⟩ q ⟨ha,hb⟩ => Ends.mono (Mux.prod_ends M (fun q h => h.quiet M q)
      (fun _ _ => Mux.val_quiet _ _ _) (fun _ _ => Mux.val_quiet _ _ _) (Mux.val_marked M (hs.quiet M q) ha
        (Marked.constant 0)) fun u' q' => Mux.val_marked M ((hs.quiet M q).quiet M q') (hb.quiet M q')
          ((hc.quiet M q).quiet M q')) fun _ _ h => h
  refine WEnds.bind M (Transcript.sumcheckRoundPoly_quiet _ _ _) (roundPoly_marked M hc he) fun u4 tr4 cs q4 hcs => ?_
  refine WEnds.bind M Transcript.sample_quiet (sample_scaler M) fun u5 tr5 r q5 hr => ?_
  exact WEnds.bind M (by repeat quiet_step) (WEnds.lift (polyEval_marked M (hcs.quiet M q5) hr.2))
    fun u6 tr6 x q6 hx => WEnds.pure ⟨hr.2.quiet M q6,hx⟩

end

/-- The switched sumcheck returns a point and a claim of marked cells. -/
theorem switchedSumcheck_marked {ok : Builder → Prop} {G : Builder → Ext → Prop} {s : Builder} {tr : Transcript}
    (M : Mark ok G) {claim : Val} {count : Nat} {rounds : List (Val × Option Val)} (hc : Marked G s claim)
    (hr : ∀ r ∈ rounds, Marked G s r.1 ∧ ∀ e, r.2 = some e → Marked G s e) :
    WEnds ok s tr (switchedSumcheck claim count rounds) fun t p => Marks G t p.1 ∧ Marked G t p.2 := by
  unfold switchedSumcheck
  refine WEnds.bind M (by repeat quiet_step)
    (WEnds.loop M (R := fun t (p : Val × Array Val) => Marked G t p.1 ∧ Marks G t p.2.toList)
      (fun _ _ => by repeat quiet_step) ⟨hc,fun _ h => by simp at h⟩ fun u tr1 ⟨sel,e⟩ ⟨cl,pt⟩ m q hp => ?_)
    fun u2 tr2 p q2 hp => WEnds.pure ⟨hp.2,hp.1⟩
  exact WEnds.bind M (by repeat quiet_step) (switchedRound_marked M (((hr _ m).1).quiet M q) hp.1
    fun r h => ((hr _ m).2 r h).quiet M q) fun u3 tr3 ⟨ch,nx⟩ q3 ⟨hch,hnx⟩ =>
      WEnds.pure ⟨hnx,(hp.2.quiet M q3).push hch⟩

/-- A gate output after a quiet prefix is a new alone gate output. -/
theorem GateOut.gate {s u t : Builder} {a b c d : Ext} {v : Val} (q : Quiet s u) (st : PinState s)
    (run : (gate a b c).run u = some (d,t)) (hv : v.cells = some d) : GateOut s.parent.size t v := by
  obtain ⟨_,nw,lo,_⟩ := gate_cells run (q.state st)
  exact ⟨d,hv,(gate_alone run (q.state st)).1,Nat.le_trans q.size lo,fun i => (nw i).imp_right (Nat.le_trans q.size)⟩

/-- A scaled value with a factor other than 0 and 1 is a new alone gate output. -/
theorem scale_gate {s t : Builder} {x : Ext} {k l : E} {v : Val} (run : (Val.scale x k l).run s = some (v,t))
    (st : PinState s) (h0 : l ≠ 0) (h1 : l ≠ 1) : GateOut s.parent.size t v := by
  rcases scale_run run with ⟨e,_⟩ | ⟨e,_⟩ | ⟨u,r,d,hr,hd,rfl⟩
  · exact absurd e h0
  · exact absurd e h1
  · exact GateOut.gate (Val.limbs_quiet _ hr st.size) st hd rfl

/-- A builder with a gate output that is new from `n` on has a size of at least `n`. -/
theorem GateOut.le_size {n : Nat} {s : Builder} {v : Val} (h : GateOut n s v) : n ≤ s.parent.size := by
  obtain ⟨d,_,al,lo,_⟩ := h
  have lo' : n ≤ d[0] := lo
  rcases al 0 with z | ⟨a,_⟩
  · simp only [Fin.getElem_fin,Fin.val_zero] at z; word_omega
  · have := a.bound; simp only [Fin.getElem_fin,Fin.val_zero] at this; word_omega

/-- A sum with a new alone gate output whose other side is older is a new alone gate output. -/
theorem add_gate {n : Nat} {s t : Builder} {a b v : Val} (run : (a.add b).run s = some (v,t)) (st : PinState s)
    (ha : GateOut n s a) (hb : Marked (Off (· < n)) s b) : GateOut n t v := by
  obtain ⟨d,hd,al,lo,nw⟩ := ha
  cases hbc : b.cells with
  | none => obtain ⟨rfl,rfl⟩ := add_none_right run hbc; exact ⟨d,hd,al,lo,nw⟩
  | some x =>
    rcases add_run run hd hbc with ⟨e,_⟩ | ⟨_,d',hd',h⟩
    · have h0 : x[0] < n := hb x hbc 0
      rw [← e] at h0; word_omega
    · exact (GateOut.gate (Quiet.refl s) st hd' h).mono (GateOut.le_size ⟨d,hd,al,lo,nw⟩)

/-- A selection whose new side is a new alone gate output, whose other side is older and whose selector is not the
constant 0 is a new alone gate output. -/
theorem mux_gate {n : Nat} {s t : Builder} {sel on off v : Val} (run : (mux sel on off).run s = some (v,t))
    (st : PinState s) (zero : sel ≠ .constant 0) (hon : GateOut n s on) (hoff : Marked (Off (· < n)) s off) :
    GateOut n t v := by
  unfold mux at run
  by_cases one : sel = .constant 1
  · simp only [one,↓reduceIte] at run; cases run; exact hon
  simp only [one,zero,↓reduceIte] at run
  obtain ⟨d,u1,h1,run⟩ := build_bind run
  obtain ⟨p,u2,h2,h3⟩ := build_bind run
  have q1 := Val.add_quiet _ _ h1 st.size
  have q2 := Val.mul_quiet _ _ h2 (q1.values st.size)
  have hd := add_gate h1 st hon hoff
  have le := hon.le_size
  obtain ⟨z,hz,-,-,-⟩ := hd
  have hp : GateOut n u2 p := by
    cases hsc : sel.cells with
    | some x => exact (mul_gate h2 (q1.state st) hsc hz).mono (Nat.le_trans le q1.size)
    | none =>
      rcases mul_none_left h2 hsc with ⟨h,_⟩ | ⟨y,hy,hs⟩
      · rw [hz] at h; cases h
      obtain ⟨sc,k⟩ := sel
      cases hsc
      exact (scale_gate hs (q1.state st) (fun e => zero (e ▸ rfl)) fun e => one (e ▸ rfl)).mono
        (Nat.le_trans le q1.size)
  exact add_gate h3 ((q1.trans q2).state st) hp (hoff.quiet (off_mark _) (q1.trans q2))

/-- A round without an equality factor ends with a new alone gate output. -/
theorem round_gate {s t : Builder} {tr tr1 tr2 : Transcript} {claim : Val} {count : Nat} {s1 s2 : Builder}
    {cs : List Val} {r v : Val}
    (h1 : ((Transcript.sumcheckRoundPoly count claim none).run tr).run s = some ((cs,tr1),s1))
    (h2 : (Transcript.sample.run tr1).run s1 = some ((r,tr2),s2)) (h3 : (polyEval cs r).run s2 = some (v,t))
    (st : PinState s) (g : tr.sponge.ground = none) (hb : Marked Bound s claim) :
    tr2.sponge.ground = none ∧ GateOut s.parent.size t v := by
  obtain ⟨gr,⟨y,hy,al⟩,nw⟩ := round_fresh h1 h2 h3 st g hb
  refine ⟨gr,y,hy,al,?_,nw y hy⟩
  have q1 := Transcript.sumcheckRoundPoly_quiet _ _ _ tr h1 st.size
  have q2 := Transcript.sample_quiet tr1 h2 (q1.values st.size)
  unfold Transcript.sumcheckRoundPoly at h1
  obtain ⟨c,tc,sc,hc,k1⟩ := walk_bind h1
  obtain ⟨rfl,-,-,-,-⟩ := nextScalar_run hc st
  obtain ⟨tail,tt,stt,ht,k2⟩ := walk_bind k1
  obtain ⟨sm,ts,sts,hs0,k3⟩ := walk_bind k2
  obtain ⟨e,te,ste,he0,k4⟩ := walk_bind k3
  cases k4
  rw [polyEval_cons] at h3
  obtain ⟨a,u1,ha,run⟩ := build_bind h3
  obtain ⟨m,u2,hm,hv⟩ := build_bind run
  have qa := polyEval_quiet _ _ ha ((q1.trans q2).values st.size)
  have qm := Val.mul_quiet _ _ hm (qa.values ((q1.trans q2).values st.size))
  cases hmc : m.cells with
  | none =>
    obtain ⟨rfl,rfl⟩ := add_none_left hv hmc
    cases hy; exact Nat.le_refl _
  | some x =>
    rcases add_run hv hmc (rfl : (three s.parent.size).cells = some (trip s.parent.size)) with ⟨_,h,_⟩ | ⟨_,d,hd,h⟩
    · rw [hy] at h; cases h
    · obtain ⟨-,-,lo,-⟩ := gate_cells hd ((((q1.trans q2).trans qa).trans qm).state st)
      rw [hy] at h; cases h
      exact Nat.le_trans (((q1.trans q2).trans qa).trans qm).size lo

/-- A switched round with no equality factor and a selector that is not the constant 0 ends with a new alone claim. -/
theorem switchedRound_gate {s t : Builder} {tr tr' : Transcript} {sel claim : Val} {count : Nat} {p : Val × Val}
    (run : ((Transcript.switched sel (Val.constant 0, claim) (do
      let cs ← Transcript.sumcheckRoundPoly count claim none
      let r ← Transcript.sample
      return (r, ← polyEval cs r))).run tr).run s = some ((p,tr'),t))
    (st : PinState s) (g : tr.sponge.ground = none) (zero : sel ≠ .constant 0) (hb : Marked Bound s claim) :
    GateOut s.parent.size t p.2 := by
  have round {tr0 : Transcript} {u : Transcript} {c : Builder} {y : Val × Val} (g0 : tr0.sponge.ground = none)
      (h : ((do
        let cs ← Transcript.sumcheckRoundPoly count claim none
        let r ← Transcript.sample
        return (r, ← polyEval cs r) : Walk (Val × Val)).run tr0).run s = some ((y,u),c)) :
      GateOut s.parent.size c y.2 := by
    obtain ⟨cs,t1,s1,h1,k1⟩ := walk_bind h
    obtain ⟨r,t2,s2,h2,k2⟩ := walk_bind k1
    obtain ⟨x,t3,s3,h3,k3⟩ := walk_bind k2
    obtain ⟨hp,rfl⟩ := lift_run h3
    cases k3
    exact (round_gate h1 h2 hp st g0 hb).2
  by_cases one : sel = .constant 1
  · subst one; rw [switched_one] at run; exact round g run
  obtain ⟨y,v,c,sp,d,hr,hs,ho,rfl⟩ := switched_run one zero run
  obtain ⟨tr0,v',run',sponge,-,-,-⟩ := readIf_step hr
  have hy := round (sponge ▸ g) run'
  have qc := (by repeat quiet_step : WalkQuietly _) tr0 run' st.size
  have qd := Mux.sponge_quiet _ _ _ hs (qc.values st.size)
  change ((do return (← Mux.mux y.1 sel (Val.constant 0), ← Mux.mux y.2 sel claim)) : Build _).run d = _ at ho
  obtain ⟨a,u1,ha,ho⟩ := build_bind ho
  obtain ⟨b,u2,hb2,ho⟩ := build_bind ho
  cases ho
  have q1 := Mux.val_quiet _ _ _ ha ((qc.trans qd).values st.size)
  exact mux_gate hb2 (((qc.trans qd).trans q1).state st) zero (hy.quiet ((qd.trans q1)))
    fun x hx i => hb x hx i

/-- A switched sumcheck whose last round has no equality factor and a selector that is not the constant 0 ends with a
new alone claim. The transcript holds no challenge (`g`), as `round_fresh` needs and each `Steps` frame gives. The claim
and the inputs of the rounds lie below `s` (`hb`, `hr`). Else their cells can hold the words that the last round reads,
and the claim of the last round is not new. -/
theorem switchedSumcheck_fresh {s t : Builder} {tr tr' : Transcript} {claim : Val} {count : Nat}
    {rounds : List (Val × Option Val)} {sel : Val} {pt : List Val} {v : Val}
    (run : ((switchedSumcheck claim count rounds).run tr).run s = some (((pt,v),tr'),t)) (st : PinState s)
    (g : tr.sponge.ground = none) (last : rounds.getLast? = some (sel,none)) (zero : sel ≠ .constant 0)
    (hb : Marked Bound s claim) (hr : ∀ r ∈ rounds, Marked Bound s r.1 ∧ ∀ e, r.2 = some e → Marked Bound s e) :
    GateOut s.parent.size t v := by
  obtain ⟨init,rfl⟩ := List.getLast?_eq_some_iff.mp last
  unfold switchedSumcheck at run
  obtain ⟨⟨c,p⟩,tr1,s1,loop,k⟩ := walk_bind run
  cases k
  clear run last
  generalize (#[] : Array Val) = point at loop
  induction init generalizing claim point tr s with
  | nil =>
    rw [List.nil_append,List.forIn_cons] at loop
    obtain ⟨step,tr2,s2,h2,k2⟩ := walk_bind loop
    obtain ⟨⟨ch,nx⟩,tr3,s3,h3,k3⟩ := walk_bind h2
    cases k3
    simp only [List.forIn_nil] at k2
    cases k2
    exact switchedRound_gate h3 st g zero hb
  | cons y ys ih =>
    obtain ⟨sel',e⟩ := y
    rw [List.cons_append,List.forIn_cons] at loop
    obtain ⟨step,tr2,s2,h2,k2⟩ := walk_bind loop
    obtain ⟨⟨ch,nx⟩,tr3,s3,h3,k3⟩ := walk_bind h2
    cases k3
    dsimp only at k2
    have q := (by repeat quiet_step : WalkQuietly _) tr h3 st.size
    have hy := hr (sel',e) (by simp)
    obtain ⟨g3,-,hnx⟩ := switchedRound_marked bound_mark hy.1 hb hy.2 _ _ _ h3 st trivial g
    exact (ih (q.state st) g3 hnx (fun r m => ⟨((hr r (by simp [m])).1).quiet bound_mark q,
      fun e' he => ((hr r (by simp [m])).2 e' he).quiet bound_mark q⟩) _ k2).mono q.size

/-- A new alone gate output is alone. -/
theorem GateOut.alone {n : Nat} {s : Builder} {v : Val} (h : GateOut n s v) : AloneVal s v :=
  let ⟨d,hd,al,_,_⟩ := h; ⟨d,hd,al⟩

/-- A gate output that is new from `n` on has cells that are new from `n` on. -/
theorem GateOut.new {n : Nat} {s : Builder} {v : Val} (h : GateOut n s v) : NewVal n v :=
  fun x hx => let ⟨d,hd,_,_,nw⟩ := h; by rw [hd] at hx; cases hx; exact nw

/-- A value with the cells of a new alone gate output is one too. -/
theorem GateOut.cells {n : Nat} {t : Builder} {v v' : Val} (h : GateOut n t v) (e : v'.cells = v.cells) :
    GateOut n t v' :=
  let ⟨d,hd,rest⟩ := h; ⟨d,e.trans hd,rest⟩

/-- A new alone gate output is fenced from each older size on. -/
theorem GateOut.fenced {old : List Word} {m n : Nat} {t : Builder} {v : Val} (h : GateOut n t v) (le : m ≤ n)
    (st : PinState t) : Marked (Fenced old m) t v := fun x hx => by
  obtain ⟨d,hd,al,_,nw⟩ := h
  rw [hd] at hx; cases hx
  exact ⟨fun i => (nw i).elim .inl fun h => .inr (.inr (Nat.le_trans le h)),AloneCells.bound al st⟩

/-- Marked cells keep their mark where the mark holds of more builders. -/
theorem Marked.imp {G G' : Builder → Ext → Prop} {s t : Builder} {v : Val} (h : Marked G s v)
    (imp : ∀ x, G s x → G' t x) : Marked G' t v :=
  fun x hx => imp x (h x hx)

/-- The constant 1 or a value with cells. -/
def OneOr (v : Val) : Prop := v = .constant 1 ∨ v.cells ≠ none

/-- A product of two values that are the constant 1 or have cells is one of these, with cells where a side has. -/
theorem mul_cells_or_one {a b v : Val} {s t : Builder} (run : (a.mul b).run s = some (v,t)) (st : PinState s)
    (ha : OneOr a) (hb : OneOr b) : OneOr v ∧ (a.cells ≠ none ∨ b.cells ≠ none → v.cells ≠ none) := by
  rcases ha with rfl | ha
  · rcases hb with rfl | hb
    · rcases mul_none_left run rfl with ⟨-,rfl,-⟩ | ⟨y,hy,-⟩
      · exact ⟨.inl (by show Val.constant (1 * 1) = _; rw [mul_one]),fun h => by simp [Val.constant] at h⟩
      · cases hy
    · rcases mul_none_left run rfl with ⟨h,-⟩ | ⟨y,hy,hs⟩
      · exact absurd h hb
      · obtain ⟨rfl,-⟩ := scale_one hs; exact ⟨.inr (by simp),fun _ => by simp⟩
  · rcases hb with rfl | hb
    · rcases mul_none_right run rfl with ⟨h,-⟩ | ⟨x,hx,hs⟩
      · exact absurd h ha
      · obtain ⟨rfl,-⟩ := scale_one hs; exact ⟨.inr (by simp),fun _ => by simp⟩
    · obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp ha
      obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp hb
      obtain ⟨⟨d,hd,-⟩,-,-⟩ := mul_cells run st hx hy
      exact ⟨.inr (by simp [hd]),fun _ => by simp [hd]⟩

/-- The entries of a one-hot after the first have cells, no two the same. -/
def OneHot.Distinct (o : OneHot) : Prop :=
  (∀ e ∈ o.entries.drop 1, e.cells ≠ none) ∧ ((o.entries.drop 1).map Val.cells).Nodup

/-- A value with allocated cells. -/
def Celled (s : Builder) (v : Val) : Prop := ∃ x, v.cells = some x ∧ Bound s x

/-- Allocated cells stay allocated in a larger builder. -/
theorem Celled.grow {s t : Builder} {v : Val} (h : Celled s v) (le : s.parent.size ≤ t.parent.size) : Celled t v :=
  let ⟨x,hx,b⟩ := h; ⟨x,hx,fun i => Nat.lt_of_lt_of_le (b i) le⟩

/-- A value with allocated cells has cells. -/
theorem Celled.cells {s : Builder} {v : Val} (h : Celled s v) : v.cells ≠ none := by
  obtain ⟨x,hx,_⟩ := h; rw [hx]; exact Option.some_ne_none x

/-- A one-hot of one entry, or of entries with allocated cells that all differ where there are more than two. -/
def OneHot.Separate (s : Builder) (o : OneHot) : Prop :=
  o.entries.length = 1 ∨ (∀ e ∈ o.entries, Celled s e) ∧ (o.entries.length = 2 ∨ (o.entries.map Val.cells).Nodup)

/-- A separate one-hot is distinct. -/
theorem OneHot.Separate.distinct {s : Builder} {o : OneHot} (h : OneHot.Separate s o) : OneHot.Distinct o := by
  unfold OneHot.Distinct
  rcases h with one | ⟨cells,two | nd⟩
  · rw [List.drop_eq_nil_of_le (by omega)]; simp
  · match e : o.entries, two with
    | [e0,e1], _ => simp [(cells e1 (by simp [e])).cells]
  · exact ⟨fun e m => (cells e (List.mem_of_mem_drop m)).cells,by
      rw [List.map_drop]; exact nd.sublist (List.drop_sublist _ _)⟩

/-- A separate one-hot stays separate in a larger builder. -/
theorem OneHot.Separate.grow {s t : Builder} {o : OneHot} (h : OneHot.Separate s o)
    (le : s.parent.size ≤ t.parent.size) : OneHot.Separate t o :=
  h.imp_right fun ⟨cells,rest⟩ => ⟨fun e m => (cells e m).grow le,rest⟩

/-- The one-hots of the sizes that the phases after the root read have marked entries. -/
structure CountsMarked (G : Builder → Ext → Prop) (s : Builder) (c : Counts) : Prop where
  memory : Marks G s c.memory.entries
  heights : ∀ h ∈ c.heights, Marks G s h.entries
  depth : Marks G s c.stacking.depth.entries

/-- The out-of-domain point performs no join and keeps a transcript without a held challenge. -/
theorem readOodU_calm (stack : OneHot) : Calm (Universal.readOod stack) := by
  unfold Universal.readOod
  exact Calm.bind (Calm.lift (OneHot.mask_quiet _)) fun _ => Calm.bind (Calm.list fun _ =>
    Calm.switched Calm.sample fun _ => Mux.val_quiet _ _ _) fun _ => Calm.bind Calm.nextScalar fun _ => Calm.pure _

/-- `addTo` adds the entry to the sum of the first pair of its value, or appends a pair. -/
theorem addTo_cases {entry value : Val} : ∀ {d d' : List (Val × Val)} {s t : Builder},
    (OneHot.addTo d entry value).run s = some (d',t) →
    (∀ p ∈ d, p.1 ≠ value) ∧ d' = d ++ [(value,entry)] ∧ t = s ∨
      ∃ pre sum rest sum', d = pre ++ (value,sum) :: rest ∧ (sum.add entry).run s = some (sum',t) ∧
        d' = pre ++ (value,sum') :: rest
  | [], _, _, _, hrun => by cases hrun; exact .inl ⟨by simp,rfl,rfl⟩
  | (v,sum) :: rest, d', s, t, hrun => by
    by_cases hv : v = value
    · subst hv
      simp only [OneHot.addTo,↓reduceIte] at hrun
      obtain ⟨x,u,h,ret⟩ := build_bind hrun
      cases ret
      exact .inr ⟨[],sum,rest,x,rfl,h,rfl⟩
    · simp only [OneHot.addTo,hv,↓reduceIte] at hrun
      obtain ⟨x,u,h,ret⟩ := build_bind hrun
      cases ret
      rcases addTo_cases h with ⟨none,rfl,rfl⟩ | ⟨pre,sum',rest',sum'',rfl,hs,rfl⟩
      · exact .inl ⟨fun p m => by rcases List.mem_cons.mp m with rfl | m; exacts [hv,none p m],rfl,rfl⟩
      · exact .inr ⟨(v,sum) :: pre,sum',rest',sum'',rfl,hs,rfl⟩

/-- Entries with different cells, or two entries with different values, give each value at most one entry of the same
cells. -/
theorem zip_sep {entries values : List Val} (h : entries.length = 2 ∨ (entries.map Val.cells).Nodup)
    (len : values.length = entries.length) (two : entries.length = 2 → values[0]? ≠ values[1]?) :
    (entries.zip values).Pairwise fun x y => x.2 = y.2 → x.1.cells ≠ y.1.cells := by
  rcases h with h | nd
  · match entries, values, h, len with
    | [e0,e1], [v0,v1], _, _ =>
      simp only [List.zip_cons_cons,List.zip_nil_right,List.pairwise_cons,List.mem_singleton,forall_eq,
        List.not_mem_nil,IsEmpty.forall_iff,implies_true,List.Pairwise.nil,and_true]
      exact fun e => absurd (by simp [e]) (two rfl)
  · have p : ((entries.zip values).map Prod.fst).Pairwise fun a b => a.cells ≠ b.cells := by
      rw [List.map_fst_zip (Nat.le_of_eq len.symm)]
      exact List.pairwise_map.mp nd
    have p2 : (entries.zip values).Pairwise fun a b => a.1.cells ≠ b.1.cells :=
      (List.pairwise_map (f := Prod.fst) (R := fun a b : Val => a.cells ≠ b.cells)).mp p
    exact List.Pairwise.imp (S := fun x y : Val × Val => x.2 = y.2 → x.1.cells ≠ y.1.cells) (fun h _ => h) p2

end VerifierCircuit.Proof.Pins.Front
