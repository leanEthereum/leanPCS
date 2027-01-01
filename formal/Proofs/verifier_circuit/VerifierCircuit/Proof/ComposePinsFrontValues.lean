module

public import VerifierCircuit.Proof.ComposePinsFrontRead
import LeanPcs.Field
import Batteries.Control.Lemmas

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Front

open Spec.Field Spec.VerifierCircuit

/-- Each value of the list has marked cells. -/
abbrev Marks (G : Builder → Ext → Prop) (s : Builder) (xs : List Val) : Prop := ∀ v ∈ xs, Marked G s v

section
variable {ok : Builder → Prop} {G : Builder → Ext → Prop} {s t : Builder}

theorem Marks.quiet (M : Mark ok G) {xs : List Val} (h : Marks G s xs) (q : Quiet s t) : Marks G t xs :=
  fun v m => (h v m).quiet M q

theorem Marks.get {xs : List Val} (h : Marks G s xs) (i : Nat) : Marked G s xs[i]! := by
  by_cases hi : i < xs.length
  · rw [getElem!_pos xs i hi]; exact h _ (List.getElem_mem hi)
  · rw [getElem!_neg xs i hi]; exact Marked.none rfl

theorem Marks.array {a : Array Val} (h : Marks G s a.toList) (i : Nat) : Marked G s a[i]! := by
  by_cases hi : i < a.size
  · rw [getElem!_pos a i hi]; exact h _ (Array.getElem_mem_toList hi)
  · rw [getElem!_neg a i hi]; exact Marked.none rfl

theorem Marks.set {a : Array Val} (h : Marks G s a.toList) {x : Val} (hx : Marked G s x) (j : Nat) :
    Marks G s (a.set! j x).toList := by
  intro v m
  simp only [Array.set!,Array.toList_setIfInBounds] at m
  rcases List.mem_or_eq_of_mem_set m with m | rfl
  · exact h v m
  · exact hx

theorem Marks.push {a : Array Val} (h : Marks G s a.toList) {x : Val} (hx : Marked G s x) :
    Marks G s (a.push x).toList := by
  intro v m
  rw [Array.toList_push,List.mem_append] at m
  rcases m with m | m
  · exact h v m
  · rw [List.mem_singleton] at m; exact m ▸ hx

theorem Marks.constants (n : Nat) (c : E) : Marks G s (List.replicate n (Val.constant c)) := by
  intro v m; rw [List.eq_of_mem_replicate m]; exact Marked.constant c

theorem Ends.add (M : Mark ok G) {a b : Val} (ha : Marked G s a) (hb : Marked G s b) :
    Ends ok s (a.add b) fun t v => Marked G t v :=
  fun _ _ run st o => add_marked M run st o ha hb

theorem Ends.mul (M : Mark ok G) {a b : Val} (ha : Marked G s a) (hb : Marked G s b) :
    Ends ok s (a.mul b) fun t v => Marked G t v :=
  fun _ _ run st o => mul_marked M run st o ha hb

theorem Ends.guard (p : Prop) [Decidable p] : Ends ok s (guard (f := Build) p) fun _ _ => True := Ends.any

theorem option_run {α : Type} {o : Option α} {x : α} (run : (liftM o : Build α).run s = some (x,t)) :
    o = some x ∧ t = s := by
  cases o <;> cases run; exact ⟨rfl,rfl⟩

theorem sum_marked (M : Mark ok G) {xs : List Val} (h : Marks G s xs) :
    Ends ok s (Spec.VerifierCircuit.sum xs) fun t v => Marked G t v := by
  unfold Spec.VerifierCircuit.sum
  exact Ends.fold M (fun _ _ => Val.add_quiet _ _) (Marked.constant 0) fun u b x m q hb =>
    Ends.add M hb ((h x m).quiet M q)

theorem product_marked (M : Mark ok G) {xs : List Val} (h : Marks G s xs) :
    Ends ok s (product xs) fun t v => Marked G t v := by
  unfold product
  exact Ends.fold M (fun _ _ => Val.mul_quiet _ _) (Marked.constant 1) fun u b x m q hb =>
    Ends.mul M hb ((h x m).quiet M q)

theorem dot_marked (M : Mark ok G) {left right : List Val} (hl : Marks G s left) (hr : Marks G s right) :
    Ends ok s (dot left right) fun t v => Marked G t v := by
  unfold dot
  refine Ends.bind M (Quietly.guard _) (Ends.guard _) fun u _ q _ => ?_
  refine Ends.fold M (fun _ _ => by repeat quiet_step) (Marked.constant 0) fun u2 b ⟨x,y⟩ m q2 hb => ?_
  have hx := (hl x (List.of_mem_zip m).1).quiet M (q.trans q2)
  have hy := (hr y (List.of_mem_zip m).2).quiet M (q.trans q2)
  exact Ends.bind M (Val.mul_quiet _ _) (Ends.mul M hx hy) fun u3 p q3 hp => Ends.add M (hb.quiet M q3) hp

/-- A dot product with scalers on the left has marked cells, whatever the right side holds. -/
theorem dot_scaled (M : Mark ok G) {left right : List Val} (hl : ∀ v ∈ left, Scaler G s v) :
    Ends ok s (dot left right) fun t v => Marked G t v := by
  unfold dot
  refine Ends.bind M (Quietly.guard _) (Ends.guard _) fun u _ q _ => ?_
  refine Ends.fold M (fun _ _ => by repeat quiet_step) (Marked.constant 0) fun u2 b ⟨x,y⟩ m q2 hb => ?_
  have hx := (hl x (List.of_mem_zip m).1).quiet M (q.trans q2)
  exact Ends.bind M (Val.mul_quiet _ _) (fun _ _ run st o => mul_scaled M run st o hx) fun u3 p q3 hp =>
    Ends.add M (hb.quiet M q3) hp

theorem polyEval_marked (M : Mark ok G) {cs : List Val} {r : Val} (hc : Marks G s cs) (hr : Marked G s r) :
    Ends ok s (polyEval cs r) fun t v => Marked G t v := by
  unfold polyEval
  refine Ends.fold M (fun _ _ => by repeat quiet_step) (Marked.constant 0) fun u b c m q hb => ?_
  exact Ends.bind M (Val.mul_quiet _ _) (Ends.mul M hb (hr.quiet M q)) fun u2 p q2 hp =>
    Ends.add M hp ((hc c (List.mem_reverse.mp m)).quiet M (q.trans q2))

theorem eqKernel_marked (M : Mark ok G) {point : List Val} (hp : Marks G s point) :
    Ends ok s (eqKernel point) fun t vs => Marks G t vs := by
  unfold eqKernel
  refine Ends.fold M (R := fun t vs => Marks G t vs) (fun _ _ => by repeat quiet_step)
    (fun v m => by rw [List.mem_singleton] at m; exact m ▸ Marked.constant 1) fun u low r m q hl => ?_
  have hr := (hp r m).quiet M q
  refine Ends.bind M (by repeat quiet_step)
    (Ends.list M (R := fun t (p : Val × Val) => Marked G t p.1 ∧ Marked G t p.2)
      (fun q h => ⟨h.1.quiet M q,h.2.quiet M q⟩) (fun _ => by repeat quiet_step) fun u2 v mv q2 => ?_)
    fun u3 pairs q3 hpairs => Ends.pure ?_
  · have hv := (hl v mv).quiet M q2
    exact Ends.bind M (Val.mul_quiet _ _) (Ends.mul M hv (hr.quiet M q2)) fun u4 hi q4 hhi =>
      Ends.bind M (Val.add_quiet _ _) (Ends.add M (hv.quiet M q4) hhi) fun u5 a q5 ha => Ends.pure ⟨ha,hhi.quiet M q5⟩
  · intro v mv
    simp only [List.mem_append,List.mem_map] at mv
    rcases mv with ⟨p,m,rfl⟩ | ⟨p,m,rfl⟩
    · exact (hpairs p m).1
    · exact (hpairs p m).2

theorem foldPairs_marked (M : Mark ok G) {f : Val → Val → Build Val} (qf : ∀ a b, Quietly (f a b)) {s₀ : Builder}
    (hf : ∀ u a b, Quiet s₀ u → Marked G u a → Marked G u b → Ends ok u (f a b) fun t v => Marked G t v) :
    ∀ (xs : List Val) {s : Builder}, Quiet s₀ s → Marks G s xs → Ends ok s (foldPairs f xs) fun t vs => Marks G t vs
  | [], _, _, _ => by rw [foldPairs]; exact Ends.pure fun _ h => absurd h List.not_mem_nil
  | [_], _, _, _ => by rw [foldPairs]; intro _ _ run; simp at run
  | a :: b :: rest, s, q0, h => by
    rw [foldPairs]
    refine Ends.bind M (qf a b) (hf s a b q0 (h a (by simp)) (h b (by simp))) fun u x q hx => ?_
    refine Ends.bind M (foldPairs_quiet f qf rest)
      (foldPairs_marked M qf hf rest (q0.trans q) fun v m => (h v (by simp [m])).quiet M q) fun u2 ys q2 hys =>
        Ends.pure ?_
    intro v m
    rcases List.mem_cons.mp m with rfl | m
    · exact hx.quiet M q2
    · exact hys v m

theorem multilinearEval_marked (M : Mark ok G) {values point : List Val} (hv : Marks G s values)
    (hp : Marks G s point) : Ends ok s (multilinearEval values point) fun t v => Marked G t v := by
  unfold multilinearEval
  refine Ends.bind M (Quietly.guard _) (Ends.guard _) fun u _ q _ => ?_
  refine Ends.bind M (by repeat quiet_step) (Ends.fold M (R := fun t xs => Marks G t xs)
    (fun _ _ => by repeat quiet_step) (hv.quiet M q) fun u2 xs r m q2 hxs => ?_) fun u3 xs q3 hxs => ?_
  · have hr := (hp r m).quiet M (q.trans q2)
    refine foldPairs_marked M (fun _ _ => by repeat quiet_step) (fun u4 a b q4 ha hb => ?_) xs (Quiet.refl _) hxs
    refine Ends.bind M (Val.add_quiet _ _) (Ends.add M ha hb) fun u5 c q5 hc => ?_
    refine Ends.bind M (Val.mul_quiet _ _) (Ends.mul M (hr.quiet M (q4.trans q5)) hc) fun u6 d q6 hd => ?_
    exact Ends.add M ((ha.quiet M q5).quiet M q6) hd
  · intro x t run _ _
    obtain ⟨h,rfl⟩ := option_run run
    exact hxs x (List.mem_of_mem_head? h)

theorem mul_scaled_right (M : Mark ok G) {a b v : Val} (run : (a.mul b).run s = some (v,t)) (st : PinState s)
    (o : ok s) (hb : Scaler G s b) : Marked G t v := by
  cases hbc : b.cells with
  | none =>
    rcases mul_none_right run hbc with ⟨_,rfl,rfl⟩ | ⟨x,_,hs⟩
    · exact Marked.constant _
    · rw [hb.1 hbc] at hs; obtain ⟨rfl,rfl⟩ := scale_zero hs; exact Marked.constant 0
  | some y =>
    cases hac : a.cells with
    | none =>
      rcases mul_none_left run hac with ⟨h,_⟩ | ⟨y',hy,hs⟩
      · rw [hbc] at h; cases h
      · exact scale_marked M hs st o (hb.2 y' hy)
    | some x =>
      obtain ⟨u,p,q,r,d,qu,hd,rfl⟩ := mul_run run hac hbc st.size
      rintro _ ⟨⟩; exact M.after qu st o hd

theorem scale_one {x : Ext} {k : E} {v : Val} (run : (Val.scale x k 1).run s = some (v,t)) :
    v = ⟨some x,k⟩ ∧ t = s := by
  simp [Val.scale] at run; obtain ⟨rfl,rfl⟩ := run; exact ⟨rfl,rfl⟩

theorem mul_scaler (M : Mark ok G) {a b v : Val} (run : (a.mul b).run s = some (v,t)) (st : PinState s) (o : ok s)
    (ha : Scaler G s a) (hb : Scaler G s b) : Scaler G t v := by
  refine ⟨fun hv => ?_,mul_scaled M run st o ha⟩
  cases hac : a.cells with
  | none =>
    rcases mul_none_left run hac with ⟨hbc,rfl,rfl⟩ | ⟨y,_,hs⟩
    · show a.offset * b.offset = 0; rw [ha.1 hac,hb.1 hbc]; exact mul_zero 0
    · rw [ha.1 hac] at hs; obtain ⟨rfl,rfl⟩ := scale_zero hs; rfl
  | some x =>
    cases hbc : b.cells with
    | none =>
      rcases mul_none_right run hbc with ⟨h,_⟩ | ⟨_,_,hs⟩
      · rw [hac] at h; cases h
      · rw [hb.1 hbc] at hs; obtain ⟨rfl,rfl⟩ := scale_zero hs; rfl
    | some y =>
      obtain ⟨u,p,q,r,d,qu,hd,rfl⟩ := mul_run run hac hbc st.size
      cases hv

theorem one_mul_scaler {b v : Val} (run : ((Val.constant 1).mul b).run s = some (v,t)) (hb : Scaler G s b) :
    Scaler G t v := by
  rcases mul_none_left run rfl with ⟨hbc,rfl,rfl⟩ | ⟨y,hy,hs⟩
  · exact ⟨fun _ => by show 1 * b.offset = 0; rw [hb.1 hbc]; exact mul_zero 1,Marked.constant _⟩
  · obtain ⟨rfl,rfl⟩ := scale_one hs
    refine ⟨fun h => ?_,fun z hz => ?_⟩
    · cases h
    · cases hz; exact hb.2 y hy

theorem powers_marked (M : Mark ok G) {base : Val} (hb : Marked G s base) (count : Nat) :
    Ends ok s (powers base count) fun t xs => Marks G t xs := by
  unfold powers
  refine Ends.bind M (by repeat quiet_step)
    (Ends.range M (R := fun t (p : Val × Array Val) => Marked G t p.1 ∧ Marks G t p.2.toList) [:count]
      (fun _ _ => by repeat quiet_step) ⟨Marked.constant 1,fun _ h => by simp at h⟩ fun u x p q hp => ?_)
    fun _ p _ hp => Ends.pure hp.2
  exact Ends.bind M (Val.mul_quiet _ _) (Ends.mul M hp.1 (hb.quiet M q)) fun u3 a q3 ha =>
    Ends.pure ⟨ha,(hp.2.quiet M q3).push (hp.1.quiet M q3)⟩

/-- The powers of a scaler from the first power on are scalers. -/
theorem powers_scalers (M : Mark ok G) {base : Val} (hb : Scaler G s base) (count : Nat) :
    Ends ok s (powers base count) fun t xs => Marks G t xs ∧ ∀ v ∈ xs.drop 1, Scaler G t v := by
  unfold powers
  refine Ends.bind M (by repeat quiet_step)
    (Ends.range M (R := fun t (p : Val × Array Val) => Marks G t p.2.toList ∧ (∀ v ∈ p.2.toList.drop 1, Scaler G t v) ∧
      (p.2.size = 0 ∧ p.1 = Val.constant 1 ∨ 0 < p.2.size ∧ Scaler G t p.1)) [:count]
      (fun _ _ => by repeat quiet_step) ⟨fun _ h => by simp at h,fun _ h => by simp at h,.inl ⟨rfl,rfl⟩⟩
      fun u x ⟨acc,xs⟩ q hp => ?_)
    fun _ p _ hp => Ends.pure ⟨hp.1,hp.2.1⟩
  intro y t run st o
  obtain ⟨a,u2,ha,run⟩ := build_bind run
  cases run
  simp only [ForInStep.value]
  have qa := Val.mul_quiet _ _ ha st.size
  obtain ⟨hm,hd,hc⟩ := hp
  rcases hc with ⟨h0,he⟩ | ⟨h0,hs⟩
  · obtain rfl := Array.eq_empty_of_size_eq_zero h0
    dsimp only at he; subst he
    refine ⟨fun v m => ?_,fun _ h => by simp at h,.inr ⟨by simp,one_mul_scaler ha (hb.quiet M q)⟩⟩
    simp only [List.push_toArray,List.nil_append,List.mem_singleton] at m
    rw [m]; exact Marked.constant 1
  · dsimp only at h0 hs hm hd ⊢
    refine ⟨(hm.quiet M qa).push (hs.2.quiet M qa),fun v m => ?_,
      .inr ⟨by simp,mul_scaler M ha st o hs (hb.quiet M q)⟩⟩
    rw [Array.toList_push,List.drop_append_of_le_length (by simpa using Nat.succ_le_of_lt h0)] at m
    rcases List.mem_append.mp m with m | m
    · exact (hd v m).quiet M qa
    · rw [List.mem_singleton] at m; rw [m]; exact hs.quiet M qa

theorem constraints_marked (M : Mark ok G) (table : Spec.Verifier.Table) {cols : List Val} (h : Marks G s cols) :
    Ends ok s (constraints table cols) fun t vs => Marks G t vs := by
  unfold constraints
  split
  · exact Ends.pure fun _ m => absurd m List.not_mem_nil
  · dsimp only
    refine Ends.bind M (Val.mul_quiet _ _) (Ends.mul M (h.get _) (h.get _)) fun u1 p q1 hp => ?_
    refine Ends.bind M (Val.add_quiet _ _) (Ends.add M ((h.quiet M q1).get _) hp) fun u2 a q2 ha => ?_
    refine Ends.bind M (Val.add_quiet _ _) (Ends.add M ((h.quiet M (q1.trans q2)).get _) (Marked.constant 1))
      fun u3 b q3 hb => ?_
    refine Ends.bind M (Val.mul_quiet _ _) (Ends.mul M ((h.quiet M ((q1.trans q2).trans q3)).get _) hb)
      fun u4 c q4 hc => Ends.pure ?_
    intro v m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · exact (ha.quiet M q3).quiet M q4
    · exact hc

theorem Marks.filterMap {xs : List (Val × Nat)} (h : ∀ p ∈ xs, Marked G s p.1) {f : Val × Nat → Option Val}
    (hf : ∀ x v, f x = some v → v = x.1) : Marks G s (xs.filterMap f) := fun v m => by
  obtain ⟨x,mx,e⟩ := List.mem_filterMap.mp m
  rw [hf x v e]; exact h x mx

theorem layerPoint_marked (M : Mark ok G) {v : Val} (h : Marked G s v) :
    Ends ok s (KeccakGkr.layerPoint v) fun t x => Marked G t x := by
  unfold KeccakGkr.layerPoint
  refine Ends.bind M (Val.mul_quiet _ _) (Ends.mul M h h) fun u1 a q1 ha => ?_
  refine Ends.bind M (Val.add_quiet _ _) (Ends.add M ha (h.quiet M q1)) fun u2 b q2 hb => ?_
  refine Ends.bind M (Val.add_quiet _ _) (Ends.add M hb (Marked.constant _)) fun u3 c q3 hc => ?_
  exact Ends.mul M hc (Marked.constant _)

theorem instanceWeights_marked (M : Mark ok G) {v : Val} (h : Marked G s v) :
    Ends ok s (KeccakGkr.instanceWeights v) fun t xs => Marks G t xs := by
  unfold KeccakGkr.instanceWeights
  refine Ends.bind M (powers_quiet _ _) (powers_marked M h _) fun u ps q hps => ?_
  exact Ends.list M (fun q h => h.quiet M q) (fun _ => sum_quiet _) fun u2 e _ q2 =>
    sum_marked M (Marks.filterMap (fun p m => (hps.quiet M q2) p.1 (List.fst_mem_of_mem_zipIdx m))
      fun ⟨p,b⟩ v e => by simp at e; exact e.2.symm)

/-- Each value of the list of pairs has marked cells. -/
abbrev PMarks (G : Builder → Ext → Prop) (s : Builder) (xs : List (Val × Nat)) : Prop := ∀ p ∈ xs, Marked G s p.1

theorem shifts_marked (M : Mark ok G) {lanes scale : List Val} (hl : Marks G s lanes) (hs : Marks G s scale) :
    Ends ok s (KeccakGkr.shifts lanes scale) fun t xs => PMarks G t xs := by
  unfold KeccakGkr.shifts
  refine Ends.bind M (by repeat quiet_step) (Ends.list M (fun q h => h.quiet M q) (fun _ => sum_quiet _)
    fun u x _ q => sum_marked M fun v m => ?_) fun u cols q hcols => ?_
  · simp only [List.mem_map] at m
    obtain ⟨y,_,rfl⟩ := m
    exact (hs.quiet M q).get _
  refine Ends.bind M (by repeat quiet_step) (Ends.range M (R := fun t (a : Array (Val × Nat)) => PMarks G t a.toList)
    [:25] (fun _ _ => by repeat quiet_step) (fun _ h => by simp at h) fun u2 l a q2 ha => ?_)
    fun u3 a q3 ha => Ends.pure ha
  have hl2 := hl.quiet M (q.trans q2)
  have hs2 := hs.quiet M (q.trans q2)
  have hc2 := Marks.quiet M hcols q2
  refine Ends.bind M (Val.add_quiet _ _) (Ends.add M (hs2.get _) (hc2.get _)) fun u4 d1 q4 hd1 => ?_
  refine Ends.bind M (Val.mul_quiet _ _) (Ends.mul M ((hl2.quiet M q4).get _) hd1) fun u5 d2 q5 hd2 => ?_
  refine Ends.bind M (Val.mul_quiet _ _) (Ends.mul M ((hl2.quiet M (q4.trans q5)).get _)
    ((hc2.quiet M (q4.trans q5)).get _)) fun u6 d3 q6 hd3 => Ends.pure ?_
  intro p m
  simp only [ForInStep.value,Array.toList_push,List.mem_append,List.mem_singleton] at m
  rcases m with (m | rfl) | rfl
  · exact (ha p m).quiet M ((q4.trans q5).trans q6)
  · exact hd2.quiet M q6
  · exact hd3

/-- The values of the weights have marked cells. -/
def WMarked (G : Builder → Ext → Prop) (s : Builder) : KeccakGkr.Weights → Prop
  | .dense ws => Marks G s ws
  | .transposed lanes point z => Marks G s lanes ∧ Marks G s point ∧ Marks G s z

theorem WMarked.quiet (M : Mark ok G) {w : KeccakGkr.Weights} (h : WMarked G s w) (q : Quiet s t) : WMarked G t w := by
  cases w with
  | dense ws => exact Marks.quiet M h q
  | transposed lanes point z => exact ⟨h.1.quiet M q,h.2.1.quiet M q,h.2.2.quiet M q⟩

theorem row_marked (M : Mark ok G) {w : KeccakGkr.Weights} {scale : List Val} (hw : WMarked G s w)
    (hs : Marks G s scale) : Ends ok s (w.row scale) fun t xs => Marks G t xs := by
  cases w with
  | dense ws =>
    unfold KeccakGkr.Weights.row
    refine Ends.list M (fun q h => h.quiet M q) (fun _ => by repeat quiet_step) fun u k _ q => ?_
    refine Ends.fold M (fun _ _ => by repeat quiet_step) (Marked.constant 0) fun u2 acc ⟨x,i⟩ m q2 hacc => ?_
    have hx := (hs.quiet M (q.trans q2)) x (List.mem_of_mem_take (List.fst_mem_of_mem_zipIdx m))
    have hws : Marks G u2 ws.toArray.toList := by simpa using (Marks.quiet M hw (q.trans q2))
    exact Ends.bind M (Val.mul_quiet _ _) (Ends.mul M hx (hws.array _)) fun u3 d q3 hd =>
      Ends.add M (hacc.quiet M q3) hd
  | transposed lanes point z =>
    unfold KeccakGkr.Weights.row
    refine Ends.bind M (KeccakGkr.shifts_quiet _ _) (shifts_marked M hw.1 hs) fun u terms q hterms => ?_
    refine Ends.list M (fun q h => h.quiet M q) (fun _ => by repeat quiet_step) fun u2 k _ q2 => ?_
    refine Ends.fold M (fun _ _ => by repeat quiet_step) (Marked.constant 0) fun u3 acc ⟨c,i⟩ m q3 hacc => ?_
    have hc := (hterms ⟨c,i⟩ m).quiet M (q2.trans q3)
    have hz := hw.2.2.quiet M ((q.trans q2).trans q3)
    exact Ends.bind M (Val.mul_quiet _ _) (Ends.mul M hc (hz.get _)) fun u4 d q4 hd => Ends.add M (hacc.quiet M q4) hd

theorem weightsOf_marked (M : Mark ok G) (windows : Nat → List Spec.Verifier.Window) {ws : List Val}
    (hw : Marks G s ws) (len : Nat) : Ends ok s (KeccakGkr.weightsOf windows ws len) fun t xs => Marks G t xs := by
  unfold KeccakGkr.weightsOf
  refine Ends.bind M (by repeat quiet_step) (Ends.loop M (R := fun t (a : Array Val) => Marks G t a.toList)
    (fun _ _ => by repeat quiet_step) (by simpa using Marks.constants len 0) fun u ⟨w,j⟩ a m q ha => ?_)
    fun u2 a q2 ha => Ends.pure ha
  have hw' := (hw w (List.fst_mem_of_mem_zipIdx m)).quiet M q
  refine Ends.bind M (by repeat quiet_step) (Ends.loop M (R := fun t (a : Array Val) => Marks G t a.toList)
    (fun _ _ => by repeat quiet_step) ha fun u3 win a3 _ q3 ha3 => ?_) fun u4 a4 q4 ha4 => Ends.pure ha4
  refine Ends.bind M (by repeat quiet_step) (Ends.range M (R := fun t (a : Array Val) => Marks G t a.toList)
    _ (fun _ _ => by repeat quiet_step) ha3 fun u5 z a5 q5 ha5 => ?_) fun u6 a6 q6 ha6 => Ends.pure ha6
  refine Ends.bind M (Val.mul_quiet _ _) (Ends.mul M (hw'.quiet M (q3.trans q5)) (Marked.constant _))
    fun u7 d q7 hd => ?_
  refine Ends.bind M (Val.add_quiet _ _) (Ends.add M ((ha5.quiet M q7).array _) hd) fun u8 e q8 he => Ends.pure ?_
  exact Marks.set (ha5.quiet M (q7.trans q8)) he _

end

end VerifierCircuit.Proof.Pins.Front
