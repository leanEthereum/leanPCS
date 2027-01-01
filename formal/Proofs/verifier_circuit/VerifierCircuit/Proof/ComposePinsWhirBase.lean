module

public import VerifierCircuit.Proof.ComposePinsStep
public import VerifierCircuit.Proof.WalkOffsets
import Batteries.Control.Lemmas

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Whir

open Spec.Field Spec.Keccak Spec.VerifierCircuit

/-- The words of the cells of a value. -/
def cellWords (v : Val) : List Word :=
  match v.cells with
  | some x => x.toList
  | none => []

/-- Each word of the cells has the property. -/
def Cells (P : Word → Prop) (v : Val) : Prop := ∀ w ∈ cellWords v, P w

/-- The property holds for word 0, for each word from the size on and for each cached word. -/
structure Closed (P : Word → Prop) (b : Builder) : Prop where
  zero : P 0
  new : ∀ w, b.parent.size ≤ w → P w
  cached : ∀ (k : UInt64) (w : Word), b.constants[k]? = some w → P w

/-- The property holds for word 0 and for each word from the size on. -/
structure Grows (P : Word → Prop) (b : Builder) : Prop where
  zero : P 0
  new : ∀ w, b.parent.size ≤ w → P w

/-- A word alone at `s₀` is one of the old words. -/
def Fine (old : List Word) (s₀ : Builder) (w : Word) : Prop := Alone s₀ w → w ∈ old

/-- A value without cells, or a value of alone cells. -/
def Lone (b : Builder) (v : Val) : Prop := v.cells = none ∨ AloneVal b v

section
variable {P : Word → Prop} {old : List Word} {s₀ s t : Builder} {a b v : Val}

theorem cells_none (h : v.cells = none) : Cells P v := by
  intro w m; simp [cellWords,h] at m

theorem cells_some {x : Ext} (h : v.cells = some x) : Cells P v ↔ ∀ w ∈ x.toList, P w := by
  simp [Cells,cellWords,h]

theorem cells_ofWord {w : Word} : Cells P (Val.ofWord w) ↔ P w ∧ P 0 := by
  simp [Cells,cellWords,Val.ofWord,Val.fromLimbs]

theorem vec_mem {n : Nat} {x : Vector Word n} {w : Word} (m : w ∈ x.toList) : ∃ i : Fin n, x[i] = w := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  exact ⟨⟨i,by simpa using hi⟩,by simp⟩

theorem Closed.grows (c : Closed P s) : Grows P s := ⟨c.zero,c.new⟩

theorem Grows.quiet (c : Grows P s) (q : Quiet s t) : Grows P t := ⟨c.zero,fun w h => c.new w (Nat.le_trans q.size h)⟩

theorem newVal_cells (h : NewVal s.parent.size v) (c : Grows P s) : Cells P v := by
  intro w m
  unfold cellWords at m
  split at m
  · rename_i x hx
    obtain ⟨i,rfl⟩ := vec_mem m
    rcases h x hx i with z | big
    · rw [z]; exact c.zero
    · exact c.new _ big
  · simp at m

theorem aloneVal_bounded (h : AloneVal s v) (st : PinState s) : ∀ w ∈ cellWords v, w < s.parent.size := by
  obtain ⟨x,hx,al⟩ := h
  intro w m
  rw [cellWords,hx] at m
  obtain ⟨i,rfl⟩ := vec_mem m
  rcases al i with z | ⟨a,_⟩
  · rw [z]; exact Nat.lt_trans Nat.zero_lt_one st.base
  · exact a.bound

theorem reach_closed (r : Reach old s₀ s) : Closed (Fine old s₀) s := by
  refine ⟨fun a => absurd rfl a.ne_zero,fun w h a => absurd (Nat.lt_of_lt_of_le a.bound r.size) (Nat.not_lt_of_le h),
    fun k w h a => ?_⟩
  by_contra n
  exact (r.alone w a n).free k h

/-- A step that touches only fine words keeps the frame. -/
theorem reach_chain {ws : List Word} (before : Reach old s₀ s) (step : Reach ws s t) (fine : ∀ w ∈ ws, Fine old s₀ w) :
    Reach old s₀ t :=
  ⟨step.state,Nat.le_trans before.size step.size,fun w al n => step.alone w (before.alone w al n) fun m =>
      n (fine w m al)⟩

theorem reach_quiet (before : Reach old s₀ s) (q : Quiet s t) : Reach old s₀ t :=
  before.trans (Reach.of_quiet q before.state)

/-- A safe assertion on fine words keeps the frame. -/
theorem assertEq_frame (run : (a.assertEq b).run s = some ((),t)) (before : Reach old s₀ s) (safe : AssertSafe s a b)
    (ha : Cells (Fine old s₀) a) (hb : Cells (Fine old s₀) b) : Reach old s₀ t := by
  have st := before.state
  refine ⟨assertEq_safe run st safe,Nat.le_trans before.size (assertEq_size run st),fun w al n => ?_⟩
  refine assertEq_alone run st (before.alone w al n) (fun x hx m => n (ha w ?_ al)) (fun x hx m => n (hb w ?_ al))
  · simpa [cellWords,hx] using m
  · simpa [cellWords,hx] using m

theorem add_cellsP (run : (a.add b).run s = some (v,t)) (st : PinState s) (c : Grows P s) (ha : Cells P a)
    (hb : Cells P b) : Cells P v := by
  cases hac : a.cells with
  | none => obtain ⟨rfl,-⟩ := add_none_left run hac; exact hb
  | some x =>
    cases hbc : b.cells with
    | none => obtain ⟨rfl,-⟩ := add_none_right run hbc; exact ha
    | some y =>
      rcases (add_cells run st hac hbc).2 with ⟨none,-⟩ | ⟨-,nw⟩
      · exact cells_none none
      · exact newVal_cells nw c

theorem scale_cellsP {x : Ext} {k l : E} (run : (Val.scale x k l).run s = some (v,t)) (st : PinState s)
    (c : Grows P s) (hx : ∀ w ∈ x.toList, P w) : Cells P v := by
  rcases scale_cells run st with ⟨-,rfl,-⟩ | ⟨-,rfl,-⟩ | ⟨-,-,nw⟩
  · exact cells_none rfl
  · exact (cells_some rfl).mpr hx
  · exact newVal_cells nw c

theorem mul_cellsP (run : (a.mul b).run s = some (v,t)) (st : PinState s) (c : Grows P s) (ha : Cells P a)
    (hb : Cells P b) : Cells P v := by
  cases hac : a.cells with
  | none =>
    rcases mul_none_left run hac with ⟨-,rfl,-⟩ | ⟨y,hy,hs⟩
    · exact cells_none rfl
    · exact scale_cellsP hs st c ((cells_some hy).mp hb)
  | some x =>
    cases hbc : b.cells with
    | none =>
      rcases mul_none_right run hbc with ⟨h,-⟩ | ⟨x',hx,hs⟩
      · rw [hac] at h; cases h
      · exact scale_cellsP hs st c ((cells_some hx).mp ha)
    | some y => exact newVal_cells (mul_cells run st hac hbc).2.1 c

theorem limbs_cellsP {r : Ext} (run : v.limbs.run s = some (r,t)) (st : PinState s) (c : Closed P s)
    (hv : Cells P v) : ∀ w ∈ r.toList, P w := by
  obtain ⟨vc,k⟩ := v
  cases vc with
  | none =>
    intro w m
    rcases constant_vector_words (by simpa [Val.limbs] using run) st.size w m with ⟨k',hk⟩ | big
    · exact c.cached k' w hk
    · exact c.new w big
  | some x =>
    by_cases hk : k = 0
    · simp [Val.limbs,hk] at run; obtain ⟨rfl,rfl⟩ := run; exact (cells_some rfl).mp hv
    · simp only [Val.limbs,ite_eq_right hk] at run
      obtain ⟨⟨cs,u⟩,hc,hg⟩ := Option.bind_eq_some_iff.mp run
      have qv := Quietly.vector _ Word.constant_quiet hc st.size
      intro w m
      obtain ⟨i,rfl⟩ := vec_mem m
      rcases (gate_cells hg (qv.state st)).2.1 i with z | big
      · rw [z]; exact c.zero
      · exact c.new _ (Nat.le_trans qv.size big)

theorem Lone.quiet (h : Lone s v) (q : Quiet s t) : Lone t v := h.imp_right (·.quiet q)

end

/-- Each successful run from `s` ends in a builder where the result has `P`. -/
structure Ends {α : Type} (s : Builder) (f : Build α) (P : α → Builder → Prop) : Prop where
  run : ∀ {x t}, f.run s = some (x,t) → P x t

/-- Each successful walk from `s` and `tr` ends in a builder where the result has `P`. -/
structure WEnds {α : Type} (s : Builder) (tr : Transcript) (f : Walk α) (P : α → Transcript → Builder → Prop) :
    Prop where
  run : ∀ {x u t}, (f.run tr).run s = some ((x,u),t) → P x u t

section
variable {α β : Type} {s : Builder} {tr : Transcript}

theorem Ends.pure {P : α → Builder → Prop} {x : α} (h : P x s) : Ends s (Pure.pure x) P :=
  ⟨by rintro _ _ ⟨⟩; exact h⟩

theorem Ends.bind {P : α → Builder → Prop} {Q : β → Builder → Prop} {f : Build α} {g : α → Build β}
    (h : Ends s f P) (k : ∀ x t, P x t → Ends t (g x) Q) : Ends s (f >>= g) Q := by
  refine ⟨fun run => ?_⟩
  obtain ⟨⟨x,t⟩,hf,hg⟩ := Option.bind_eq_some_iff.mp run
  exact (k x t (h.run hf)).run hg

theorem Ends.fail {P : α → Builder → Prop} : Ends s (failure : Build α) P :=
  ⟨fun {x t} h => by change (failure : Build α).run s = some (x,t) at h; simp at h⟩

theorem Ends.imp {P Q : α → Builder → Prop} {f : Build α} (h : Ends s f P) (k : ∀ x t, P x t → Q x t) : Ends s f Q :=
  ⟨fun run => k _ _ (h.run run)⟩

theorem WEnds.imp {P Q : α → Transcript → Builder → Prop} {f : Walk α} (h : WEnds s tr f P)
    (k : ∀ x u t, P x u t → Q x u t) : WEnds s tr f Q :=
  ⟨fun run => k _ _ _ (h.run run)⟩

theorem Ends.loop (xs : List α) (init : β) (body : α → β → Build (ForInStep β)) (I : List α → β → Builder → Prop)
    (h0 : I [] init s)
    (step : ∀ pre x rest b q, xs = pre ++ x :: rest → I pre b q →
      Ends q (body x b) (fun r q' => ∃ b', r = .yield b' ∧ I (pre ++ [x]) b' q')) :
    Ends s (forIn xs init body) (I xs) := by
  suffices h : ∀ ys pre b q, xs = pre ++ ys → I pre b q → Ends q (forIn ys b body) (I (pre ++ ys)) by
    simpa using h xs [] init s rfl h0
  intro ys
  induction ys with
  | nil => intro pre b q _ hb; rw [List.append_nil]; exact Ends.pure hb
  | cons x ys ih =>
    intro pre b q hxs hb
    rw [List.forIn_cons]
    refine (step pre x ys b q hxs hb).bind fun r c ⟨b',hr,hb'⟩ => ?_
    subst hr
    simpa using ih (pre ++ [x]) b' c (by simp [hxs]) hb'

theorem WEnds.pure {P : α → Transcript → Builder → Prop} {x : α} (h : P x tr s) : WEnds s tr (Pure.pure x) P :=
  ⟨by rintro _ _ _ ⟨⟩; exact h⟩

theorem WEnds.bind {P : α → Transcript → Builder → Prop} {Q : β → Transcript → Builder → Prop} {f : Walk α}
    {g : α → Walk β} (h : WEnds s tr f P) (k : ∀ x u t, P x u t → WEnds t u (g x) Q) : WEnds s tr (f >>= g) Q := by
  refine ⟨fun run => ?_⟩
  rw [StateT.run_bind] at run
  obtain ⟨⟨⟨x,u⟩,t⟩,hf,hg⟩ := Option.bind_eq_some_iff.mp run
  exact (k x u t (h.run hf)).run hg

theorem WEnds.lift {P : α → Transcript → Builder → Prop} {f : Build α} (h : Ends s f fun x t => P x tr t) :
    WEnds s tr (liftM f) P := by
  refine ⟨fun run => ?_⟩
  change (f.run s).bind _ = _ at run
  obtain ⟨⟨a,b⟩,hf,e⟩ := Option.bind_eq_some_iff.mp run
  cases e; exact h.run hf

theorem WEnds.quiet {P : α → Transcript → Builder → Prop} {f : Walk α} (q : WalkQuietly f)
    (size : s.parent.size = s.values.size) (h : ∀ x u t, Quiet s t → P x u t) : WEnds s tr f P :=
  ⟨fun run => h _ _ _ (q tr run size)⟩

theorem Ends.quiet {P : α → Builder → Prop} {f : Build α} (q : Quietly f) (size : s.parent.size = s.values.size)
    (h : ∀ x t, Quiet s t → P x t) : Ends s f P :=
  ⟨fun run => h _ _ (q run size)⟩

theorem WEnds.loop (xs : List α) (init : β) (body : α → β → Walk (ForInStep β))
    (I : List α → β → Transcript → Builder → Prop) (h0 : I [] init tr s)
    (step : ∀ pre x rest b u q, xs = pre ++ x :: rest → I pre b u q →
      WEnds q u (body x b) (fun r u' q' => ∃ b', r = .yield b' ∧ I (pre ++ [x]) b' u' q')) :
    WEnds s tr (forIn xs init body) (I xs) := by
  suffices h : ∀ ys pre b u q, xs = pre ++ ys → I pre b u q → WEnds q u (forIn ys b body) (I (pre ++ ys)) by
    simpa using h xs [] init tr s rfl h0
  intro ys
  induction ys with
  | nil => intro pre b u q _ hb; rw [List.append_nil]; exact WEnds.pure hb
  | cons x ys ih =>
    intro pre b u q hxs hb
    rw [List.forIn_cons]
    refine (step pre x ys b u q hxs hb).bind fun r v c ⟨b',hr,hb'⟩ => ?_
    subst hr
    simpa using ih (pre ++ [x]) b' v c (by simp [hxs]) hb'

end

/-- The two values of the record at slot `j` of fresh records from word `n` on. -/
def slot (n j : Nat) : Val × Val :=
  (Val.fromLimbs #v[n + 6 * j,n + 6 * j + 1,n + 6 * j + 2],Val.fromLimbs #v[n + 6 * j + 3,n + 6 * j + 4,n + 6 * j + 5])

private theorem free_run {e : E} {s t : Builder} {v : Val} (run : (Val.free e).run s = some (v,t)) :
    v = Val.fromLimbs #v[s.values.size,s.values.size + 1,s.values.size + 2] ∧ t.constants = s.constants ∧
      t.values.size = s.values.size + 3 := by
  cases hf : ((words e).mapM Word.free).run s with
  | none => simp [Val.free,hf] at run
  | some z =>
    obtain ⟨d,w⟩ := z
    simp [Val.free,hf] at run
    obtain ⟨rfl,rfl⟩ := run
    obtain ⟨hd,cs,sz⟩ := vector_frees hf
    refine ⟨?_,cs,sz⟩
    congr 1
    apply Vector.toList_inj.mp
    rw [hd]; simp [List.range'_succ]

/-- Fresh records hold consecutive new words and cache none of them. -/
theorem freeRecords_run {vs : List (E × E)} {s t : Builder} {dst : List (Val × Val)}
    (run : (vs.mapM freeRecord).run s = some (dst,t)) :
    dst = (List.range vs.length).map (slot s.values.size) ∧ t.constants = s.constants ∧
      t.values.size = s.values.size + 6 * vs.length := by
  induction vs generalizing s dst with
  | nil => cases run; simp
  | cons p ps ih =>
    rw [List.mapM_cons] at run
    obtain ⟨⟨r,u⟩,hr,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨rs,v⟩,hrs,run⟩ := Option.bind_eq_some_iff.mp run
    cases run
    unfold freeRecord at hr
    obtain ⟨⟨a,u1⟩,ha,hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨⟨b,u2⟩,hb,hr⟩ := Option.bind_eq_some_iff.mp hr
    cases hr
    obtain ⟨rfl,ca,sa⟩ := free_run ha
    obtain ⟨rfl,cb,sb⟩ := free_run hb
    obtain ⟨rfl,cr,sr⟩ := ih hrs
    refine ⟨?_,by rw [cr,cb,ca],by rw [List.length_cons,sr,sb,sa]; omega⟩
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map]
    congr 1
    · simp [slot,sa]
    · apply List.map_congr_left
      intro j _
      have e : s.values.size + 6 * (j + 1) = u.values.size + 6 * j := by omega
      simp only [Function.comp,slot,e]

private theorem shuffleHints_length (rows : List (Val × Val)) (dest : List Nat) (read : Word → UInt64) :
    (shuffleHints rows dest read).length = rows.length := by
  have h : ∀ (l : List ((Val × Val) × Nat)) (a : Array (E × E)),
      (l.foldl (fun b x => b.setIfInBounds x.2 (x.1.1.assigned read,x.1.2.assigned read)) a).size = a.size := by
    intro l
    induction l with
    | nil => intro a; rfl
    | cons x l ih => intro a; simp only [List.foldl_cons,ih,Array.size_setIfInBounds]
  unfold shuffleHints
  simp only [Id.run,List.forIn_pure_yield_eq_foldl]
  exact (Array.length_toList).trans ((h _ _).trans (Array.size_replicate ..))

/-- A shuffle gives fresh records of consecutive new words, each alone at the end. -/
theorem shuffle_fresh {rows : List (Val × Val)} {dest : List Nat} {s t : Builder} {out : List (Val × Val)}
    (run : (shuffle rows dest).run s = some (out,t)) (st : PinState s) :
    Quiet s t ∧ out = (List.range rows.length).map (slot s.parent.size) ∧
      s.parent.size + 6 * rows.length ≤ t.parent.size ∧
      ∀ w, s.parent.size ≤ w → w < s.parent.size + 6 * rows.length → Alone t w := by
  have q := shuffle_quiet rows dest run st.size
  unfold shuffle assignShuffle at run
  obtain ⟨⟨dst,u⟩,hd,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨_,u2⟩,hr,run⟩ := Option.bind_eq_some_iff.mp run
  cases run
  have qd := Quietly.list _ freeRecord_quiet hd st.size
  have qr := recordShuffle_quiet _ _ hr (qd.values st.size)
  obtain ⟨rfl,cs,sz⟩ := freeRecords_run hd
  rw [shuffleHints_length] at sz ⊢
  have size : s.parent.size + 6 * rows.length ≤ u.parent.size := by rw [qd.values st.size,sz,st.size]
  refine ⟨q,by rw [st.size],Nat.le_trans size qr.size,fun w lo hi => ?_⟩
  refine (alone_new qd st lo (Nat.lt_of_lt_of_le hi size) fun k hk => ?_).quiet qr
  rw [cs] at hk
  have := st.cached k _ hk
  word_omega

end VerifierCircuit.Proof.Pins.Whir
