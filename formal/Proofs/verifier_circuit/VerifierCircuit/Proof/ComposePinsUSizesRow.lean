module

public import VerifierCircuit.Proof.ComposePinsUSizesSelect
import LeanPcs.Field
import Batteries.Control.Lemmas

/-! # Pins of the announced row counts

`Universal.rowCount` checks its alone count against a new value, a mask bit against 0 where the guard is the constant
one, and the product of the top bit and the low part against 0, where the top bit is a selection of bits of offset 0.
Where each height exceeds the floor, the top bit and the next bit are selections of distinct bits, so their sum is new
or has no cells. The check of the inverse has a new product, the free inverse or the constant 0 on one side. So a row
count joins only the words of its count with new words and word 0.
-/

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Front

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

section
variable {old : List Word} {s₀ u : Builder}

/-- `booleans` keeps each alone word alone and returns new words of offset 0. -/
private theorem booleans_steps (values : List Bool) :
    BSteps old s₀ u (booleans values) fun t bs =>
      bs = (List.range' u.values.size values.length).map Val.ofWord ∧
        (∀ v ∈ bs, v.offset = 0 ∧ Marked (Late s₀.parent.size) t v) ∧ ∀ x, AloneCells u x → AloneCells t x := by
  intro bs t run r
  obtain ⟨rb,info⟩ := booleans_reach (old := []) run r.state
  obtain ⟨r',le,facts⟩ := booleans_late (old := old) run r
  exact ⟨r',le,booleans_words run,fun v m => ⟨(facts v m).1,(facts v m).2.2⟩,
    fun x al => AloneCells.reach al rb fun _ _ m => List.not_mem_nil m⟩

private theorem late_of_new {n : Nat} {t : Builder} {v : Val} (o : LateOk n u) (st : PinState t) (al : AloneVal t v)
    (nw : NewVal u.parent.size v) : Marked (Late n) t v := by
  obtain ⟨x,hx,a⟩ := al
  intro y hy
  rw [hx] at hy; cases hy
  exact ⟨fun i => (nw x hx i).elim .inl fun h => o.1.2 _ h,AloneCells.bound a st⟩

/-- A packed value is new or has no cells, and it has offset 0. -/
private theorem pack_steps (bits : List Val) (start : Nat) :
    BSteps old s₀ u (pack bits start) fun t v =>
      Quiet u t ∧ v.offset = 0 ∧ Marked (Late s₀.parent.size) t v := by
  refine BSteps.lateQ (pack_quiet _ _) fun v t run st o => ?_
  obtain ⟨off,h⟩ := pack_cells run st
  refine ⟨off,?_⟩
  rcases h with h | ⟨al,nw⟩
  · exact Marked.none h
  · exact late_of_new o ((pack_quiet _ _ run st.size).state st) al nw

/-- A free value is new and alone, with offset 0. -/
private theorem free_steps (e : E) :
    BSteps old s₀ u (Val.free e) fun t v =>
      Quiet u t ∧ AloneVal t v ∧ v.offset = 0 ∧ Marked (Late s₀.parent.size) t v := by
  refine BSteps.lateQ (Val.free_quiet _) fun v t run st o => ?_
  obtain ⟨al,nw,off⟩ := free_cells run st
  exact ⟨al,off,late_of_new o ((Val.free_quiet _ run st.size).state st) al nw⟩

/-- `assertEqIf` keeps the reach where its plain assertion does at the constant one. -/
theorem assertEqIf_bsteps {R : Builder → Unit → Prop} {sel a b : Val}
    (one : sel = .constant 1 → BSteps old s₀ u (a.assertEq b) R)
    (guarded : ∀ t, Reach [] u t → R t ()) : BSteps old s₀ u (assertEqIf sel a b) R := by
  by_cases h : sel = .constant 1
  · subst h; rw [assertEqIf_one]; exact one rfl
  · intro x t run r
    have g := assertEqIf_guarded (old := []) h a b run r.state
    exact ⟨r.trans (g.weaken fun _ m => absurd m (List.not_mem_nil)),g.size,guarded t g⟩

end

private theorem ofWord_inj {a b : Word} (e : Val.ofWord a = Val.ofWord b) : a = b := by
  simpa [Val.ofWord,Val.fromLimbs] using congrArg (fun v : Val => v.cells.map (·.toList)) e

private theorem word_at {n len i : Nat} (h : i < len) :
    ((List.range' n len).map Val.ofWord)[i]! = Val.ofWord (n + i) := by
  rw [getElem!_pos _ i (by simpa using h)]; simp

/-- A selection of distinct new words and zeros is marked and has offset 0. It has cells where one value is a word. -/
private theorem words_select {old : List Word} {s₀ u : Builder} {o : OneHot} {idx : List Nat} {f : Nat → Val}
    (ho : Shaped o) (nd : idx.Nodup)
    (hf : ∀ i ∈ idx, f i = .constant 0 ∨ ∃ w, f i = .ofWord w ∧ Marked (Late s₀.parent.size) u (.ofWord w) ∧
      ∀ j ∈ idx, f j = .ofWord w → j = i) :
    BSteps old s₀ u (o.select (idx.map f)) fun t r => Quiet u t ∧ Marked (Late s₀.parent.size) t r ∧
      r.offset = 0 ∧ idx ≠ [] ∧ ((∃ i ∈ idx, f i ≠ .constant 0) → r.cells ≠ none) := by
  have each (v) (m : v ∈ idx.map f) : v.offset = 0 ∧ (v ≠ .constant 0 → v.cells ≠ none) ∧
      Scaler (Late s₀.parent.size) u v := by
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp m
    rcases hf i mi with h | ⟨w,h,mw,_⟩ <;> rw [h]
    · exact ⟨rfl,fun n => absurd rfl n,fun _ => rfl,Marked.constant 0⟩
    · exact ⟨rfl,fun _ => by simp [Val.ofWord,Val.fromLimbs],fun _ => rfl,mw⟩
  have nd' : ((idx.map f).filter fun x => decide (x ≠ .constant 0)).Nodup := by
    rw [List.filter_map]
    refine List.Nodup.map_on (fun i mi j mj e => ?_) (nd.filter _)
    have mi' := List.mem_filter.mp mi
    have mj' := List.mem_filter.mp mj
    rcases hf i mi'.1 with h | ⟨w,h,_,inj⟩
    · simp [h] at mi'
    · exact (inj j mj'.1 (e.symm.trans h)).symm
  refine BSteps.lateQ (OneHot.select_quiet _ _) fun r t run st ok => ⟨?_,?_,?_,?_⟩
  · exact OneHot.select_scaled (late_mark _) (fun v m => (each v m).2.2) r t run st ok
  · exact OneHot.select_offset run st fun v m => (each v m).1
  · intro e; subst e; exact OneHot.select_ne_nil run rfl
  · rintro ⟨i,mi,nz⟩
    exact OneHot.select_cells run st ho (fun v m => (each v m).2.1) nd' ⟨f i,List.mem_map_of_mem mi,nz⟩

/-- A selection whose values are constants performs no join. -/
private theorem constant_select {old : List Word} {s₀ u : Builder} (o : OneHot) (values : List Val) :
    BSteps old s₀ u (o.select values) fun t _ => Quiet u t :=
  BSteps.calm (OneHot.select_quiet _ _)

/-- Checking an announced row count joins only the words of its alone count. Its bits are new. The height is shaped
(`ho`), so the selected top bit has cells (`OneHot.select_cells`). Else `top` can be a constant, and then the check of
`top + next` against the constant 1 has no safe side. -/
theorem rowCountU_steps {s : Builder} {count : Val} {cells : Ext} (hc : count.cells = some cells)
    (al : AloneCells s cells) {height : OneHot} (ho : Shaped height) (floor : Nat) :
    BSteps cells.toList s s (Universal.rowCount count height floor) fun t bits =>
      Marks (Late s.parent.size) t bits := by
  have M := late_mark s.parent.size
  have lt : ∀ w ∈ cells.toList, w ≠ 0 → w < s.parent.size := fun w m nz => by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
    have hi3 : i < 3 := by simpa using hi
    rcases al ⟨i,hi3⟩ with z | ⟨a,_⟩
    · exact absurd (by simpa using z) nz
    · simpa using a.bound
  have tc (u : Builder) : Touched cells.toList s u count := fun x hx w m => by
    rw [hc] at hx; cases hx; exact .inr (.inl m)
  have stay {u t : Builder} {a b : Val} (run : (a.assertEq b).run u = some ((),t)) (st : PinState u)
      (alu : AloneCells u cells) (ha : Marked (Late s.parent.size) u a) (hb : Marked (Late s.parent.size) u b) :
      AloneCells t cells := fun i => (alu i).imp_right fun ⟨a',d⟩ => by
    have avoid {v : Val} (hv : Marked (Late s.parent.size) u v) : ∀ x, v.cells = some x → cells[i] ∉ x.toList := by
      intro x hx m
      rcases hv.touched (old := []) x hx _ m with z | o | big | ⟨k,hk⟩
      · exact a'.ne_zero z
      · exact List.not_mem_nil o
      · exact Nat.not_le_of_lt (lt cells[i] (by simp) a'.ne_zero) big
      · exact a'.free k hk
    exact ⟨assertEq_alone run st a' (avoid ha) (avoid hb),d⟩
  have addScaled {u : Builder} {acc v : Val} {values : List Val} {β : Type} {k : Val → Build β}
      {Q : Builder → β → Prop} (ov : v.offset = 0) (mv : Marked (Late s.parent.size) u v)
      (ma : Marked (Late s.parent.size) u acc) (hk : ∀ t r, u.parent.size ≤ t.parent.size → Quiet u t →
        Marked (Late s.parent.size) t r → BSteps cells.toList s t (k r) Q) :
      BSteps cells.toList s u (do let e ← height.select values; let m ← v.mul e; let r ← acc.add m; k r) Q :=
    BSteps.bind (constant_select _ _) fun u1 e le1 q1 => BSteps.bind (BSteps.lateQ (Val.mul_quiet _ _)
      fun _ _ run st o => mul_scaled M run st o ⟨fun _ => ov,mv.grow le1⟩) fun u2 m le2 ⟨q2,mm⟩ =>
        BSteps.bind (BSteps.lateQ (Val.add_quiet _ _) (Ends.add M (ma.grow (by omega)) mm))
          fun u3 r le3 ⟨q3,mr⟩ => hk u3 r (by omega) (q1.trans (q2.trans q3)) mr
  unfold Universal.rowCount; dsimp only
  refine BSteps.bind (BSteps.calm (Val.value_quiet _)) fun u0 value le0 q0 => ?_
  refine BSteps.bind (booleans_steps _) fun u1 bs le1 ⟨words,hbs,keep1⟩ => ?_
  have al1 := keep1 _ (al.quiet q0)
  refine BSteps.bind (BSteps.calm (OneHot.mask_quiet _)) fun u2 mask le2 q2 => ?_
  refine BSteps.bind (BSteps.loop (R := fun u _ => AloneCells u cells) (al1.quiet q2)
    fun u x _ m le alu => ?_) fun u3 _ le3 al3 => ?_
  · have hx := hbs x.1 (List.mem_of_mem_drop (List.of_mem_zip m).1)
    refine BSteps.bind (BSteps.calm (Val.add_quiet _ _)) fun u' sel le' q' => ?_
    refine BSteps.bind (assertEqIf_bsteps (R := fun t _ => AloneCells t cells) (fun _ => ?_)
      fun t g => AloneCells.reach (alu.quiet q') g fun _ _ m => List.not_mem_nil m) fun _ _ _ al'' => BSteps.pure al''
    have mx := hx.2.grow (Nat.le_trans le2 (Nat.le_trans le le'))
    exact ((zero_check hx.1 mx).with fun _ _ run st => stay run st (alu.quiet q') mx (Marked.constant 0)).mono
      fun _ _ h => h.2
  have len : (List.map value.c0.lane.toNat.testBit (List.range (height.high + 1))).length = height.high + 1 := by simp
  have bsAt (i : Nat) (h : i ≤ height.high) : bs[i]! = Val.ofWord (u0.values.size + i) := by
    rw [words]; exact word_at (by rw [len]; omega)
  have hb1 : Marks (Late s.parent.size) u1 bs := fun v m => (hbs v m).2
  have inHeights {i : Nat} (m : i ∈ List.range' height.low (height.high + 1 - height.low)) : i ≤ height.high := by
    rw [List.mem_range'_1] at m; omega
  have notZero (w : Word) : Val.ofWord w ≠ .constant 0 := by simp [Val.ofWord,Val.fromLimbs,Val.constant]
  refine BSteps.bind (words_select (f := fun i => bs[i]!) ho List.nodup_range' fun i mi =>
    .inr ⟨_,bsAt i (inHeights mi),bsAt i (inHeights mi) ▸ (hb1.get i).grow (Nat.le_trans le2 le3),fun j mj e => ?_⟩)
    fun u4 top le4 ⟨q4,mtop,otop,hne,ctop⟩ => ?_
  · rw [bsAt j (inHeights mj)] at e; have := ofWord_inj e; word_omega
  obtain ⟨i0,mi0⟩ := List.exists_mem_of_ne_nil _ hne
  have ct : top.cells ≠ none := ctop ⟨i0,mi0,by rw [bsAt i0 (inHeights mi0)]; exact notZero _⟩
  refine BSteps.bind (pack_steps _ _) fun u5 p1 le5 ⟨q5,_,mp1⟩ => ?_
  refine addScaled otop (mtop.grow le5) mp1 fun u8 low le8 q8 mlow => ?_
  refine addScaled otop (mtop.grow (by omega)) mlow fun u11 rhs le11 q11 mrhs => ?_
  have alc : AloneCells u11 cells := al3.quiet (q4.trans (q5.trans (q8.trans q11)))
  refine BSteps.bind (assert_alone (.inl ⟨cells,hc,alc⟩) (tc u11) mrhs.touched) fun u12 _ le12 _ => ?_
  refine BSteps.bind (BSteps.lateQ (Val.mul_quiet _ _) (Ends.and
    (fun v t run st o => mul_scaled M run st o ⟨fun _ => otop,mtop.grow (by omega)⟩)
    fun v t run st _ => mul_offset_zero run st (.inl otop))) fun u13 p le13 ⟨_,mp,op⟩ => ?_
  refine BSteps.bind (zero_check op mp) fun u14 _ le14 _ => ?_
  refine BSteps.bind ((constant_select _ _).with fun x t run _ => fun h => OneHot.select_zeros run h)
    fun u15 above le15 ⟨_,zeros⟩ => ?_
  split
  · refine BSteps.bind (words_select (f := fun h => if h > floor then bs[h - 1]! else .constant 0) ho
      List.nodup_range' fun i mi => ?_) fun u16 next le16 ⟨_,mnext,onext,_,cnext⟩ => ?_
    · by_cases hi : i > floor
      · refine .inr ⟨_,by rw [ite_eq_left hi]; exact bsAt (i - 1) (by have := inHeights mi; omega),?_,fun j mj e => ?_⟩
        · exact bsAt (i - 1) (by have := inHeights mi; omega) ▸ (hb1.get (i - 1)).grow (by omega)
        · by_cases hj : j > floor
          · rw [ite_eq_left hj,bsAt (j - 1) (by have := inHeights mj; omega)] at e
            have := ofWord_inj e; word_omega
          · rw [ite_eq_right hj] at e; exact absurd e.symm (notZero _)
      · exact .inl (ite_eq_right hi)
    refine BSteps.bind (pack_steps _ _) fun u17 p2 le17 ⟨_,_,mp2⟩ => ?_
    refine addScaled otop (mtop.grow (by omega)) mp2 fun u20 below le20 _ mbelow => ?_
    refine addScaled onext (mnext.grow (by omega)) mbelow fun u23 below' le23 _ mbelow' => ?_
    refine BSteps.bind (BSteps.lateQ (Val.add_quiet _ _) (Ends.and (Ends.add M (mtop.grow (by omega))
      (mnext.grow (by omega))) (R' := fun t v => top.cells ≠ none → next.cells ≠ none → v.cells = none ∨ AloneVal t v)
      fun v t run st _ => fun ct cn => ?_)) fun u24 sum le24 ⟨_,msum,fsum⟩ => ?_
    · obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp ct
      obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp cn
      rcases add_run run hx hy with ⟨_,h,_⟩ | ⟨_,d,hd,h⟩
      · exact .inl h
      · exact .inr ⟨d,h,(gate_alone hd st).1⟩
    refine BSteps.bind (assertEqIf_bsteps (R := fun _ _ => True) (fun h1 => ?_) fun _ _ => trivial)
      fun u25 _ le25 _ => ?_
    · have cn : next.cells ≠ none := by
        refine cnext ?_
        by_contra none
        apply constant_one_ne_zero
        rw [← h1]
        refine (zeros fun v m => ?_).symm
        obtain ⟨i,mi,rfl⟩ := List.mem_map.mp m
        have : ¬ i > floor := fun hi => none ⟨i,mi,by
          rw [ite_eq_left hi,bsAt (i - 1) (by have := inHeights mi; omega)]; exact notZero _⟩
        simp [this]
      rcases fsum ct cn with h | h
      · exact assert_steps (.inr (.inr (.inl ⟨h,rfl⟩))) msum.touched (touched_none rfl)
      · exact assert_alone (.inl h) msum.touched (touched_none rfl)
    refine BSteps.bind (BSteps.calm (Val.value_quiet _)) fun u26 _ le26 _ => ?_
    refine BSteps.bind (free_steps _) fun u27 inv le27 ⟨_,alinv,_,minv⟩ => ?_
    refine BSteps.bind (BSteps.lateQ (Val.mul_quiet _ _) (Ends.and (Ends.mul M (mbelow'.grow (by omega)) minv)
      (R' := fun t v => v.cells = none ∧ v.offset = 0 ∨ AloneVal t v) fun v t run st _ => ?_))
      fun u28 m5 le28 ⟨_,mm5,fm5⟩ => ?_
    · obtain ⟨y,hy,ay⟩ := alinv
      cases hb : below'.cells with
      | some x => exact .inr (mul_cells run st hb hy).1
      | none =>
        rcases mul_none_left run hb with ⟨h,_⟩ | ⟨y',hy',hs⟩
        · rw [hy] at h; cases h
        rw [hy] at hy'; cases hy'
        rcases scale_cells hs st with ⟨_,rfl,_⟩ | ⟨_,rfl,rfl⟩ | ⟨_,al',_⟩
        · exact .inl ⟨rfl,rfl⟩
        · exact .inr ⟨y,rfl,ay⟩
        · exact .inr al'
    refine BSteps.bind (assertEqIf_bsteps (R := fun _ _ => True) (fun _ => ?_) fun _ _ => trivial)
      fun u29 _ le29 _ => BSteps.pure fun v m => (hbs v m).2.grow (by omega)
    rcases fm5 with ⟨hn,ho5⟩ | h
    · exact assert_steps (.inr (.inr (.inr ⟨.inl hn,by rw [ho5,onext]; exact add_zero _⟩))) mm5.touched
        (mnext.grow (by omega)).touched
    · exact assert_alone (.inl h) mm5.touched (mnext.grow (by omega)).touched
  · exact BSteps.pure fun v m => (hbs v m).2.grow (by omega)

end VerifierCircuit.Proof.Pins.Front
