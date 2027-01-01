module

public import VerifierCircuit.Count.ZeroPinsOneHot
import VerifierCircuit.Count.ZeroPinsKeeps
import VerifierCircuit.Count.ZeroPinsPlacements
import Batteries.Control.Lemmas

/-! # The copy class of word 0 through the announced row count

The mask checks touch only hint words and fresh products. The packed low parts keep a new
first limb when a scaled bit is added, so the product with the free inverse has three fresh limbs.
-/

@[expose] public section

namespace VerifierCircuit.Count

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal Proof Proof.Pins Proof.Pins.Front
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

section
variable {s t : Builder} {o : OneHot}

private theorem maskBits {vs : List Bool} {bs mask : List Val} {u w : Builder} {y : PUnit}
    (hb : (booleans vs).run s = some (bs,u)) (hm : o.mask.run u = some (mask,w))
    (run : (forIn ((bs.drop 1).zip mask) PUnit.unit fun x _ => do
      assertEqIf (← (Val.constant 1).add x.2) x.1 (.constant 0)
      return .yield PUnit.unit : Build PUnit).run w = some (y,t))
    (st : PinState s) (z : ZeroPins s) :
    Reach [] s t ∧ ZeroPins t ∧ ∀ b ∈ bs, Celled t b ∧ b.offset = 0 := by
  obtain ⟨r,-,bits⟩ := booleans_late (old := []) hb (Reach.refl st)
  obtain ⟨zu,clean⟩ := booleans_clean hb st z
  have q := OneHot.mask_quiet _ hm r.state.size
  let I := fun v => Reach [] s v ∧ u.parent.size ≤ v.parent.size ∧ ∀ i, Clean u i → Clean v i
  suffices h : I t from ⟨h.1,(h.2.2 0 (Clean.zero r.state zu)).pins,fun b m =>
    ⟨(bits b m).2.1.grow h.2.1,(bits b m).1⟩⟩
  refine loop_inv (I := I) (fun x m a _ b step ⟨ra,le,keep⟩ => ?_) run
    ⟨r.trans (Reach.of_quiet q r.state),q.size,fun _ c => c.quiet r.state q⟩
  obtain ⟨sel,a',hs,step⟩ := build_bind step
  obtain ⟨_,b',hx,ret⟩ := build_bind step
  cases ret
  have qa := Val.add_quiet _ _ hs ra.state.size
  have ra' := ra.trans (Reach.of_quiet qa ra.state)
  have mb := List.mem_of_mem_drop (List.of_mem_zip m).1
  obtain ⟨off,-,mark⟩ := bits x.1 mb
  have le' := Nat.le_trans le qa.size
  have check : BSteps [] s a' (assertEqIf sel x.1 (.constant 0)) fun _ _ => True :=
    assertEqIf_bsteps (fun _ => zero_check off (mark.grow le')) fun _ _ => trivial
  obtain ⟨rb,le'',-⟩ := check _ _ hx ra'
  have keep' (i) (hi : Clean u i) := (keep i hi).quiet ra.state qa
  obtain ⟨i,eq,ci⟩ := clean x.1 mb
  exact ⟨rb,Nat.le_trans le' le'',fun j h => Clean.check hx ra'.state (keep' 0 (Clean.zero r.state zu)).pins
    (.inr ⟨i,eq,keep' i ci⟩) (keep' j h)⟩

/-- Scaling an older bit cannot reproduce the first limb of the packed accumulator. -/
private theorem addScaled {α : Type} {base : Builder} {acc bit : Val} {vs : List Val} {f : Val → Build α} {y : α}
    (run : ((do
      let k ← o.select vs
      let m ← bit.mul k
      let v ← acc.add m
      f v) : Build α).run s = some (y,t))
    (st : PinState s) (ha : GateOut base.parent.size s acc) (hb : Celled base bit) :
    ∃ v u, Quiet s u ∧ GateOut base.parent.size u v ∧ (f v).run u = some (y,t) := by
  obtain ⟨k,s1,hk,run⟩ := build_bind run
  obtain ⟨m,s2,hm,run⟩ := build_bind run
  obtain ⟨v,u,hv,rest⟩ := build_bind run
  have q1 := OneHot.select_quiet _ _ hk st.size
  have st1 := q1.state st
  have q2 := q1.trans (Val.mul_quiet _ _ hm st1.size)
  have st2 := q2.state st
  refine ⟨v,u,q2.trans (Val.add_quiet _ _ hv st2.size),?_,rest⟩
  cases cm : m.cells with
  | none =>
    obtain ⟨rfl,rfl⟩ := add_none_right hv cm
    exact (ha.quiet q2).cells rfl
  | some x =>
    obtain ⟨d,hd,al,lo,-⟩ := id ha
    rcases add_run hv hd cm with ⟨rfl,-⟩ | ⟨-,e,he,ce⟩
    · obtain ⟨b,hb,bb⟩ := hb
      have lt : d[0] < s1.parent.size := Nat.lt_of_lt_of_le (AloneCells.bound al st 0) q1.size
      have gt : 0 < d[0] := Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_lt_of_le (bb 0) lo)
      have old : Marked (Off (· ≠ d[0])) s1 bit := by
        intro c hc i
        rw [hb] at hc; cases hc; exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (bb i) lo)
      have avoid := mul_scaled (off_mark (· ≠ d[0])) hm st1
        ⟨Nat.ne_of_lt gt,fun _ h => Nat.ne_of_gt (Nat.lt_of_lt_of_le lt h)⟩
        ⟨fun h => absurd h (by simp [hb]),old⟩
      exact absurd rfl (avoid d cm 0)
    · exact (GateOut.gate (Quiet.refl _) st2 he ce).mono (Nat.le_trans ha.le_size q2.size)

private theorem selected {idx : List Nat} {f : Nat → Val} {v : Val}
    (run : (o.select (idx.map f)).run s = some (v,t)) (st : PinState s) (ho : Shaped o) (nd : idx.Nodup)
    (each : ∀ i ∈ idx, f i = .constant 0 ∨ Celled s (f i) ∧ (f i).offset = 0)
    (inj : ∀ i ∈ idx, ∀ j ∈ idx, f i = f j → f i ≠ .constant 0 → i = j)
    (someBit : (∀ i ∈ idx, f i = .constant 0) → False) :
    Quiet s t ∧ Celled t v ∧ v.offset = 0 := by
  have vals (a) (m : a ∈ idx.map f) : a.offset = 0 ∧ (a ≠ .constant 0 → a.cells ≠ none) ∧ Scaler Bound s a := by
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp m
    rcases each i mi with h | ⟨⟨x,c,b⟩,off⟩
    · rw [h]; exact ⟨rfl,fun n => absurd rfl n,fun _ => rfl,Marked.constant _⟩
    · exact ⟨off,fun _ => by simp [c],fun _ => off,fun y h => by rw [c] at h; cases h; exact b⟩
  have nd' : ((idx.map f).filter fun x => decide (x ≠ .constant 0)).Nodup := by
    rw [List.filter_map]
    refine List.Nodup.map_on (fun i mi j mj e => ?_) (nd.filter _)
    obtain ⟨hi,ni⟩ := List.mem_filter.mp mi
    exact inj i hi j (List.mem_filter.mp mj).1 e (of_decide_eq_true ni)
  have has : ∃ a ∈ idx.map f, a ≠ .constant 0 := by
    by_contra h
    exact someBit fun i m => by_contra fun ne => h ⟨_,List.mem_map_of_mem m,ne⟩
  obtain ⟨x,c⟩ := Option.ne_none_iff_exists'.mp
    (OneHot.select_cells run st ho (fun a m => (vals a m).2.1) nd' has)
  exact ⟨OneHot.select_quiet _ _ run st.size,
    ⟨x,c,OneHot.select_scaled bound_mark (fun a m => (vals a m).2.2) _ _ run st trivial x c⟩,
    OneHot.select_offset run st fun a m => (vals a m).1⟩

private theorem checkCount {count total top low p : Val} {u w : Builder}
    (ha : (count.assertEq total).run s = some ((),u)) (hp : (top.mul low).run u = some (p,w))
    (hz : (p.assertEq (.constant 0)).run w = some ((),t))
    (st : PinState s) (z : ZeroPins s) (hc : Full s count) (ct : top.cells ≠ none) (cl : low.cells ≠ none) :
    PinState t ∧ ZeroPins t ∧ s.parent.size ≤ t.parent.size := by
  have su := assertEq_state ha st (.inl (hc.aloneVal.fresh st))
  have zu := assertEq_full ha z st (.inl hc)
  have q := Val.mul_quiet _ _ hp su.size
  have sw := q.state su
  obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp ct
  obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp cl
  obtain ⟨⟨d,hd,al⟩,-,off⟩ := mul_cells hp su hx hy
  have fresh := al.fresh sw
  exact ⟨assertEq_state hz sw (.inl ⟨d,hd,fresh⟩),ZeroPins.assertEq hz (zu.quiet su q) sw
    (zeroSafe_fresh_constant hd fresh rfl (by rw [off]; exact add_zero _)),
    Nat.le_trans (assertEq_size ha st) (Nat.le_trans q.size (assertEq_size hz sw))⟩

private theorem checkSum {top next sum sel : Val} {u : Builder}
    (h : (top.add next).run s = some (sum,u))
    (run : (assertEqIf sel sum (.constant 1)).run u = some ((),t))
    (st : PinState s) (z : ZeroPins s) (ct : top.cells ≠ none) (cn : next.cells ≠ none)
    (ot : top.offset = 0) (onx : next.offset = 0) : PinState t ∧ ZeroPins t := by
  have q := Val.add_quiet _ _ h st.size
  have su := q.state st
  have zu := z.quiet st q
  have off : sum.offset + (Val.constant 1).offset = 1 := by rw [add_offset h,ot,onx]; simp [Val.constant]
  by_cases one : sel = .constant 1
  · subst one
    rw [assertEqIf_one] at run
    obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp ct
    obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp cn
    rcases add_run h hx hy with ⟨-,c,-⟩ | ⟨-,d,hd,c⟩
    · exact ⟨assertEq_safe run su (.inr (.inr (.inl ⟨c,rfl⟩))),
        ZeroPins.assertEq run zu su (by unfold ZeroSafe; rw [c]; trivial)⟩
    · have al := (gate_alone hd st).1
      have nz := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_trans Nat.zero_lt_one st.base) (gate_cells hd st).2.2.1)
      exact ⟨assertEq_state run su (.inl ⟨d,c,al.fresh su⟩),
        ZeroPins.assertEq run zu su (zeroSafe_alone_offset c rfl al nz su (by rw [off]; decide))⟩
  exact ⟨(assertEqIf_guarded (old := []) one _ _ run su).state,ZeroPins.assertEqIf_guarded one (.inr off) run su zu⟩

private theorem checkInverse {below sel next : Val} {v : E} {u w : Builder} {inv m : Val}
    (hf : (Val.free v).run s = some (inv,u)) (hm : (below.mul inv).run u = some (m,w))
    (run : (assertEqIf sel m next).run w = some ((),t))
    (st : PinState s) (z : ZeroPins s) (hc : below.cells ≠ none) (onx : next.offset = 0) : ZeroPins t := by
  have q := Val.free_quiet _ hf st.size
  have su := q.state st
  have q' := q.trans (Val.mul_quiet _ _ hm su.size)
  have sw := q'.state st
  have zw := z.quiet st q'
  obtain ⟨⟨d,hd,al⟩,-,off⟩ := free_cells hf st
  by_cases one : sel = .constant 1
  · subst one
    rw [assertEqIf_one] at run
    have full : FullFrom s.parent.size u inv := by
      refine ⟨d,hd,al,fun i => ?_⟩
      unfold Val.free at hf
      obtain ⟨⟨a,b⟩,ha,e⟩ := Option.bind_eq_some_iff.mp hf
      cases e; cases hd
      rw [st.size]
      exact (free_vector_range ha _ (by simp)).1
    have ne (k : E) : below ≠ .constant k := fun e => hc (by rw [e]; rfl)
    have f := mul_full hm su full (ne 0) (ne 1) (Nat.lt_trans Nat.zero_lt_one st.base)
    exact assertEq_full run zw sw (.inl (f.full (Nat.lt_trans Nat.zero_lt_one su.base)))
  exact ZeroPins.assertEqIf_guarded one (.inl (by rw [mul_offset_zero hm su (.inr off),onx,add_zero])) run sw zw

end

/-- The row count and the checks of its selected height preserve the copy class of word 0. -/
theorem rowCountU_zero {s : Builder} {count : Val} {cells : Ext} (hc : count.cells = some cells)
    (al : AloneCells s cells) (nz : ∀ i : Fin 3, cells[i] ≠ 0) {height : OneHot} (ho : Shaped height) (floor : Nat) :
    ZBKeeps cells.toList s s (Universal.rowCount count height floor) := by
  intro result t run r z
  unfold Universal.rowCount at run
  dsimp only at run
  obtain ⟨value,s0,h0,run⟩ := build_bind run
  obtain ⟨bs,s1,h1,run⟩ := build_bind run
  obtain ⟨mask,s2,h2,run⟩ := build_bind run
  obtain ⟨_,s3,h3,run⟩ := build_bind run
  have q0 := Val.value_quiet _ h0 r.state.size
  obtain ⟨r3,z3,bits⟩ := maskBits h1 h2 h3 (q0.state r.state) (z.quiet r.state q0)
  have al3 := AloneCells.reach (al.quiet q0) r3 fun _ _ m => List.not_mem_nil m
  have len : bs.length = height.high + 1 := by simp [booleans_words h1]
  have bit (i : Nat) (hi : i ≤ height.high) : Celled s3 bs[i]! ∧ bs[i]!.offset = 0 :=
    bits _ (by rw [getElem!_pos _ _ (by omega)]; exact List.getElem_mem _)
  have atBit (i : Nat) (hi : i ≤ height.high) : bs[i]! = Val.ofWord (s0.values.size + i) := by
    rw [booleans_words h1,getElem!_pos _ _ (by simp [hi])]
    simp
  have inj (i j : Nat) (hi : i ≤ height.high) (hj : j ≤ height.high) (e : bs[i]! = bs[j]!) : i = j := by
    simpa [atBit i hi,atBit j hj,Val.ofWord,Val.fromLimbs] using e
  have bound {i : Nat} (m : i ∈ List.range' height.low (height.high + 1 - height.low)) : i ≤ height.high := by
    rw [List.mem_range'_1] at m; omega
  obtain ⟨top,s4,h4,run⟩ := build_bind run
  obtain ⟨q4,ct,ot⟩ := selected (f := fun i => bs[i]!) h4 r3.state ho List.nodup_range'
    (fun i m => .inr (bit i (bound m))) (fun i mi j mj e _ => inj i j (bound mi) (bound mj) e) (by
      intro all
      obtain ⟨v,m⟩ := List.exists_mem_of_ne_nil _ (OneHot.select_ne_nil h4)
      obtain ⟨i,mi,-⟩ := List.mem_map.mp m
      exact (bit i (bound mi)).1.cells (by rw [all i mi]; rfl))
  obtain ⟨packed,s5,h5,run⟩ := build_bind run
  have st4 := q4.state r3.state
  have q5 := pack_quiet _ _ h5 st4.size
  obtain ⟨low,s6,q6,gl,run⟩ := addScaled run (q5.state st4) (pack_gate h5 st4).2 ct
  obtain ⟨total,s7,q7,-,run⟩ := addScaled run ((q5.trans q6).state st4) gl ct
  have q := q4.trans (q5.trans (q6.trans q7))
  obtain ⟨_,s8,h8,run⟩ := build_bind run
  obtain ⟨p,s9,h9,run⟩ := build_bind run
  obtain ⟨_,s10,h10,run⟩ := build_bind run
  obtain ⟨d,cd,-⟩ := gl
  obtain ⟨st10,z10,le⟩ := checkCount h8 h9 h10 (q.state r3.state) (z3.quiet r3.state q)
    ⟨cells,hc,al3.quiet q,nz⟩ ct.cells (by simp [cd])
  obtain ⟨above,s11,h11,run⟩ := build_bind run
  have q11 := OneHot.select_quiet _ _ h11 st10.size
  have st11 := q11.state st10
  have z11 := z10.quiet st10 q11
  split at run
  · rename_i nonzero
    have grow := Nat.le_trans q.size (Nat.le_trans le q11.size)
    obtain ⟨next,s12,h12,run⟩ := build_bind run
    obtain ⟨q12,cn,onx⟩ := selected (f := fun h => if h > floor then bs[h - 1]! else .constant 0)
      h12 st11 ho List.nodup_range' (by
        intro i mi
        split
        · obtain ⟨c,o⟩ := bit (i - 1) (Nat.le_trans (Nat.sub_le _ _) (bound mi))
          exact .inr ⟨c.grow grow,o⟩
        · exact .inl rfl) (by
        intro i mi j mj e ne
        split at ne
        · rename_i hi
          rw [ite_eq_left hi] at e
          split at e
          · have := inj (i - 1) (j - 1) (by have := bound mi; omega) (by have := bound mj; omega) e
            omega
          · exact absurd e ne
        · exact absurd rfl ne) (by
        intro all
        apply nonzero
        refine OneHot.select_zeros h11 fun v m => ?_
        obtain ⟨i,mi,rfl⟩ := List.mem_map.mp m
        split
        · rename_i hi
          have e := all i mi
          rw [ite_eq_left hi] at e
          exact absurd (by rw [e]; rfl) (bit (i - 1) (by have := bound mi; omega)).1.cells
        · rfl)
    have st12 := q12.state st11
    have ct' : Celled s12 top := ct.grow (Nat.le_trans (q5.trans (q6.trans q7)).size
      (Nat.le_trans le (q11.trans q12).size))
    obtain ⟨packed',s13,h13,run⟩ := build_bind run
    have q13 := pack_quiet _ _ h13 st12.size
    obtain ⟨a,s14,q14,ga,run⟩ := addScaled run (q13.state st12) (pack_gate h13 st12).2 ct'
    obtain ⟨below,s15,q15,gb,run⟩ := addScaled run ((q13.trans q14).state st12) ga cn
    have tailq := q12.trans (q13.trans (q14.trans q15))
    obtain ⟨sum,s16,h16,run⟩ := build_bind run
    obtain ⟨_,s17,h17,run⟩ := build_bind run
    obtain ⟨st17,z17⟩ := checkSum h16 h17 (tailq.state st11) (z11.quiet st11 tailq) ct.cells cn.cells ot onx
    obtain ⟨v,s18,h18,run⟩ := build_bind run
    obtain ⟨inv,s19,h19,run⟩ := build_bind run
    obtain ⟨prod,s20,h20,run⟩ := build_bind run
    obtain ⟨_,s21,h21,ret⟩ := build_bind run
    cases ret
    have q18 := Val.value_quiet _ h18 st17.size
    obtain ⟨b,cb,-⟩ := gb
    exact checkInverse h19 h20 h21 (q18.state st17) (z17.quiet st17 q18) (by simp [cb]) onx
  · cases run; exact z11

end VerifierCircuit.Count
