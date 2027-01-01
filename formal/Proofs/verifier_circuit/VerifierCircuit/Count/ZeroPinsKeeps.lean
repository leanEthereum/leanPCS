module

public import VerifierCircuit.Count.ZeroPins
public import VerifierCircuit.Count.ZeroPinsBits
public import VerifierCircuit.Count.ZeroPinsFull
public import VerifierCircuit.Proof.ComposePinsWhirULast
public import VerifierCircuit.Proof.ComposePinsPoolOpenings
import Batteries.Control.Lemmas

/-! # Build steps that keep the class of word 0

`Keeps` and `WalkKeeps` state that each run keeps the pin separation and `ZeroPins`. They hold for steps without a
join, for the bit checks, for the guarded checks away from the constant 1, for the grinding checks, the query slots
and the one-hot of a single value, and they compose. `ValuesFull` and `ResidualAlone` are the facts on the fold state
of WHIR that the levels keep.
-/

@[expose] public section

namespace VerifierCircuit.Count

open LeanVM.Parameters Spec.VerifierCircuit Proof Proof.Pins Proof.Pins.Whir
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- Each run from a builder with the pin separation and `ZeroPins` ends with both. -/
def Keeps {α : Type} (f : Build α) : Prop :=
  ∀ {s x t}, f.run s = some (x,t) → PinState s → ZeroPins s → PinState t ∧ ZeroPins t

theorem booleans_keeps (values : List Bool) : Keeps (booleans values) := fun run st z =>
  ⟨(booleans_reach (old := []) run st).1.state,booleans_zero run st z⟩

/-- A pack is a new gate output of offset 0: its last step adds a new scaled word to older cells. -/
theorem pack_gate {bits : List Val} {start : Nat} {s t : Builder} {v : Val} (run : (pack bits start).run s = some (v,t))
    (st : PinState s) : v.offset = 0 ∧ Front.GateOut s.parent.size t v := by
  unfold pack at run
  obtain ⟨⟨_,s1⟩,hg,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨acc,s2⟩,hacc,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨ws,s3⟩,hws,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨m1,s4⟩,h1,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨lo,s5⟩,hlo,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨m2,s6⟩,h2,run⟩ := Option.bind_eq_some_iff.mp run
  have q1 := Quietly.guard _ hg st.size
  have q2 := Quietly.loop _ _ (fun _ _ => by repeat quiet_step) hacc (q1.values st.size)
  have q3 := Val.limbs_quiet _ hws (q2.values (q1.values st.size))
  have q13 := (q1.trans q2).trans q3
  have q4 := Val.mul_quiet _ _ h1 (q13.values st.size)
  have q5 := Val.add_quiet _ _ hlo (q4.values (q13.values st.size))
  have q15 := (q13.trans q4).trans q5
  have q6 := Val.mul_quiet _ _ h2 (q15.values st.size)
  have st3 := q13.state st
  have st4 := q4.state st3
  have st5 := q15.state st
  have st6 := q6.state st5
  have o1 : m1.offset = 0 := by
    rcases mul_none_right h1 rfl with ⟨h,_⟩ | ⟨x,_,hs⟩
    · cases h
    · exact scale_zero_offset hs st3
  have olo : lo.offset = 0 := by rw [add_offset hlo,o1]; simp [Val.ofWord,Val.fromLimbs]
  have c1 : ∃ y, m1.cells = some y := by
    rcases mul_none_right h1 rfl with ⟨h,_⟩ | ⟨x,_,hs⟩
    · cases h
    · obtain ⟨d,hd,-⟩ := Front.scale_gate hs st3 (by decide) (by decide); exact ⟨d,hd⟩
  obtain ⟨y1,hy1⟩ := c1
  have gm2 : m2.offset = 0 ∧ Front.GateOut s5.parent.size s6 m2 := by
    rcases mul_none_right h2 rfl with ⟨h,_⟩ | ⟨x,hx,hs⟩
    · cases h
    · exact ⟨scale_zero_offset hs st5,Front.scale_gate hs st5 (by decide) (by decide)⟩
  obtain ⟨om2,d2,hd2,al2,lo2,nw2⟩ := gm2
  have le : s.parent.size ≤ s5.parent.size := q15.size
  change (lo.add m2).run s6 = some (v,t) at run
  refine ⟨by rw [add_offset run,olo,om2]; simp,?_⟩
  cases hl : lo.cells with
  | none =>
    obtain ⟨rfl,rfl⟩ := add_none_left run hl
    exact (show Front.GateOut s5.parent.size t ⟨m2.cells,lo.offset + m2.offset⟩ from ⟨d2,hd2,al2,lo2,nw2⟩).mono le
  | some x =>
    have bx : x[(0 : Fin 3)] < s5.parent.size := by
      rcases (add_cells hlo st4 rfl hy1).2 with ⟨n,-⟩ | ⟨⟨x',hx',al⟩,-⟩
      · rw [hl] at n; cases n
      · rw [hl] at hx'; cases hx'
        rcases al 0 with z | ⟨a,_⟩
        · rw [z]; exact Nat.lt_trans Nat.zero_lt_one st5.base
        · exact a.bound
    rcases Front.add_run run hl hd2 with ⟨e,-⟩ | ⟨-,d,hd,hv⟩
    · have : s5.parent.size ≤ d2[(0 : Fin 3)] := lo2
      rw [← e] at this; word_omega
    · exact (Front.GateOut.gate (Quiet.refl s6) st6 hd hv).mono (Nat.le_trans le q6.size)

/-- An assertion of word 0 or alone words against cells with offsets that cancel keeps `ZeroPins`, where each word 0
meets a word of the class of word 0. The joins have the alone words as their plain sides, whatever the other side. -/
theorem assertEq_alone {s t : Builder} {a b : Val} {x y : Ext} (run : (a.assertEq b).run s = some ((),t))
    (zero : ZeroPins s) (st : PinState s) (hx : a.cells = some x) (hy : b.cells = some y)
    (k : a.offset + b.offset = 0) (al : AloneCells s x) (hz : ∀ i : Fin 3, x[i] = 0 → root s.parent y[i] = 0) :
    ZeroPins t := by
  obtain ⟨ac,ka⟩ := a
  obtain ⟨bc,kb⟩ := b
  cases hx; cases hy
  simp only at k
  change ((do let r ← (Val.mk (some y) (ka + kb)).limbs; Pins.joinAll (x.toList.zip r.toList)) : Build Unit).run s =
    _ at run
  obtain ⟨⟨r,u⟩,hl,hj⟩ := Option.bind_eq_some_iff.mp run
  simp [Val.limbs,k] at hl
  obtain ⟨rfl,rfl⟩ := hl
  dsimp only at hj
  have e (n : Nat) (hn : n < (x.toList.zip y.toList).length) :
      (x.toList.zip y.toList)[n] = (x[n]'(by simpa using hn),y[n]'(by simpa using hn)) := by
    simp [List.getElem_zip]
  refine ZeroPins.joinAll_side (side := fun n => x.toList.getD n 0) zero st.zero (fun n hn => ?_) hj
  have hn3 : n < 3 := by simpa using hn
  have gd : x.toList.getD n 0 = x[n] := by simp [List.getD_eq_getElem?_getD,hn3]
  rw [e n hn]
  rcases al ⟨n,hn3⟩ with z | ⟨a',d⟩
  · exact .inl ⟨by simp only [Fin.getElem_fin] at z; rw [z,Pins.root_zero_word],hz ⟨n,hn3⟩ z⟩
  · refine .inr ⟨.inl gd,by dsimp only; rw [gd]; simpa only [Fin.getElem_fin] using a'.plain,fun m hm ne nb => ?_⟩
    have hm3 : m < 3 := by simpa using hm
    have gm : x.toList.getD m 0 = x[m] := by simp [List.getD_eq_getElem?_getD,hm3]
    dsimp only
    rw [gm,gd]
    rw [e m hm] at nb
    rcases al ⟨m,hm3⟩ with zm | ⟨am,_⟩
    · exact absurd ⟨by simp only [Fin.getElem_fin] at zm; rw [zm,Pins.root_zero_word],hz ⟨m,hm3⟩ zm⟩ nb
    · intro eq
      have := d ⟨m,hm3⟩ (fun h => ne (congrArg Fin.val h)) (a'.only _ eq)
      exact this

/-- `bits` keeps `ZeroPins`: the pack is a new gate output whose first limb is alone and whose upper limbs are word 0
or alone, and the checked word is a word of the pack's first limb only. -/
theorem bits_keeps (word : Word) (start : Nat) : Keeps (bits word start) := by
  intro s bs t run st zero
  unfold bits at run
  obtain ⟨⟨x,s1⟩,hv,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨bs',s2⟩,hb,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨p,s3⟩,hp,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨_,s4⟩,ha,run⟩ := Option.bind_eq_some_iff.mp run
  change some _ = some _ at run
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj run)
  have q1 := Word.value_quiet _ hv st.size
  have st1 := q1.state st
  obtain ⟨st2,z2⟩ := booleans_keeps _ hb st1 (zero.quiet st q1)
  have q3 := pack_quiet _ _ hp st2.size
  have st3 := q3.state st2
  obtain ⟨op,d,hd,al,lo,nw⟩ := pack_gate hp st2
  refine ⟨assertEq_safe ha st3 (.inl (AloneVal.fresh ⟨d,hd,al⟩ st3)),
    assertEq_alone ha (z2.quiet st2 q3) st3 hd rfl (by rw [op]; simp [Val.ofWord,Val.fromLimbs]) al fun i zi => ?_⟩
  by_cases i0 : i = 0
  · subst i0; exact absurd zi (by have : s2.parent.size ≤ d[(0 : Fin 3)] := lo; have := st2.base; word_omega)
  · match i, i0 with
    | ⟨0,_⟩, i0 => exact absurd rfl i0
    | ⟨1,_⟩, _ | ⟨2,_⟩, _ => exact Pins.root_zero_word _

/-- `assertEqIf` away from the constant 1 keeps `ZeroPins` where the offsets of its sides cancel. The product of the
selector and the difference is a new value of offset 0, and it meets word 0. -/
theorem assertEqIf_zero {sel a b : Val} (one : sel ≠ .constant 1) (off : a.offset + b.offset = 0) {s t : Builder}
    (run : (assertEqIf sel a b).run s = some ((),t)) (st : PinState s) (zero : ZeroPins s) : ZeroPins t := by
  by_cases z : sel = .constant 0
  · subst z; rw [Proof.assertEqIf_zero] at run; cases run; exact zero
  simp only [assertEqIf,one,z,↓reduceIte,StateT.run_bind] at run
  obtain ⟨⟨d,s1⟩,hd,run⟩ := Option.bind_eq_some_iff.mp run
  have q1 := Val.add_quiet a b hd st.size
  have od : d.offset = 0 := by rw [add_offset hd,off]
  split at run
  · simp only [StateT.run_bind] at run
    obtain ⟨⟨v,s2⟩,hv,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨_,s3⟩,hg,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨m,s4⟩,hm,run⟩ := Option.bind_eq_some_iff.mp run
    have q2 := Val.value_quiet d hv (q1.values st.size)
    have q13 := (q1.trans q2).trans (Quietly.guard _ hg ((q1.trans q2).values st.size))
    have st3 := q13.state st
    have q4 := Val.mul_quiet sel d hm st3.size
    have st4 := q4.state st3
    have cd : ∃ y, d.cells = some y := by
      obtain ⟨c,k⟩ := d
      cases c with
      | some y => exact ⟨y,rfl⟩
      | none =>
        simp only [Val.value,Val.assigned] at hv
        cases hv
        simp only [Val.constant,Option.elim,zero_add,ne_eq,guard] at hg
        exact absurd hg (by simp [StateT.run_failure])
    obtain ⟨y,hy⟩ := cd
    obtain ⟨⟨x,hx,al⟩,-⟩ := selector_product hm st3 one z hy
    have om : m.offset = 0 := by
      cases hs : sel.cells with
      | some x' => exact (mul_cells hm st3 hs hy).2.2
      | none =>
        rcases mul_none_left hm hs with ⟨h,_⟩ | ⟨y',hy',hsc⟩
        · rw [hy] at h; cases h
        · rw [od] at hsc; exact scale_zero_offset hsc st3
    exact ZeroPins.assertEq run ((zero.quiet st q13).quiet st3 q4) st4
      (zeroSafe_fresh_constant hx (al.fresh st4) rfl (by rw [om]; simp [Val.constant]))
  · cases run; exact zero.quiet st q1

/-- The walk keeps the pin separation and `ZeroPins` from each transcript. -/
def WalkKeeps {α : Type} (f : Walk α) : Prop := ∀ tr, Keeps (f.run tr)

section
variable {α β : Type}

theorem Quietly.keeps {f : Build α} (q : Quietly f) : Keeps f := fun run st z =>
  have q' := q run st.size; ⟨q'.state st,z.quiet st q'⟩

theorem WalkQuietly.keeps {f : Walk α} (q : WalkQuietly f) : WalkKeeps f := fun tr => Quietly.keeps (q tr)

theorem Keeps.bind {f : Build α} {g : α → Build β} (hf : Keeps f) (hg : ∀ x, Keeps (g x)) : Keeps (f >>= g) := by
  intro s y u run st z
  obtain ⟨⟨x,t⟩,h1,h2⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨st1,z1⟩ := hf h1 st z
  exact hg x h2 st1 z1

theorem WalkKeeps.bind {f : Walk α} {g : α → Walk β} (hf : WalkKeeps f) (hg : ∀ x, WalkKeeps (g x)) :
    WalkKeeps (f >>= g) := by
  intro tr s y u run st z
  rw [StateT.run_bind] at run
  obtain ⟨⟨⟨x,tr1⟩,t⟩,h1,h2⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨st1,z1⟩ := hf tr h1 st z
  exact hg x tr1 h2 st1 z1

theorem WalkKeeps.lift {f : Build α} (h : Keeps f) : WalkKeeps (liftM f : Walk α) := by
  intro tr s x t run st z
  obtain ⟨⟨y,u⟩,h1,h2⟩ := Option.bind_eq_some_iff.mp run
  cases h2
  exact h h1 st z

theorem Keeps.pure (x : α) : Keeps (Pure.pure x : Build α) := Quietly.keeps (Quietly.pure x)

theorem WalkKeeps.pure (x : α) : WalkKeeps (Pure.pure x : Walk α) := WalkQuietly.keeps (WalkQuietly.pure x)

theorem Keeps.loop (xs : List α) (a : β) {f : α → β → Build (ForInStep β)} (h : ∀ x ∈ xs, ∀ v, Keeps (f x v)) :
    Keeps (forIn xs a f) := by
  induction xs generalizing a with
  | nil => exact Keeps.pure _
  | cons x xs ih =>
    rw [List.forIn_cons]
    exact Keeps.bind (h x (by simp) _) fun step => by
      cases step <;> first | exact Keeps.pure _ | exact ih _ (fun y m => h y (by simp [m]))

theorem WalkKeeps.loop (xs : List α) (a : β) {f : α → β → Walk (ForInStep β)}
    (h : ∀ x ∈ xs, ∀ v, WalkKeeps (f x v)) : WalkKeeps (forIn xs a f) := by
  induction xs generalizing a with
  | nil => exact WalkKeeps.pure _
  | cons x xs ih =>
    rw [List.forIn_cons]
    exact WalkKeeps.bind (h x (by simp) _) fun step => by
      cases step <;> first | exact WalkKeeps.pure _ | exact ih _ (fun y m => h y (by simp [m]))

theorem WalkKeeps.list (xs : List α) {f : α → Walk β} (h : ∀ x ∈ xs, WalkKeeps (f x)) : WalkKeeps (xs.mapM f) := by
  induction xs with
  | nil => exact WalkKeeps.pure _
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact WalkKeeps.bind (h x (by simp)) fun _ =>
      WalkKeeps.bind (ih fun y m => h y (by simp [m])) fun _ => WalkKeeps.pure _

/-- `readIf` runs its step from another transcript. -/
theorem WalkKeeps.readIf (sel : Val) {step : Walk α} (h : WalkKeeps step) : WalkKeeps (Transcript.readIf sel step) := by
  intro tr s x t run st z
  obtain ⟨_,_,run',-⟩ := readIf_step run
  exact h _ run' st z

/-- `switched` keeps `ZeroPins` when its step does and the selection of its output performs no join. -/
theorem WalkKeeps.switched [Mux α] (sel : Val) (keep : α) {step : Walk α} (h : WalkKeeps step)
    (each : ∀ a, Quietly (Mux.mux a sel keep)) : WalkKeeps (Transcript.switched sel keep step) := by
  unfold Transcript.switched
  split
  · exact h
  split
  · exact WalkKeeps.pure _
  refine WalkKeeps.bind (WalkQuietly.keeps WalkQuietly.get) fun t => ?_
  refine WalkKeeps.bind (WalkKeeps.readIf sel h) fun out => WalkKeeps.bind (WalkQuietly.keeps WalkQuietly.get) fun u =>
    WalkKeeps.bind (WalkKeeps.lift (Quietly.keeps (Mux.sponge_quiet _ _ _))) fun sp =>
    WalkKeeps.bind (WalkQuietly.keeps (WalkQuietly.set _)) fun _ => WalkKeeps.lift (Quietly.keeps (each out))

end

theorem WalkKeeps.wends {α : Type} {f : Walk α} {s : Builder} {tr : Transcript} (h : WalkKeeps f) (st : PinState s)
    (z : ZeroPins s) : WEnds s tr f fun _ _ t => PinState t ∧ ZeroPins t :=
  ⟨fun run => h tr run st z⟩

theorem assertEqIf_keeps {sel a b : Val} (one : sel ≠ .constant 1) (off : a.offset + b.offset = 0) :
    Keeps (assertEqIf sel a b) := fun run st z =>
  ⟨(assertEqIf_guarded (old := []) one a b run st).state,assertEqIf_zero one off run st z⟩


/-- The nonce check ends with the bit check of the nonce word. -/
theorem grindCheck_keeps (n : Nat) : WalkKeeps (Transcript.grindCheck n) := by
  unfold Transcript.grindCheck
  split
  · exact WalkKeeps.pure _
  refine WalkKeeps.bind (WalkQuietly.keeps Transcript.next_quiet) fun nonce =>
    WalkKeeps.bind (WalkQuietly.keeps WalkQuietly.get) fun t =>
    WalkKeeps.bind (WalkKeeps.lift (Quietly.keeps (Sponge.absorbNonce_quiet _ _))) fun p =>
    WalkKeeps.bind (WalkQuietly.keeps (WalkQuietly.set _)) fun _ => ?_
  have e : Functor.discard (liftM (bits p.1 n) : Walk (List Val)) =
      (liftM (bits p.1 n) : Walk (List Val)) >>= fun _ => Pure.pure PUnit.unit := by rw [bind_pure_comp]; rfl
  rw [e]
  exact WalkKeeps.bind (WalkKeeps.lift (bits_keeps _ _)) fun _ => WalkKeeps.pure _

/-- `grindCheckIf` keeps `ZeroPins`: away from the constant 1 its bits meet zero under the selector. -/
theorem grindCheckIf_keeps (sel : Val) (n : Nat) : WalkKeeps (Transcript.grindCheckIf sel n) := by
  intro tr s x t run st z
  refine (?_ : WEnds s tr (Transcript.grindCheckIf sel n) fun _ _ t => PinState t ∧ ZeroPins t).run run
  unfold Transcript.grindCheckIf
  split
  · exact (grindCheck_keeps n).wends st z
  rename_i one
  refine WEnds.bind WEnds.guard fun _ u0 b0 ⟨_,e1,e2⟩ => ?_
  subst u0 b0
  refine WEnds.bind ((WalkQuietly.keeps Transcript.next_quiet).wends st z) fun nonce u1 b1 ⟨st1,z1⟩ => ?_
  refine WEnds.bind WEnds.get fun x u t ⟨e1,e2,e3⟩ => ?_
  subst x u t
  refine WEnds.bind ((WalkKeeps.lift (Quietly.keeps (Sponge.absorbNonce_quiet _ _))).wends st1 z1)
    fun ⟨w,sp⟩ u2 b2 ⟨st2,z2⟩ => ?_
  refine WEnds.bind (WEnds.set _) fun _ u3 b3 ⟨e1,e2⟩ => ?_
  subst u3 b3
  refine WEnds.bind (P := fun bs _ t => PinState t ∧ ZeroPins t ∧ ∀ v ∈ bs, v.offset = 0)
    (WEnds.lift ⟨fun {bs t} h => ⟨(bits_keeps _ _ h st2 z2).1,(bits_keeps _ _ h st2 z2).2,fun v m => ?_⟩⟩)
    fun bs u4 b4 ⟨st4,z4,hb⟩ => ?_
  · obtain ⟨w',rfl,-⟩ := (bits_reach (old := [w]) h st2 (List.mem_singleton.mpr rfl)).2 v m
    rfl
  exact (WalkKeeps.bind (WalkKeeps.loop (bs.take n) PUnit.unit fun bit m _ => WalkKeeps.bind (WalkKeeps.lift
    (assertEqIf_keeps (a := bit) (b := .constant 0) (fun e => one (.inl e))
      (by rw [hb bit (List.mem_of_mem_take m)]; rfl))) fun _ => WalkKeeps.pure (ForInStep.yield PUnit.unit))
    fun _ => WalkKeeps.pure ()).wends st4 z4

theorem WalkKeeps.range {β : Type} (r : Std.Legacy.Range) (a : β) {f : Nat → β → Walk (ForInStep β)}
    (h : ∀ x v, WalkKeeps (f x v)) : WalkKeeps (forIn r a f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact WalkKeeps.loop _ _ fun x _ v => h x v

theorem Keeps.list {α β : Type} (xs : List α) {f : α → Build β} (h : ∀ x ∈ xs, Keeps (f x)) : Keeps (xs.mapM f) := by
  induction xs with
  | nil => exact Keeps.pure _
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact Keeps.bind (h x (by simp)) fun _ => Keeps.bind (ih fun y m => h y (by simp [m])) fun _ => Keeps.pure _

/-- The query slots keep `ZeroPins`: their only checks are the bit checks of the sample limbs. -/
theorem queries_keeps (first : Val) (level : Universal.Whir.Level) :
    WalkKeeps (Universal.Whir.queries first level) := by
  unfold Universal.Whir.queries
  dsimp only
  generalize (List.range' level.height.low level.counts.length).zip level.counts = heights
  refine WalkKeeps.bind (WalkKeeps.loop _ _ fun ⟨sel,i⟩ _ windows => ?_) fun windows => ?_
  · dsimp only
    split
    all_goals first
      | refine WalkKeeps.bind (WalkQuietly.keeps (switched_quiet _ _ Transcript.sample_quiet fun _ =>
          Mux.val_quiet _ _ _)) fun sample => ?_
      | refine WalkKeeps.bind (WalkKeeps.pure _) fun sample => ?_
    all_goals
      refine WalkKeeps.bind (WalkQuietly.keeps (WalkQuietly.lift (Val.limbs_quiet _))) fun limbs => ?_
      refine WalkKeeps.bind (WalkKeeps.list _ fun _ _ => WalkKeeps.lift (bits_keeps _ _)) fun bs => ?_
      exact WalkQuietly.keeps (by repeat quiet_step)
  exact WalkQuietly.keeps (by repeat quiet_step)

/-- The one-hot of a single value has the entry 1 only and checks no entry. -/
theorem oneHot_keeps (n : Nat) : Keeps (OneHot.new n n n) := by
  intro s o t run st z
  unfold OneHot.new at run
  obtain ⟨_,u1,g1,run1⟩ := Front.build_bind run
  obtain ⟨-,rfl⟩ := guard_run g1
  obtain ⟨_,u2,g2,run2⟩ := Front.build_bind run1
  obtain ⟨-,rfl⟩ := guard_run g2
  obtain ⟨bits,u3,hb,run3⟩ := Front.build_bind run2
  have k := booleans_keeps _ hb st z
  rw [Front.booleans_words hb] at run3
  simp only [Nat.sub_self, Nat.zero_add, show log2Ceil 1 = 0 from rfl] at run3
  obtain ⟨es,u4,he,run4⟩ := Front.build_bind run3
  cases he
  cases run4
  exact k

/-- The values of the fold state are all three alone words, or all the constant 0. A level whose last selector is not
the constant 0 can still keep the constant 0, where its tree is not active. -/
def ValuesFull (s : Builder) (state : Universal.Whir.FoldState) : Prop :=
  (∀ v ∈ state.values, Full s v) ∨ ∀ v ∈ state.values, v = .constant 0

/-- Each entry of the residual has no cells or alone cells. -/
def ResidualAlone (s : Builder) (state : Universal.Whir.FoldState) : Prop :=
  ∀ x ∈ state.residual, x.cells = none ∨ ∃ c, x.cells = some c ∧ AloneCells s c

/-- Three words of a run of words in plain classes, one class for each, have plain cells. -/
theorem plainCells_of_apart {q : Builder} {lo hi : Nat} (ap : Pool.Apart q lo hi) (h : lo + 3 ≤ hi)
    (le : hi ≤ q.parent.size) : PlainCells q #v[lo,lo + 1,lo + 2] := by
  have e (j : Fin 3) : (#v[lo,lo + 1,lo + 2] : Ext)[j] = lo + j := by match j with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl
  intro i
  have := i.isLt
  obtain ⟨pl,d⟩ := ap (#v[lo,lo + 1,lo + 2] : Ext)[i] (by rw [e]; word_omega) (by rw [e]; word_omega)
  refine ⟨by rw [e]; word_omega,pl,fun j ne r => ne (Fin.ext ?_)⟩
  have := j.isLt
  have := d (#v[lo,lo + 1,lo + 2] : Ext)[j] (by rw [e]; word_omega) (by rw [e]; word_omega) r
  rw [e,e] at this; word_omega

end VerifierCircuit.Count
