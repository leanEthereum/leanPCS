module

public import VerifierCircuit.Count.ZeroPins
public import VerifierCircuit.Proof.ComposePinsWhirULast
import Batteries.Control.Lemmas

/-! # Values of three alone words

A value whose cells are three alone words that are not word 0 is `Full`. An assertion with a `Full` side keeps
`ZeroPins`. Additions, products and selections of `Full` values, and the last claim of a sumcheck whose last round has
no equality factor, are `Full`.
-/

@[expose] public section

namespace VerifierCircuit.Count

open LeanVM.Parameters Spec.VerifierCircuit Proof Proof.Pins Proof.Pins.Whir
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The cells are three alone words and none is word 0. -/
def Full (s : Builder) (v : Val) : Prop := ∃ x, v.cells = some x ∧ AloneCells s x ∧ ∀ i : Fin 3, x[i] ≠ 0

section
variable {s t : Builder} {tr : Transcript} {v : Val}

theorem WEnds.and {α : Type} {P Q : α → Transcript → Builder → Prop} {f : Walk α} (hp : WEnds s tr f P)
    (hq : WEnds s tr f Q) : WEnds s tr f fun x u t => P x u t ∧ Q x u t :=
  ⟨fun run => ⟨hp.run run,hq.run run⟩⟩

theorem words_zero (i : Fin 3) : (words 0)[i] = 0 := by
  rw [show words (0 : E) = #v[0,0,0] by decide]
  match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl

theorem Full.quiet (h : Full s v) (q : Quiet s t) : Full t v :=
  let ⟨x,hx,al,nz⟩ := h; ⟨x,hx,al.quiet q,nz⟩

end

section
variable {s : Builder} {a b : Val}

/-- An assertion against a constant is zero safe where the cells are fresh and the sum of the offsets is 0. -/
theorem zeroSafe_fresh_constant {x : Ext} (hx : a.cells = some x) (fx : FreshCells s x) (hb : b.cells = none)
    (k : a.offset + b.offset = 0) : ZeroSafe s a b := by
  unfold ZeroSafe
  rw [hx,hb,k]
  exact fun i => ⟨(fx i).1,fun _ => words_zero i,fun _ => (fx i).2⟩

end

/-- The cells are three alone words from `n` on. -/
def FullFrom (n : Nat) (s : Builder) (v : Val) : Prop :=
  ∃ x, v.cells = some x ∧ AloneCells s x ∧ ∀ i : Fin 3, n ≤ x[i]

section
variable {n : Nat} {s t : Builder} {a b v : Val}

theorem FullFrom.quiet (h : FullFrom n s v) (q : Quiet s t) : FullFrom n t v :=
  let ⟨x,hx,al,lo⟩ := h; ⟨x,hx,al.quiet q,lo⟩

theorem FullFrom.mono {m : Nat} (h : FullFrom n s v) (le : m ≤ n) : FullFrom m s v :=
  let ⟨x,hx,al,lo⟩ := h; ⟨x,hx,al,fun i => Nat.le_trans le (lo i)⟩

theorem FullFrom.full (h : FullFrom n s v) (pos : 0 < n) : Full s v :=
  let ⟨x,hx,al,lo⟩ := h; ⟨x,hx,al,fun i => Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le pos (lo i))⟩

theorem inK_false {x : Ext} (h : x[(1 : Fin 3)] ≠ 0) : inK x = false := by
  simp only [inK,Bool.and_eq_false_iff,beq_eq_false_iff_ne]
  exact .inl h

/-- Cells from `n` on are outside `K`. -/
theorem FullFrom.not_inK {x : Ext} (h : FullFrom n s v) (hx : v.cells = some x) (pos : 0 < n) : inK x = false := by
  obtain ⟨x',hx',-,lo⟩ := h
  rw [hx] at hx'; cases hx'
  exact inK_false (by have := lo 1; word_omega)

/-- A gate with an input outside `K` gives three new alone words. -/
theorem gate_full {p q r d : Ext} (run : (gate p q r).run s = some (d,t)) (st : PinState s)
    (h : (inK p && inK q && inK r) = false) : AloneCells t d ∧ ∀ i : Fin 3, s.parent.size ≤ d[i] := by
  refine ⟨(gate_alone run st).1,fun i => ?_⟩
  simp only [gate,StateT.run_bind,StateT.run_get,pure_bind,h,Bool.false_eq_true,↓reduceIte] at run
  obtain ⟨⟨e,u⟩,he,rest⟩ := Option.bind_eq_some_iff.mp run
  simp at rest
  obtain ⟨rfl,rfl⟩ := rest
  have hd := (vector_frees he).1
  have at3 : e.toList[i.val]'(by simp) = (List.range' s.values.size 3)[i.val]'(by simp) := by simp only [hd]
  simp only [Vector.getElem_toList,List.getElem_range'] at at3
  rw [Fin.getElem_fin,at3,st.size]; word_omega

/-- A sum with a side of cells from `n` on and a side of older cells has cells from `n` on. -/
theorem add_full (run : (a.add b).run s = some (v,t)) (st : PinState s) (ha : FullFrom n s a)
    (hb : ∀ y, b.cells = some y → y[(0 : Fin 3)] < n) (pos : 0 < n) (le : n ≤ s.parent.size) : FullFrom n t v := by
  obtain ⟨x,hx,al,lo⟩ := id ha
  cases hbc : b.cells with
  | none => obtain ⟨rfl,rfl⟩ := add_none_right run hbc; exact ha
  | some y =>
    rcases Front.add_run run hx hbc with ⟨e,-⟩ | ⟨-,d,hd,hv⟩
    · have := hb y hbc; have := lo 0; rw [e] at this; word_omega
    · obtain ⟨al',lo'⟩ := gate_full hd st (by simp [ha.not_inK hx pos])
      exact ⟨d,hv,al',fun i => Nat.le_trans le (lo' i)⟩

/-- A product of a selector that is not the constant 0 or 1 and cells from `n` on has new cells. -/
theorem mul_full (run : (a.mul b).run s = some (v,t)) (st : PinState s) (hb : FullFrom n s b)
    (zero : a ≠ .constant 0) (one : a ≠ .constant 1) (pos : 0 < n) : FullFrom s.parent.size t v := by
  obtain ⟨y,hy,-,-⟩ := id hb
  have ny := hb.not_inK hy pos
  have gv {u : Builder} {p q r : Ext} (qu : Quiet s u) (hq : inK q = false)
      (h : (Val.fromLimbs <$> gate p q r).run u = some (v,t)) : FullFrom s.parent.size t v := by
    cases hg : (gate p q r).run u with
    | none => simp [hg] at h
    | some z =>
      obtain ⟨d,w⟩ := z
      simp [hg] at h
      obtain ⟨rfl,rfl⟩ := h
      obtain ⟨al,lo⟩ := gate_full hg (qu.state st) (by simp [hq])
      exact ⟨d,rfl,al,fun i => Nat.le_trans qu.size (lo i)⟩
  obtain ⟨ac,k⟩ := a
  obtain ⟨bc,l⟩ := b
  cases hy
  cases ac with
  | none =>
    simp only [Val.mul] at run
    unfold Val.scale at run
    have hk0 : k ≠ 0 := fun e => zero (by rw [e]; rfl)
    have hk1 : k ≠ 1 := fun e => one (by rw [e]; rfl)
    simp only [hk0,hk1,↓reduceIte] at run
    obtain ⟨⟨c,u⟩,hc,rest⟩ := Option.bind_eq_some_iff.mp run
    have qu := Val.limbs_quiet _ hc st.size
    obtain ⟨⟨d,w⟩,hd,e⟩ := Option.bind_eq_some_iff.mp rest
    simp at e
    obtain ⟨rfl,rfl⟩ := e
    obtain ⟨al,lo⟩ := gate_full hd (qu.state st) (by simp [ny])
    exact ⟨d,rfl,al,fun i => Nat.le_trans qu.size (lo i)⟩
  | some x =>
    simp only [Val.mul] at run
    by_cases h1 : (decide (k = 0) && decide (l = 1)) = true
    · simp only [h1,↓reduceIte] at run; exact gv (Quiet.refl s) ny run
    simp only [h1,Bool.false_eq_true,↓reduceIte] at run
    by_cases h2 : (decide (k = 1) && decide (l = 0)) = true
    · simp only [h2,↓reduceIte] at run; exact gv (Quiet.refl s) ny run
    simp only [h2,Bool.false_eq_true,↓reduceIte] at run
    obtain ⟨⟨x',u⟩,hl,rest⟩ := Option.bind_eq_some_iff.mp run
    have qu := Val.limbs_quiet _ hl st.size
    by_cases h3 : l = 1
    · simp only [h3,↓reduceIte] at rest; exact gv qu ny rest
    simp only [h3,↓reduceIte] at rest
    obtain ⟨⟨y',w⟩,hl',rest'⟩ := Option.bind_eq_some_iff.mp rest
    have qw := Val.limbs_quiet _ hl' (qu.values st.size)
    refine gv (qu.trans qw) ?_ rest'
    by_cases hl0 : l = 0
    · simp [Val.limbs,hl0] at hl'; obtain ⟨rfl,-⟩ := hl'; exact ny
    · simp only [Val.limbs,hl0,↓reduceIte] at hl'
      obtain ⟨⟨cs,v'⟩,hcs,hg⟩ := Option.bind_eq_some_iff.mp hl'
      have qv := Quietly.vector _ Word.constant_quiet hcs (qu.values st.size)
      obtain ⟨-,lo⟩ := gate_full hg ((qu.trans qv).state st) (by simp [ny])
      have := lo 1
      have := (qu.trans qv).state st |>.base
      exact inK_false (by word_omega)

/-- A selection whose new side has cells from `n` on, whose other side is older and whose selector is not a constant
0 or 1 has cells from `n` on. -/
theorem mux_full {sel on off : Val} (run : (mux sel on off).run s = some (v,t)) (st : PinState s)
    (zero : sel ≠ .constant 0) (one : sel ≠ .constant 1) (hon : FullFrom n s on)
    (hoff : ∀ y, off.cells = some y → y[(0 : Fin 3)] < n) (pos : 0 < n) (le : n ≤ s.parent.size) : FullFrom n t v := by
  unfold mux at run
  simp only [one,zero,↓reduceIte] at run
  obtain ⟨d,u1,h1,run⟩ := Front.build_bind run
  obtain ⟨p,u2,h2,h3⟩ := Front.build_bind run
  have q1 := Val.add_quiet _ _ h1 st.size
  have q2 := Val.mul_quiet _ _ h2 (q1.values st.size)
  have hd := add_full h1 st hon hoff pos le
  have hp := mul_full h2 (q1.state st) hd zero one pos
  have le1 : n ≤ u1.parent.size := Nat.le_trans le q1.size
  exact (add_full h3 ((q1.trans q2).state st) hp (fun y hy => Nat.lt_of_lt_of_le (hoff y hy) le1)
    (Nat.lt_of_lt_of_le pos le1) q2.size).mono le1

/-- A round without an equality factor ends with three new alone words: its last step adds the first coefficient, a
read of three new words. -/
theorem round_full {claim : Val} {count : Nat} {tr tr1 tr2 : Transcript} {s1 s2 : Builder} {cs : List Val} {r : Val}
    (h1 : ((Transcript.sumcheckRoundPoly count claim none).run tr).run s = some ((cs,tr1),s1))
    (h2 : (Transcript.sample.run tr1).run s1 = some ((r,tr2),s2)) (h3 : (polyEval cs r).run s2 = some (v,t))
    (st : PinState s) (g : tr.sponge.ground = none) (hb : Front.Marked Front.Bound s claim) :
    FullFrom s.parent.size t v := by
  obtain ⟨-,⟨y,hy,al⟩,-⟩ := Front.round_fresh h1 h2 h3 st g hb
  refine ⟨y,hy,al,?_⟩
  have q1 := Transcript.sumcheckRoundPoly_quiet _ _ _ tr h1 st.size
  have q2 := Transcript.sample_quiet tr1 h2 (q1.values st.size)
  unfold Transcript.sumcheckRoundPoly at h1
  obtain ⟨c,tc,sc,hc,k1⟩ := Front.walk_bind h1
  obtain ⟨rfl,-,-,-,-⟩ := Front.nextScalar_run hc st
  obtain ⟨tail,tt,stt,ht,k2⟩ := Front.walk_bind k1
  obtain ⟨sm,ts,sts,hs0,k3⟩ := Front.walk_bind k2
  obtain ⟨e,te,ste,he0,k4⟩ := Front.walk_bind k3
  cases k4
  rw [Front.polyEval_cons] at h3
  obtain ⟨a,u1,ha,run⟩ := Front.build_bind h3
  obtain ⟨m,u2,hm,hv⟩ := Front.build_bind run
  have qa := polyEval_quiet _ _ ha ((q1.trans q2).values st.size)
  have qm := Val.mul_quiet _ _ hm (qa.values ((q1.trans q2).values st.size))
  cases hmc : m.cells with
  | none =>
    obtain ⟨rfl,rfl⟩ := add_none_left hv hmc
    cases hy
    intro i; match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => simp [Front.trip]
  | some x =>
    rcases Front.add_run hv hmc (rfl : (Front.three s.parent.size).cells = some (Front.trip s.parent.size)) with
      ⟨_,h,_⟩ | ⟨_,d,hd,h⟩
    · rw [hy] at h; cases h
    · rw [hy] at h; cases h
      have base := st.base
      have q := ((q1.trans q2).trans qa).trans qm
      obtain ⟨-,lo⟩ := gate_full hd (q.state st) (by simp [inK_false (x := Front.trip s.parent.size) (by
        simp [Front.trip])])
      exact fun i => Nat.le_trans q.size (lo i)

/-- A switched round without an equality factor whose selector is not the constant 0 ends with three new alone
words. -/
theorem switchedRound_full {tr tr' : Transcript} {sel claim : Val} {count : Nat} {p : Val × Val}
    (run : ((Transcript.switched sel (Val.constant 0, claim) (do
      let cs ← Transcript.sumcheckRoundPoly count claim none
      let r ← Transcript.sample
      return (r, ← polyEval cs r))).run tr).run s = some ((p,tr'),t))
    (st : PinState s) (g : tr.sponge.ground = none) (zero : sel ≠ .constant 0) (hb : Front.Marked Front.Bound s claim) :
    FullFrom s.parent.size t p.2 := by
  have round {tr0 u : Transcript} {c : Builder} {y : Val × Val} (g0 : tr0.sponge.ground = none)
      (h : ((do
        let cs ← Transcript.sumcheckRoundPoly count claim none
        let r ← Transcript.sample
        return (r, ← polyEval cs r) : Walk (Val × Val)).run tr0).run s = some ((y,u),c)) :
      FullFrom s.parent.size c y.2 := by
    obtain ⟨cs,t1,s1,h1,k1⟩ := Front.walk_bind h
    obtain ⟨r,t2,s2,h2,k2⟩ := Front.walk_bind k1
    obtain ⟨x,t3,s3,h3,k3⟩ := Front.walk_bind k2
    obtain ⟨hp,rfl⟩ := Front.lift_run h3
    cases k3
    exact round_full h1 h2 hp st g0 hb
  by_cases one : sel = .constant 1
  · subst one; rw [switched_one] at run; exact round g run
  obtain ⟨y,v,c,sp,d,hr,hs,ho,rfl⟩ := switched_run one zero run
  obtain ⟨tr0,v',run',sponge,-,-,-⟩ := readIf_step hr
  have hy := round (sponge ▸ g) run'
  have qc := (by repeat quiet_step : WalkQuietly _) tr0 run' st.size
  have qd := Mux.sponge_quiet _ _ _ hs (qc.values st.size)
  change ((do return (← Mux.mux y.1 sel (Val.constant 0), ← Mux.mux y.2 sel claim)) : Build _).run d = _ at ho
  obtain ⟨a,u1,ha,ho⟩ := Front.build_bind ho
  obtain ⟨b,u2,hb2,ho⟩ := Front.build_bind ho
  cases ho
  have q1 := Mux.val_quiet _ _ _ ha ((qc.trans qd).values st.size)
  have q := (qc.trans qd).trans q1
  exact mux_full hb2 (q.state st) zero one (hy.quiet (qd.trans q1)) (fun x hx => hb x hx 0)
    (Nat.lt_trans Nat.zero_lt_one st.base) q.size

/-- A switched sumcheck whose last round has no equality factor and a selector that is not the constant 0 ends with
three new alone words. -/
theorem switchedSumcheck_full {tr tr' : Transcript} {claim : Val} {count : Nat} {rounds : List (Val × Option Val)}
    {sel : Val} {pt : List Val}
    (run : ((Universal.switchedSumcheck claim count rounds).run tr).run s = some (((pt,v),tr'),t)) (st : PinState s)
    (g : tr.sponge.ground = none) (last : rounds.getLast? = some (sel,none)) (zero : sel ≠ .constant 0)
    (hb : Front.Marked Front.Bound s claim)
    (hr : ∀ r ∈ rounds, Front.Marked Front.Bound s r.1 ∧ ∀ e, r.2 = some e → Front.Marked Front.Bound s e) :
    FullFrom s.parent.size t v := by
  obtain ⟨init,rfl⟩ := List.getLast?_eq_some_iff.mp last
  unfold Universal.switchedSumcheck at run
  obtain ⟨⟨c,p⟩,tr1,s1,loop,k⟩ := Front.walk_bind run
  cases k
  clear run last
  generalize (#[] : Array Val) = point at loop
  induction init generalizing claim point tr s with
  | nil =>
    rw [List.nil_append,List.forIn_cons] at loop
    obtain ⟨step,tr2,s2,h2,k2⟩ := Front.walk_bind loop
    obtain ⟨⟨ch,nx⟩,tr3,s3,h3,k3⟩ := Front.walk_bind h2
    cases k3
    simp only [List.forIn_nil] at k2
    cases k2
    exact switchedRound_full h3 st g zero hb
  | cons y ys ih =>
    obtain ⟨sel',e⟩ := y
    rw [List.cons_append,List.forIn_cons] at loop
    obtain ⟨step,tr2,s2,h2,k2⟩ := Front.walk_bind loop
    obtain ⟨⟨ch,nx⟩,tr3,s3,h3,k3⟩ := Front.walk_bind h2
    cases k3
    dsimp only at k2
    have q := (by repeat quiet_step : WalkQuietly _) tr h3 st.size
    have hy := hr (sel',e) (by simp)
    obtain ⟨g3,-,hnx⟩ := Front.switchedRound_marked Front.bound_mark hy.1 hb hy.2 _ _ _ h3 st trivial g
    exact (ih (q.state st) g3 hnx (fun r m => ⟨((hr r (by simp [m])).1).quiet Front.bound_mark q,
      fun e' he => ((hr r (by simp [m])).2 e' he).quiet Front.bound_mark q⟩) _ k2).mono q.size

end

/-- An assertion with a side of three alone words that are not word 0 keeps `ZeroPins`. -/
theorem assertEq_full {s t : Builder} {a b : Val} (run : (a.assertEq b).run s = some ((),t)) (zero : ZeroPins s)
    (st : PinState s) (h : Full s a ∨ Full s b) : ZeroPins t :=
  ZeroPins.assertEq_plain run zero st (h.imp (fun ⟨x,hx,al,nz⟩ => ⟨x,hx,PlainCells.of_alone al nz⟩)
    fun ⟨y,hy,al,nz⟩ => ⟨y,hy,PlainCells.of_alone al nz⟩)

theorem Full.aloneVal {s : Builder} {v : Val} (h : Full s v) : AloneVal s v :=
  let ⟨x,hx,al,_⟩ := h; ⟨x,hx,al⟩

theorem Full.of_alone {s t : Builder} {v : Val} (h : Full s v) (a : AloneVal t v) : Full t v := by
  obtain ⟨x,hx,-,nz⟩ := h
  obtain ⟨y,hy,al⟩ := a
  rw [hx] at hy; cases hy
  exact ⟨x,hx,al,nz⟩

end VerifierCircuit.Count
