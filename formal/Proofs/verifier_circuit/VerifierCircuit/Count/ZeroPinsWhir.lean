module

public import VerifierCircuit.Count.ZeroPinsLevel
public import VerifierCircuit.Proof.AsmUBase
import Batteries.Control.Lemmas

/-! # The class of word 0 in the universal WHIR verifier

The WHIR verifier on the pool of hash units keeps `ZeroPins`. Each of its assertions has a side of alone words, a side
that meets word 0 only in the class of word 0, or a new gate output against cells of the class of word 0. The values of
the fold state are three alone words each, or the constant 0 until the first level that adds rows to them.
-/

@[expose] public section

namespace VerifierCircuit.Count

open LeanVM.Parameters Spec.VerifierCircuit Proof Proof.Pins Proof.Pins.Whir
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- A fold over pairs keeps a property of the builder and the values where each step does. -/
theorem foldPairs_cells {R : Builder → Val → Prop} {f : Val → Val → Build Val} {s₀ : Builder} (st₀ : PinState s₀)
    (hR : ∀ q q' v, Quiet q q' → R q v → R q' v)
    (hf : ∀ a b q, Quiet s₀ q → R q a → R q b → Ends q (f a b) fun v q' => Quiet q q' ∧ R q' v) :
    ∀ (xs : List Val) (q : Builder), Quiet s₀ q → (∀ x ∈ xs, R q x) →
      Ends q (foldPairs f xs) fun ys q' => Quiet q q' ∧ ∀ y ∈ ys, R q' y
  | a :: b :: rest, q, hq, h => by
    rw [foldPairs]
    refine Ends.bind (hf a b q hq (h a (by simp)) (h b (by simp))) fun v q1 ⟨qq1,hv⟩ => ?_
    refine Ends.bind (foldPairs_cells st₀ hR hf rest q1 (hq.trans qq1) fun x m => hR q q1 x qq1 (h x (by simp [m])))
      fun ys q2 ⟨qq2,hys⟩ => ?_
    refine Ends.pure ⟨qq1.trans qq2,fun y m => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact hR q1 q2 _ qq2 hv
    · exact hys y m
  | [], q, _, _ => by rw [foldPairs]; exact Ends.pure ⟨Quiet.refl _,by simp⟩
  | [_], q, _, _ => by rw [foldPairs]; exact Ends.fail

/-- The value of `novelEval` has offset 0 and new cells, no cells or the cells of a coefficient, where the
coefficients and the coordinates have offset 0. -/
theorem novelEval_cells {coefficients what : List Val} {s t : Builder} {e : Val}
    (run : (Whir.novelEval coefficients what).run s = some (e,t)) (st : PinState s)
    (hc : ∀ c ∈ coefficients, c.offset = 0) : CellsFrom s t coefficients e ∧ e.offset = 0 := by
  let R := fun (q : Builder) (v : Val) => CellsFrom s q coefficients v ∧ v.offset = 0
  have hR : ∀ q q' v, Quiet q q' → R q v → R q' v := fun q q' v qq h => ⟨h.1.quiet qq,h.2⟩
  have step : ∀ (w : Val) (a b : Val) (q : Builder), Quiet s q → R q a → R q b →
      Ends q (do a.add (← w.mul b)) fun v q' => Quiet q q' ∧ R q' v := by
    intro w a b q hq ha hb
    have stq := hq.state st
    refine Ends.bind (P := fun m q2 => CellsFrom q q2 [b] m ∧ m.offset = 0 ∧ Quiet q q2)
      ⟨fun h => mul_from_right h stq hb.2⟩ fun m q2 ⟨cm,om,qm⟩ => ⟨fun {v q3} h => ?_⟩
    obtain ⟨cv,ov,qv⟩ := add_from h (qm.state stq)
    refine ⟨qm.trans qv,cv.bind (fun x mx => ?_) qv (Nat.le_trans hq.size qm.size),by rw [ov,ha.2,om]; simp⟩
    rcases List.mem_cons.mp mx with rfl | mx
    · exact ha.1.quiet qm
    · rw [List.mem_singleton.mp mx]
      exact cm.bind (fun y my => by rw [List.mem_singleton.mp my]; exact hb.1) qm hq.size
  unfold Whir.novelEval at run
  obtain ⟨⟨ys,q1⟩,h1,h2⟩ := Option.bind_eq_some_iff.mp run
  suffices h : ∀ (ws : List Val) xs q, Quiet s q → (∀ x ∈ xs, R q x) →
      Ends q (ws.foldlM (fun xs w => foldPairs (fun a b => do a.add (← w.mul b)) xs) xs)
        (fun ys q' => Quiet q q' ∧ ∀ y ∈ ys, R q' y) by
    obtain ⟨-,hys⟩ := (h what coefficients s (Quiet.refl s) fun c m => ⟨CellsFrom.self m,hc c m⟩).run h1
    obtain ⟨e1,e2⟩ := (Ends.option ys.head?).run h2
    subst e2
    exact hys e (List.mem_of_mem_head? e1)
  intro ws
  induction ws with
  | nil => exact fun xs q _ hx => Ends.pure ⟨Quiet.refl _,hx⟩
  | cons w ws ih =>
    intro xs q hq hx
    rw [List.foldlM_cons]
    refine Ends.bind (foldPairs_cells st hR (fun a b q' hq' ha hb => step w a b q' hq' ha hb) xs q hq hx)
      fun ys q1 ⟨qq1,hys⟩ => ?_
    exact (ih ys q1 (hq.trans qq1) hys).imp fun _ _ ⟨qq2,h⟩ => ⟨qq1.trans qq2,h⟩

/-- A join with word 0 keeps fresh cells: it moves one class into the class of word 0. -/
theorem FreshCells.join_zero {s t : Builder} {c : Ext} {a : Word} (h : FreshCells s c) (st : PinState s)
    (run : (join a 0).run s = some ((),t)) : FreshCells t c := by
  have r := Pins.root_join run
  have cs : t.constants = s.constants := by have h := run; change some _ = some _ at h; cases h; rfl
  have z0 := Pins.root_zero_word s.parent
  have e (u : Word) : root t.parent u = if root s.parent u = root s.parent a then 0 else root s.parent u := by
    rw [r u,z0,Nat.max_zero,Nat.min_zero]
  intro i
  obtain ⟨b,side⟩ := h i
  refine ⟨by rw [join_size run]; exact b,?_⟩
  by_cases hi : root s.parent c[i] = root s.parent a
  · exact .inl (by rw [e,ite_eq_left hi])
  rcases side with z | ⟨pl,d⟩
  · exact .inl (by rw [e,ite_eq_right hi,z])
  have nz := Plain.root_ne_zero pl st.zero
  refine .inr ⟨fun k w hw => ?_,fun j ne => ?_⟩
  · rw [cs] at hw
    rw [e,e,ite_eq_right hi]
    split
    · exact Ne.symm nz
    · exact pl k w hw
  · rw [e,e,ite_eq_right hi]
    split
    · exact Ne.symm nz
    · exact d j ne

theorem FreshCells.joinAll_zero {pairs : List (Word × Word)} {s t : Builder} {c : Ext} (h : FreshCells s c)
    (st : PinState s) (zero : ∀ p ∈ pairs, p.2 = 0) (run : (Pins.joinAll pairs).run s = some ((),t)) :
    FreshCells t c := by
  induction pairs generalizing s with
  | nil => simp [Pins.joinAll] at run; cases run; exact h
  | cons p rest ih =>
    obtain ⟨x,y⟩ := p
    obtain rfl : y = 0 := zero (x,y) (by simp)
    let m := max (root s.parent x) (root s.parent 0)
    let n := min (root s.parent x) (root s.parent 0)
    let u : Builder := {s with parent := s.parent.set! m n}
    have he : (join x 0).run s = some ((),u) := rfl
    have tail : (Pins.joinAll rest).run u = some ((),t) := by
      simpa [Pins.joinAll,List.forIn_cons,bind_assoc,he] using run
    have stu := join_state he st (.inr (.inr (.inr (Pins.root_zero_word _))))
    exact ih (FreshCells.join_zero h st he) stu (fun p m => zero p (by simp [m])) tail

/-- A residual check against the constant 0 keeps `ZeroPins` and fresh residual cells. The checked value is new cells,
the cells of a residual entry or no cells, and the check joins its cells with word 0 only. -/
theorem zeroCheck_step {s t : Builder} {state : Universal.Whir.FoldState} {coords : List Val}
    (offsets : ∀ x ∈ state.residual, x.offset = 0) (st : PinState s) (zero : ZeroPins s)
    (fresh : ∀ x ∈ state.residual, ∀ c, x.cells = some c → FreshCells s c)
    (run : ((Whir.novelEval state.residual coords) >>= fun e => e.assertEq (.constant 0)).run s = some ((),t)) :
    PinState t ∧ ZeroPins t ∧ ∀ x ∈ state.residual, ∀ c, x.cells = some c → FreshCells t c := by
  obtain ⟨⟨e,q1⟩,h1,h2⟩ := Option.bind_eq_some_iff.mp run
  have q := novelEval_quiet _ _ h1 st.size
  have st1 := q.state st
  obtain ⟨cf,oe⟩ := novelEval_cells h1 st offsets
  have fr1 : ∀ x ∈ state.residual, ∀ c, x.cells = some c → FreshCells q1 c :=
    fun x m c hx => FreshCells.quiet (fresh x m c hx) st q
  obtain ⟨ec,k⟩ := e
  simp only at oe
  subst oe
  cases ec with
  | none =>
    simp only [Val.assertEq,Val.constant,add_zero] at h2
    simp at h2
    cases h2
    exact ⟨st1,zero.quiet st q,fr1⟩
  | some x =>
    have fx : FreshCells q1 x := by
      rcases cf with n | ⟨a,ma,ea⟩ | ⟨⟨y,hy,al⟩,-⟩
      · cases n
      · exact fr1 a ma x ea.symm
      · cases hy; exact AloneCells.fresh al st1
    refine ⟨assertEq_safe h2 st1 (.inl ⟨x,rfl,fx⟩),ZeroPins.assertEq h2 (zero.quiet st q) st1
      (zeroSafe_fresh_constant rfl fx rfl (by simp [Val.constant])),fun y m c hy => ?_⟩
    change ((do let r ← (Val.constant (0 + 0)).limbs; Pins.joinAll (x.toList.zip r.toList))
      : Build Unit).run q1 = _ at h2
    rw [show (0 : E) + 0 = 0 from add_zero 0] at h2
    obtain ⟨⟨r,u⟩,hl,hj⟩ := Option.bind_eq_some_iff.mp h2
    have hl' : (Val.constant 0).limbs.run q1 = some (r,u) := hl
    rw [zero_limbs st1] at hl'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hl')
    refine FreshCells.joinAll_zero (fr1 y m c hy) st1 (fun p mp => ?_) hj
    have := (List.of_mem_zip mp).2
    simp at this
    exact this

/-- `last` keeps `ZeroPins` where the values of the fold state are all three alone words or all the constant 0 and
the residual has alone cells. -/
theorem lastU_zero {s : Builder} {tr : Transcript} {state : Universal.Whir.FoldState} {opening : Universal.Opening}
    (inv : FoldPins s state) (zero : ZeroPins s) (g : tr.sponge.ground = none) (hbasis : ∀ x, Quietly (opening.basis x))
    (rounds : ∀ r ∈ opening.ladder.rounds, Below s.parent.size r)
    (final : ∃ sel, opening.ladder.rounds.getLast? = some sel ∧ sel ≠ .constant 0)
    (values : ValuesFull s state) (residual : ResidualAlone s state) :
    WEnds s tr (state.last opening) fun _ _ t => ZeroPins t := by
  unfold Universal.Whir.FoldState.last
  dsimp only
  refine WEnds.bind (WEnds.loop _ _ _ (fun pre _ u q => u = tr ∧ PinState q ∧ ZeroPins q ∧
      s.parent.size ≤ q.parent.size ∧ ((∀ k, pre.length ≤ k → ∀ v, state.values[k]? = some v → Full q v) ∨
        (∀ v ∈ state.values, v = .constant 0) ∧ ∀ x ∈ state.residual, ∀ c, x.cells = some c → FreshCells q c))
    ⟨rfl,inv.state,zero,Nat.le_refl _,values.imp (fun full k _ v h => full v (List.mem_of_getElem? h))
      fun zeros => ⟨zeros,fun x m c hc => by
        rcases residual x m with n | ⟨c',hc',al⟩
        · rw [n] at hc; cases hc
        · rw [hc] at hc'; cases hc'; exact AloneCells.fresh al inv.state⟩⟩ ?step)
    fun _ u1 t1 ⟨e1,st1,z1,l1,_⟩ => ?_
  case step =>
    rintro pre ⟨value,coords⟩ rest _ u q hxs ⟨rfl,stq,zq,lq,full | ⟨zeros,fr⟩⟩
    rotate_left
    · have hj : (state.values.zip state.normalized)[pre.length]? = some (value,coords) := by rw [hxs]; simp
      obtain ⟨hv,hc⟩ := List.getElem?_zip_eq_some.mp hj
      rw [zeros value (List.mem_of_getElem? hv)]
      refine ⟨fun {r u' q'} h => ?_⟩
      rw [StateT.run_bind] at h
      obtain ⟨⟨⟨e,u1⟩,q1⟩,h1,h2⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨he,rfl⟩ := Front.lift_run h1
      dsimp only at h2
      rw [StateT.run_bind] at h2
      obtain ⟨⟨⟨_,u2⟩,q2⟩,h3,h4⟩ := Option.bind_eq_some_iff.mp h2
      obtain ⟨ha,rfl⟩ := Front.lift_run h3
      change some _ = some _ at h4
      simp only [Option.some.injEq,Prod.mk.injEq] at h4
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h4
      have whole : ((Whir.novelEval state.residual coords) >>= fun e => e.assertEq (.constant 0)).run q =
          some ((),q2) := by
        simp only [StateT.run_bind,he]; exact ha
      obtain ⟨st2,z2,fr2⟩ := zeroCheck_step (fun x m => (inv.others x (List.mem_append_left _ m)).1) stq zq fr whole
      exact ⟨_,rfl,rfl,st2,z2,Nat.le_trans lq (Nat.le_trans (novelEval_quiet _ _ he stq.size).size
        (assertEq_size ha ((novelEval_quiet _ _ he stq.size).state stq))),.inr ⟨zeros,fr2⟩⟩
    have hj : (state.values.zip state.normalized)[pre.length]? = some (value,coords) := by rw [hxs]; simp
    obtain ⟨hv,hc⟩ := List.getElem?_zip_eq_some.mp hj
    have lone (k : Nat) (lk : pre.length ≤ k) (v : Val) (hk : state.values[k]? = some v) : Lone q v :=
      let ⟨x,hx,al,_⟩ := full k lk v hk; .inr ⟨x,hx,al⟩
    have g : Grows (fun w => ∀ k, pre.length < k → ∀ v, state.values[k]? = some v → w ∈ cellWords v → w = 0) q :=
      ⟨fun _ _ _ _ _ => rfl,fun w hw k lk v hk m => absurd (Lone.below (lone k (Nat.le_of_lt lk) v hk) stq w m)
        (Nat.not_lt_of_le hw)⟩
    have cP : ∀ x ∈ state.residual ++ state.normalized.flatten, x.offset = 0 ∧
        Cells (fun w => ∀ k, pre.length < k → ∀ v, state.values[k]? = some v → w ∈ cellWords v → w = 0) x :=
      fun x mx => ⟨(inv.others x mx).1,fun w mw k _ v hk m =>
        apart_iff.mp (inv.shared v (List.mem_of_getElem? hk) x mx) w m mw⟩
    refine WEnds.bind (WEnds.liftE (novelEval_from stq g (fun c m => cP c (List.mem_append_left _ m))
      fun c m => cP c (List.mem_append_right _ (List.mem_flatten.mpr ⟨coords,List.mem_of_getElem? hc,m⟩))))
      fun e u1 q1 ⟨e1,qq1,_,ce⟩ => ?_
    subst u1
    have st1 := qq1.state stq
    refine WEnds.bind (WEnds.liftE ⟨fun h => h⟩) fun _ u2 q2 ⟨e2,h2⟩ => ?_
    subst u2
    refine WEnds.pure ⟨_,rfl,rfl,assertEq_safe h2 st1
        (.inr (.inl (((full _ (Nat.le_refl _) value hv).quiet qq1).aloneVal.fresh st1))),
      assertEq_full h2 (zq.quiet stq qq1) st1 (.inr ((full _ (Nat.le_refl _) value hv).quiet qq1)),
      Nat.le_trans lq (Nat.le_trans qq1.size (assertEq_size h2 st1)),.inl fun k lk v hk => ?_⟩
    simp only [List.length_append,List.length_singleton] at lk
    have fk := (full k (by omega) v hk).quiet qq1
    exact fk.of_alone (AloneVal.assert fk.aloneVal h2 st1 (apart_iff.mpr fun w mv me => ce w me k (by omega) v hk mv)
      (pairwise_apart inv.apart hk hv (by omega)))
  subst u1
  obtain ⟨sel,hl,hz⟩ := final
  refine WEnds.bind (P := fun p _ t => Quiet t1 t ∧ FullFrom t1.parent.size t p.2)
    ⟨fun {p u t} run => ⟨switchedSumcheck_quiet _ _ _ _ run st1.size,
      switchedSumcheck_full run st1 g (sel := sel) (by simp [List.getLast?_map,hl]) hz
        (marked_bound.mpr (inv.claim.grow l1)) fun r m => ?_⟩⟩ ?_
  · obtain ⟨r',m',rfl⟩ := List.mem_map.mp m
    exact ⟨marked_bound.mpr ((rounds r' m').grow l1),fun _ h => by cases h⟩
  rintro ⟨tail,claim⟩ u2 t2 ⟨q2,hf⟩
  dsimp only
  have quiet {α : Type} {f : Build α} {q : Builder} (hq : Quietly f) (st : PinState q) :
      WEnds q u2 (liftM f) fun _ u t => u = u2 ∧ Quiet q t := (WEnds.below hq st fun _ _ _ _ => True.intro).imp
    fun _ _ _ ⟨e,q,_⟩ => ⟨e,q⟩
  have st2 := q2.state st1
  refine WEnds.bind (quiet (by unfold Universal.Whir.Ladder.select; repeat quiet_step) st2) fun _ u3 t3 ⟨e3,q3⟩ => ?_
  subst u3
  have q23 := q3
  refine WEnds.bind (quiet (by unfold Universal.Whir.Ladder.select; repeat quiet_step) (q23.state st2))
    fun _ u4 t4 ⟨e4,q4⟩ => ?_
  subst u4
  have q24 := q23.trans q4
  refine WEnds.bind (quiet (hbasis _) (q24.state st2)) fun _ u5 t5 ⟨e5,q5⟩ => ?_
  subst u5
  have q25 := q24.trans q5
  refine WEnds.bind (quiet (Quietly.fold _ _ fun _ _ => by repeat quiet_step) (q25.state st2))
    fun _ u6 t6 ⟨e6,q6⟩ => ?_
  subst u6
  have q26 := q25.trans q6
  refine WEnds.bind (quiet (Val.add_quiet _ _) (q26.state st2)) fun _ u7 t7 ⟨e7,q7⟩ => ?_
  subst u7
  have q27 := q26.trans q7
  refine WEnds.bind (quiet (multilinearEval_quiet _ _) (q27.state st2)) fun _ u8 t8 ⟨e8,q8⟩ => ?_
  subst u8
  have q28 := q27.trans q8
  refine WEnds.bind (quiet (Val.mul_quiet _ _) (q28.state st2)) fun _ u9 t9 ⟨e9,q9⟩ => ?_
  subst u9
  have q29 := q28.trans q9
  have st9 := q29.state st2
  exact WEnds.lift ⟨fun h => assertEq_full h ((z1.quiet st1 q2).quiet st2 q29) st9
    (.inr ((hf.quiet q29).full (Nat.lt_trans Nat.zero_lt_one st1.base)))⟩

/-- A hash unit of the pool performs no join. -/
theorem unit_quiet (p : Universal.Merkle.Pool) (node : Universal.Merkle.Node) : Quietly (p.unit node) := by
  unfold Universal.Merkle.Pool.unit
  refine Quietly.bind (Quietly.vector _ fun _ => Quietly.vector _ Word.free_quiet) fun _ => ?_
  repeat quiet_step

/-- The close of the pool of hash units keeps `ZeroPins`. Its steps before the shuffle perform no join, and each
assertion after it has a fresh record of plain words in classes apart from the later fresh records. -/
theorem close_zero {pool : Universal.Merkle.Pool} {sizes : Universal.Merkle.Sizes} {s t : Builder}
    {p : Universal.Merkle.Pool} (run : (pool.close sizes).run s = some (p,t)) (st : PinState s) (zero : ZeroPins s) :
    ZeroPins t := by
  refine ((?_ : Ends s (pool.close sizes) fun _ t => PinState t ∧ ZeroPins t).run run).2
  have qk {α β : Type} {f : Build α} {g : α → Build β} {q : Builder} (hf : Quietly f) (stq : PinState q)
      (zq : ZeroPins q) (k : ∀ x u, PinState u → ZeroPins u → Ends u (g x) fun _ t => PinState t ∧ ZeroPins t) :
      Ends q (f >>= g) fun _ t => PinState t ∧ ZeroPins t :=
    Ends.bind (P := fun _ u => PinState u ∧ ZeroPins u)
      (Ends.quiet hf stq.size fun _ _ h => ⟨h.state stq,zq.quiet stq h⟩)
      fun x u ⟨stu,zu⟩ => k x u stu zu
  unfold Universal.Merkle.Pool.close
  refine qk (Quietly.list _ Pool.hintOf_quiet) st zero fun _ q1 st1 z1 => ?_
  refine qk (Quietly.list _ Pool.hintOf_quiet) st1 z1 fun _ q2 st2 z2 => ?_
  refine qk (Quietly.option _) st2 z2 fun x q3 st3 z3 => ?_
  obtain ⟨units,frees,sinks⟩ := x
  dsimp only
  refine qk (Quietly.fold _ _ fun _ _ => unit_quiet _ _) st3 z3 fun p4 q4 st4 z4 => ?_
  refine qk (Quietly.fold _ _ fun _ _ => by repeat quiet_step) st4 z4 fun p5 q5 st5 z5 => ?_
  refine qk (Quietly.fold _ _ fun _ _ => by repeat quiet_step) st5 z5 fun p6 q6 st6 z6 => ?_
  refine qk (Quietly.list _ Pool.hintOf_quiet) st6 z6 fun _ q7 st7 z7 => ?_
  refine qk (Quietly.list _ Pool.hintOf_quiet) st7 z7 fun _ q8 st8 z8 => ?_
  refine qk (Quietly.option _) st8 z8 fun dest q9 st9 z9 => ?_
  refine Ends.bind ⟨fun h => shuffle_fresh h st9⟩ fun out q10 ⟨qq,hout,size,hal⟩ => ?_
  subst hout
  set n := q9.parent.size
  set N := p6.gives.toList.length
  refine Ends.bind (Ends.loop _ _ _ (fun pre _ q => PinState q ∧ ZeroPins q ∧
      Pool.Apart q (n + 6 * pre.length) (n + 6 * N) ∧ n + 6 * N ≤ q.parent.size)
    ⟨qq.state st9,z9.quiet st9 qq,(Pool.apart_alone hal).mono (by simp),size⟩ ?step) fun _ t h => Ends.pure ⟨h.1,h.2.1⟩
  intro pre x rest _ q hxs ⟨stq,zq,ap,le⟩
  obtain ⟨hk,hx1,hx2⟩ := Pool.slot_zip hxs
  obtain ⟨fresh,take⟩ := x
  simp only at hx1 hx2
  subst hx1
  dsimp only
  refine Ends.bind (P := fun _ q' => PinState q' ∧ ZeroPins q' ∧ Pool.Apart q' (n + 6 * pre.length + 3) (n + 6 * N) ∧
      n + 6 * N ≤ q'.parent.size) ⟨fun h => ⟨assertEq_safe h stq (.inl (Pool.apart_fresh ap (by omega) le)),
    ZeroPins.assertEq_plain h zq stq (.inl ⟨_,rfl,plainCells_of_apart ap (by omega) le⟩),
    Pool.assertEq_apart h stq ap le,Nat.le_trans le (assertEq_size h stq)⟩⟩ fun _ q1 ⟨st1,z1,a1,l1⟩ => ?_
  refine Ends.bind (P := fun _ q' => PinState q' ∧ ZeroPins q' ∧
      Pool.Apart q' (n + 6 * pre.length + 3 + 3) (n + 6 * N) ∧ n + 6 * N ≤ q'.parent.size)
    ⟨fun h => ⟨assertEq_safe h st1 (.inl (Pool.apart_fresh (lo := n + 6 * pre.length + 3) a1 (by omega) l1)),
    ZeroPins.assertEq_plain h z1 st1 (.inl ⟨_,rfl,plainCells_of_apart (lo := n + 6 * pre.length + 3) a1 (by omega) l1⟩),
    Pool.assertEq_apart (lo := n + 6 * pre.length + 3) h st1 a1 l1,Nat.le_trans l1 (assertEq_size h st1)⟩⟩
    fun _ q2 ⟨st2,z2,a2,l2⟩ => Ends.pure ⟨_,rfl,st2,z2,a2.mono (by simp; omega),l2⟩

/-- The universal WHIR verifier on the pool of hash units keeps `ZeroPins`, from the premises of
`Pins.verifyWhirU_pins`. -/
theorem verifyWhirU_zero {s : Builder} {tr : Transcript} {opening : Universal.Opening} (st : PinState s)
    (zero : ZeroPins s) (g : tr.sponge.ground = none) (hbasis : ∀ x, Quietly (opening.basis x))
    (target : Below s.parent.size opening.target)
    (levels : ∀ l ∈ opening.ladder.levels, Below s.parent.size l.active ∧ ∀ m ∈ l.queries, Below s.parent.size m)
    (rounds : ∀ r ∈ opening.ladder.rounds, Below s.parent.size r)
    (final : ∃ sel, opening.ladder.rounds.getLast? = some sel ∧ sel ≠ .constant 0)
    (slots : ∀ l ∈ opening.ladder.levels, l.last = .constant 1 →
      ∀ l' ∈ opening.ladder.levels, l'.last ≠ .constant 0 → l'.queries.length ≤ l.queries.length) :
    WEnds s tr (Universal.Whir.verifyWhir Universal.Merkle.openings opening) fun _ _ t => ZeroPins t := by
  unfold Universal.Whir.verifyWhir
  refine WEnds.bind WEnds.guard fun _ u t ⟨_,e1,e2⟩ => ?_
  subst u t
  dsimp only
  refine WEnds.bind (WEnds.foldl _ _ _ (fun _ (p : Universal.Whir.FoldState × Universal.Merkle.openings.Pool) u q =>
      FoldPins q p.1 ∧ u.sponge.ground = none ∧ s.parent.size ≤ q.parent.size ∧
      p.1.values.length ≤ (Universal.Whir.FoldState.new opening).values.length ∧ ZeroPins q ∧
      ValuesFull q p.1 ∧ ResidualAlone q p.1)
    ⟨FoldPins.new st target,g,Nat.le_refl _,Nat.le_refl _,zero,.inr fun v m => List.eq_of_mem_replicate m,
      fun x m => .inl (by rw [List.eq_of_mem_replicate m]; rfl)⟩ ?step) ?_
  case step =>
    rintro pre level rest ⟨state,pool⟩ u q hxs ⟨inv,gq,lq,len,zq,vq,rq⟩
    dsimp only
    have sel : ∀ l, opening.ladder.levels[level]? = some l → Below q.parent.size l.active ∧
        ∀ m ∈ l.queries, Below q.parent.size m := fun l hl => by
      have h := levels l (List.mem_of_getElem? hl)
      exact ⟨h.1.grow lq,fun m mm => (h.2 m mm).grow lq⟩
    have slots' : ∀ l, opening.ladder.levels[level]? = some l → l.last = .constant 1 →
        state.values.length ≤ l.queries.length := fun l hl one => by
      refine Nat.le_trans len ?_
      simp only [Universal.Whir.FoldState.new,List.length_replicate]
      cases hm : (List.map (·.queries.length)
          (opening.ladder.levels.filter (·.last ≠ .constant 0))).max? with
      | none => exact Nat.zero_le _
      | some x =>
      have mx := List.max?_mem hm
      simp only [Option.getD_some]
      obtain ⟨l',ml',rfl⟩ := List.mem_map.mp mx
      obtain ⟨ml',ne⟩ := List.mem_filter.mp ml'
      exact slots l (List.mem_of_getElem? hl) one l' ml' (by simpa using ne)
    exact (WEnds.and (levelU_frame poolOpeningsPins inv gq sel slots') (levelU_zero inv zq gq sel slots' vq rq)).imp
      fun r _ _ ⟨⟨fp,g',l',len'⟩,z',v',r'⟩ => ⟨fp,g',Nat.le_trans lq l',Nat.le_trans len' len,z',v',r'⟩
  rintro ⟨state,pool⟩ u q ⟨inv,gq,lq,len,zq,vq,rq⟩
  dsimp only
  refine WEnds.bind (WEnds.and (lastU_frame inv gq hbasis (fun r m => (rounds r m).grow lq) final)
    (lastU_zero inv zq gq hbasis (fun r m => (rounds r m).grow lq) final vq rq)) fun _ u1 q1 ⟨st1,z1⟩ => ?_
  refine WEnds.bind (WEnds.option _) fun d u2 q2 ⟨_,e2,e2'⟩ => ?_
  subst u2 q2
  exact WEnds.bind (WEnds.liftE ⟨fun h => close_zero h st1 z1⟩) fun _ _ _ ⟨_,z3⟩ => WEnds.pure z3

/-- The recording of WHIR after the front keeps `ZeroPins`, from the premises of `Pins.verifyWhirU_pins` at its call
in `recordedU_pins`. -/
theorem recordedOpeningU_zeroPins {f : FrontTraceU} {o : OpeningTraceU} (zero : ZeroPins f.builder)
    (st : PinState f.builder) (g : f.transcript.sponge.ground = none)
    (hbasis : ∀ x, Quietly (f.result.opening.basis x)) (target : Below f.builder.parent.size f.result.opening.target)
    (levels : ∀ l ∈ f.result.opening.ladder.levels, Below f.builder.parent.size l.active ∧
      ∀ m ∈ l.queries, Below f.builder.parent.size m)
    (rounds : ∀ r ∈ f.result.opening.ladder.rounds, Below f.builder.parent.size r)
    (final : ∃ sel, f.result.opening.ladder.rounds.getLast? = some sel ∧ sel ≠ .constant 0)
    (slots : ∀ l ∈ f.result.opening.ladder.levels, l.last = .constant 1 →
      ∀ l' ∈ f.result.opening.ladder.levels, l'.last ≠ .constant 0 → l'.queries.length ≤ l.queries.length)
    (opening : recordedOpeningU f o) : ZeroPins o.builder :=
  (verifyWhirU_zero st zero g hbasis target levels rounds final slots).run opening

end VerifierCircuit.Count
