module

public import VerifierCircuit.Proof.ComposePinsWhirULevelFrame
public import VerifierCircuit.Proof.ComposePinsWhirLevel
public import VerifierCircuit.Proof.ComposePinsUQuietPlace
import Batteries.Control.Lemmas

/-! # The pins of the universal WHIR verifier

The residual checks of `last` join each value with a value made from the residual, the coordinates and new words. The
value is alone or has no cells and offset zero, and it shares no word with the later values, so each check is safe
and keeps the later values alone. The final sumcheck ends with a new alone claim, so the terminal check is safe.
`verifyWhirU_pins` runs the levels, `last` and the close of the Merkle pool and keeps the pin separation.
-/

@[expose] public section

namespace VerifierCircuit.Proof.Pins

open LeanVM.Parameters Spec.VerifierCircuit VerifierCircuit.Proof.Pins.Whir
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

section
variable {s t : Builder} {tr : Transcript} {a b v : Val}

/-- A fold over pairs keeps `R` where each step does. -/
theorem foldPairs_from {R : Val → Prop} {f : Val → Val → Build Val} {s₀ : Builder}
    (hf : ∀ a b q, Quiet s₀ q → R a → R b → Ends q (f a b) fun v q' => Quiet q q' ∧ R v) :
    ∀ (xs : List Val) (q : Builder), Quiet s₀ q → (∀ x ∈ xs, R x) →
      Ends q (foldPairs f xs) fun ys q' => Quiet q q' ∧ ∀ y ∈ ys, R y
  | a :: b :: rest, q, hq, h => by
    rw [foldPairs]
    refine Ends.bind (hf a b q hq (h a (by simp)) (h b (by simp))) fun v q1 ⟨qq1,hv⟩ => ?_
    refine Ends.bind (foldPairs_from hf rest q1 (hq.trans qq1) fun x m => h x (by simp [m]))
      fun ys q2 ⟨qq2,hys⟩ => ?_
    refine Ends.pure ⟨qq1.trans qq2,fun y m => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact hv
    · exact hys y m
  | [], q, _, _ => by rw [foldPairs]; exact Ends.pure ⟨Quiet.refl _,by simp⟩
  | [_], q, _, _ => by rw [foldPairs]; exact Ends.fail

/-- `novelEval` performs no join, and its value has offset zero and words of `P` where its inputs have. -/
theorem novelEval_from {P : Word → Prop} {coefficients what : List Val} (st : PinState s) (g : Grows P s)
    (hc : ∀ c ∈ coefficients, c.offset = 0 ∧ Cells P c) (hw : ∀ w ∈ what, w.offset = 0 ∧ Cells P w) :
    Ends s (Whir.novelEval coefficients what) fun e t => Quiet s t ∧ e.offset = 0 ∧ Cells P e := by
  unfold Whir.novelEval
  suffices h : ∀ (ws : List Val), (∀ w ∈ ws, w.offset = 0 ∧ Cells P w) → ∀ xs q, Quiet s q →
      (∀ x ∈ xs, x.offset = 0 ∧ Cells P x) →
      Ends q (ws.foldlM (fun xs w => foldPairs (fun a b => do a.add (← w.mul b)) xs) xs)
        (fun ys q' => Quiet q q' ∧ ∀ y ∈ ys, y.offset = 0 ∧ Cells P y) by
    refine Ends.bind (h what hw coefficients s (Quiet.refl s) hc) fun ys q1 ⟨qq1,hys⟩ => ?_
    exact (Ends.option _).imp fun v q2 ⟨e,e'⟩ => ⟨e' ▸ qq1,hys v (List.mem_of_mem_head? e)⟩
  intro ws
  induction ws with
  | nil => exact fun _ xs q _ hx => Ends.pure ⟨Quiet.refl _,hx⟩
  | cons w ws ih =>
    intro hw xs q hq hx
    rw [List.foldlM_cons]
    have hw0 := hw w List.mem_cons_self
    refine Ends.bind (foldPairs_from (s₀ := s) (fun a b q' hq' ha hb => ?_) xs q hq hx) fun ys q1 ⟨qq1,hys⟩ => ?_
    · have st' := hq'.state st
      refine Ends.bind (P := fun m q2 => Quiet q' q2 ∧ m.offset = 0 ∧ Cells P m)
        ⟨fun h => ⟨Val.mul_quiet _ _ h st'.size,(mul_offset_zero w b (.inl hw0.1)).run h,
          (mul_from h st').cells (g.quiet hq') fun c m => ?_⟩⟩
        fun m q2 ⟨qq2,zm,cm⟩ => ⟨fun {v q3} h => ?_⟩
      · rcases List.mem_cons.mp m with rfl | m
        · exact hw0.2
        · rw [List.mem_singleton.mp m]; exact hb.2
      · have st2 := qq2.state st'
        obtain ⟨fv,zv,qv⟩ := add_from h st2
        refine ⟨qq2.trans qv,by rw [zv,ha.1,zm]; exact add_zero 0,fv.cells (g.quiet (hq'.trans qq2)) fun c m => ?_⟩
        rcases List.mem_cons.mp m with rfl | m
        · exact ha.2
        · rw [List.mem_singleton.mp m]; exact cm
    · exact (ih (fun w m => hw w (List.mem_cons_of_mem _ m)) ys q1 (hq.trans qq1) hys).imp
        fun _ _ ⟨qq2,h⟩ => ⟨qq1.trans qq2,h⟩

/-- An assertion keeps an alone value alone where the value shares no word with either side. -/
theorem AloneVal.assert (h : AloneVal s v) (run : (a.assertEq b).run s = some ((),t)) (st : PinState s)
    (ha : Front.Apart v a) (hb : Front.Apart v b) : AloneVal t v := by
  obtain ⟨x,hx,al⟩ := h
  have mem (i : Fin 3) : x[i] ∈ cellWords v := by simp [cellWords,hx]
  refine ⟨x,hx,fun i => (al i).imp_right fun ⟨a',d⟩ => ⟨assertEq_alone run st a' (fun y hy m => ?_)
    (fun y hy m => ?_),d⟩⟩
  · exact a'.ne_zero (apart_iff.mp ha _ (mem i) (by simpa [cellWords,hy] using m))
  · exact a'.ne_zero (apart_iff.mp hb _ (mem i) (by simpa [cellWords,hy] using m))

end

/-- `last` keeps the pin separation. The fold state has `FoldPins`, the transcript holds no challenge, the basis
performs no join, the selectors of the final rounds are allocated, and the selector of the last final round is not
the constant 0. -/
theorem lastU_frame {s : Builder} {tr : Transcript} {state : Universal.Whir.FoldState} {opening : Universal.Opening}
    (inv : FoldPins s state) (g : tr.sponge.ground = none) (hbasis : ∀ x, Quietly (opening.basis x))
    (rounds : ∀ r ∈ opening.ladder.rounds, Below s.parent.size r)
    (final : ∃ sel, opening.ladder.rounds.getLast? = some sel ∧ sel ≠ .constant 0) :
    WEnds s tr (state.last opening) fun _ _ t => PinState t := by
  unfold Universal.Whir.FoldState.last
  dsimp only
  refine WEnds.bind (WEnds.loop _ _ _ (fun pre _ u q => u = tr ∧ PinState q ∧ s.parent.size ≤ q.parent.size ∧
      ∀ k, pre.length ≤ k → ∀ v, state.values[k]? = some v → Lone q v)
    ⟨rfl,inv.state,Nat.le_refl _,fun k _ v h => (inv.values v (List.mem_of_getElem? h)).2⟩ ?step)
    fun _ u1 t1 ⟨e1,st1,l1,_⟩ => ?_
  case step =>
    rintro pre ⟨value,coords⟩ rest _ u q hxs ⟨rfl,stq,lq,lone⟩
    have hj : (state.values.zip state.normalized)[pre.length]? = some (value,coords) := by rw [hxs]; simp
    obtain ⟨hv,hc⟩ := List.getElem?_zip_eq_some.mp hj
    have g : Grows (fun w => ∀ k, pre.length < k → ∀ v, state.values[k]? = some v → w ∈ cellWords v → w = 0) q :=
      ⟨fun _ _ _ _ _ => rfl,fun w hw k lk v hk m => absurd (Lone.below (lone k (Nat.le_of_lt lk) v hk) stq w m)
        (Nat.not_lt_of_le hw)⟩
    have cP : ∀ x ∈ state.residual ++ state.normalized.flatten, x.offset = 0 ∧
        Cells (fun w => ∀ k, pre.length < k → ∀ v, state.values[k]? = some v → w ∈ cellWords v → w = 0) x :=
      fun x mx => ⟨(inv.others x mx).1,fun w mw k _ v hk m =>
        apart_iff.mp (inv.shared v (List.mem_of_getElem? hk) x mx) w m mw⟩
    dsimp only
    refine WEnds.bind (WEnds.liftE (novelEval_from stq g (fun c m => cP c (List.mem_append_left _ m))
      fun c m => cP c (List.mem_append_right _ (List.mem_flatten.mpr ⟨coords,List.mem_of_getElem? hc,m⟩))))
      fun e u1 q1 ⟨e1,qq1,ze,ce⟩ => ?_
    subst u1
    have st1 := qq1.state stq
    refine WEnds.bind (WEnds.liftE ⟨fun h => h⟩) fun _ u2 q2 ⟨e2,h2⟩ => ?_
    subst u2
    have safe : AssertSafe q1 e value := by
      rcases Lone.quiet (lone _ (Nat.le_refl _) value hv) qq1 with n | al
      · exact .inr (.inr (.inr ⟨.inr n,by rw [ze,(inv.values value (List.mem_of_getElem? hv)).1]; exact add_zero 0⟩))
      · exact .inr (.inl (al.fresh st1))
    refine WEnds.pure ⟨_,rfl,rfl,assertEq_safe h2 st1 safe,Nat.le_trans lq (Nat.le_trans qq1.size
      (assertEq_size h2 st1)),fun k lk v hk => ?_⟩
    simp only [List.length_append,List.length_singleton] at lk
    rcases Lone.quiet (lone k (by omega) v hk) qq1 with n | al
    · exact .inl n
    · exact .inr (AloneVal.assert al h2 st1 (apart_iff.mpr fun w mv me => ce w me k (by omega) v hk mv)
        (pairwise_apart inv.apart hk hv (by omega)))
  subst u1
  obtain ⟨sel,hl,hz⟩ := final
  refine WEnds.bind (P := fun p _ t => Quiet t1 t ∧ Front.GateOut t1.parent.size t p.2)
    ⟨fun {p u t} run => ⟨switchedSumcheck_quiet _ _ _ _ run st1.size,
      Front.switchedSumcheck_fresh run st1 g (sel := sel) (by simp [List.getLast?_map,hl]) hz
        (marked_bound.mpr (inv.claim.grow l1)) fun r m => ?_⟩⟩ ?_
  · obtain ⟨r',m',rfl⟩ := List.mem_map.mp m
    exact ⟨marked_bound.mpr ((rounds r' m').grow l1),fun _ h => by cases h⟩
  rintro ⟨tail,claim⟩ u2 t2 ⟨q2,go⟩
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
  exact WEnds.lift ⟨fun h => assertEq_safe h st9 (.inr (.inl ((go.alone.quiet q29).fresh st9)))⟩

/-- The largest entry of a list of numbers, or 0, is at most a bound of each entry. -/
private theorem max?_getD_le {xs : List Nat} {b : Nat} (h : ∀ x ∈ xs, x ≤ b) : xs.max?.getD 0 ≤ b := by
  cases hm : xs.max? with
  | none => exact Nat.zero_le _
  | some m => exact h m (List.max?_mem hm)

/-- The fold state at the start of WHIR has the pin facts where the target is allocated. -/
theorem FoldPins.new {s : Builder} {opening : Universal.Opening} (st : PinState s)
    (target : Below s.parent.size opening.target) : FoldPins s (Universal.Whir.FoldState.new opening) := by
  have zero {x : Val} (h : x = .constant 0) : x.offset = 0 ∧ Below s.parent.size x := by
    subst h; exact ⟨rfl,fun w m => by simp [cellWords,Val.constant] at m⟩
  have others : ∀ x ∈ (Universal.Whir.FoldState.new opening).residual ++
      (Universal.Whir.FoldState.new opening).normalized.flatten, x = .constant 0 := by
    intro x mx
    simp only [Universal.Whir.FoldState.new,List.mem_append,List.mem_flatten] at mx
    rcases mx with mx | ⟨l,ml,mx⟩
    · exact List.eq_of_mem_replicate mx
    · rw [List.eq_of_mem_replicate ml] at mx; exact List.eq_of_mem_replicate mx
  refine ⟨st,target,fun v m => ?_,List.pairwise_replicate.mpr (.inr (apart_none rfl)),fun x m => zero (others x m),
    fun v mv x _ => apart_none ?_⟩
  · rw [List.eq_of_mem_replicate m]; exact ⟨rfl,.inl rfl⟩
  · rw [List.eq_of_mem_replicate mv]; rfl

/-- The universal WHIR verifier keeps the pin separation. The Merkle openings have `OpeningsPins`, the transcript
holds no challenge, the basis performs no join, and the target and the selectors of the ladder that the fold rounds,
the query masks and the final sumcheck read are allocated. The selector of the last final round is not the constant 0,
and a level whose last selector is the constant 1 has the most query slots among the levels that can be last. -/
theorem verifyWhirU_pins {merkle : Universal.Whir.Openings} (hm : OpeningsPins merkle) {s : Builder}
    {tr : Transcript} {opening : Universal.Opening} (st : PinState s) (g : tr.sponge.ground = none)
    (hbasis : ∀ x, Quietly (opening.basis x)) (target : Below s.parent.size opening.target)
    (levels : ∀ l ∈ opening.ladder.levels, Below s.parent.size l.active ∧ ∀ m ∈ l.queries, Below s.parent.size m)
    (rounds : ∀ r ∈ opening.ladder.rounds, Below s.parent.size r)
    (final : ∃ sel, opening.ladder.rounds.getLast? = some sel ∧ sel ≠ .constant 0)
    (slots : ∀ l ∈ opening.ladder.levels, l.last = .constant 1 →
      ∀ l' ∈ opening.ladder.levels, l'.last ≠ .constant 0 → l'.queries.length ≤ l.queries.length) :
    WEnds s tr (Universal.Whir.verifyWhir merkle opening) fun _ _ t => PinState t := by
  unfold Universal.Whir.verifyWhir
  refine WEnds.bind WEnds.guard fun _ u t ⟨_,e1,e2⟩ => ?_
  subst u t
  dsimp only
  refine WEnds.bind (WEnds.foldl _ _ _ (fun _ (p : Universal.Whir.FoldState × merkle.Pool) u q => FoldPins q p.1 ∧
      u.sponge.ground = none ∧ s.parent.size ≤ q.parent.size ∧
      p.1.values.length ≤ (Universal.Whir.FoldState.new opening).values.length)
    ⟨FoldPins.new st target,g,Nat.le_refl _,Nat.le_refl _⟩ ?step) ?_
  case step =>
    rintro pre level rest ⟨state,pool⟩ u q _ ⟨inv,gq,lq,len⟩
    dsimp only
    refine (levelU_frame hm inv gq (fun l hl => ?_) (fun l hl one => ?_)).imp
      fun _ _ _ ⟨fp,g',l',len'⟩ => ⟨fp,g',Nat.le_trans lq l',Nat.le_trans len' len⟩
    · have h := levels l (List.mem_of_getElem? hl)
      exact ⟨h.1.grow lq,fun m mm => (h.2 m mm).grow lq⟩
    · refine Nat.le_trans len ?_
      simp only [Universal.Whir.FoldState.new,List.length_replicate]
      refine max?_getD_le fun x mx => ?_
      obtain ⟨l',ml',rfl⟩ := List.mem_map.mp mx
      obtain ⟨ml',ne⟩ := List.mem_filter.mp ml'
      exact slots l (List.mem_of_getElem? hl) one l' ml' (by simpa using ne)
  rintro ⟨state,pool⟩ u q ⟨inv,gq,lq,_⟩
  dsimp only
  refine WEnds.bind (lastU_frame inv gq hbasis (fun r m => (rounds r m).grow lq) final) fun _ u1 q1 st1 => ?_
  refine WEnds.bind (WEnds.option _) fun d u2 q2 ⟨_,e2,e2'⟩ => ?_
  subst u2 q2
  exact WEnds.bind (WEnds.liftE ⟨fun h => hm.close pool d h st1⟩) fun _ _ _ ⟨_,st3⟩ => WEnds.pure st3

end VerifierCircuit.Proof.Pins
