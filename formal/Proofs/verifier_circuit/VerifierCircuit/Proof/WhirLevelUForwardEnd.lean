module

public import VerifierCircuit.Proof.WhirLevelUForwardOpen
import VerifierCircuit.Proof.WhirLevelULadderReplay
import VerifierCircuit.Proof.WhirLevelUKeptLast
import VerifierCircuit.Proof.BusGkrUStock
import LeanPcs.Field
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.BusSidesUForwardFront

open LeanPCS

/-! # The part after the levels from an accepting stock run

After the levels, the residual checks, the final sumcheck and the terminal check replay the stock's last level after
its openings at the class `c` that the ladder reads, and keep the constant zero (`last_forwardU`). The final sumcheck
replays the stock sumcheck of the final variables of `c`, and its point reads as the stock point followed by zeros
(`switchedSumcheck_window`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.Keccak Spec.VerifierCircuit Spec.Verifier Spec.Verifier.Compile LeanPcs.Field
open LeanPCS.Spec.VerifierCircuit.Universal.Whir (Config Ladder Level FoldState)

-- Copied from `WhirForward` (`baseOf`, `assertEq_honest`, `forIn_honest`).

private theorem assertEq_honest {s : Builder} (hs : Allocated s) (hon : Honest s) {a b : Val} (ha : ValBound a s)
    (hb : ValBound b s) (right : ∀ w, Agrees w s → eval w a = eval w b) :
    ∃ d, (a.assertEq b).run s = some ((), d) ∧ Allocated d ∧ Honest d ∧ s.values.size ≤ d.values.size ∧
      ∀ w, Agrees w d → Agrees w s := by
  obtain ⟨d, re, law⟩ := assertEq_replay hs ha hb (right _ (fun _ _ => rfl))
  refine ⟨d, re, law.allocated, fun w hw => ?_, law.size, fun _ hw => law.checks.agrees hw⟩
  have prior := hon w (law.checks.agrees hw)
  have raw := law.raw_write w hw prior.1
  have base : Base w := base_reads law.allocated hw
  exact ⟨raw, (law.copies w base.fields.1 raw).mpr ⟨prior.2, right w (law.checks.agrees hw)⟩⟩

private theorem forIn_honest {α : Type} {s : Builder} (xs : List α) (body : α → PUnit → Build (ForInStep PUnit))
    (step : ∀ x ∈ xs, ∀ q, Allocated q → Honest q → s.values.size ≤ q.values.size → (∀ w, Agrees w q → Agrees w s) →
      ∃ q', (body x PUnit.unit).run q = some (.yield PUnit.unit, q') ∧ Allocated q' ∧ Honest q' ∧
        q.values.size ≤ q'.values.size ∧ ∀ w, Agrees w q' → Agrees w q) :
    ∀ {q : Builder}, Allocated q → Honest q → s.values.size ≤ q.values.size → (∀ w, Agrees w q → Agrees w s) →
      ∃ b, (forIn xs PUnit.unit body).run q = some (PUnit.unit, b) ∧ Allocated b ∧ Honest b ∧
        q.values.size ≤ b.values.size ∧ ∀ w, Agrees w b → Agrees w q := by
  induction xs with
  | nil => intro q hq hon _ _; exact ⟨q, rfl, hq, hon, le_rfl, fun _ => id⟩
  | cons x xs ih =>
    intro q hq hon sq aq
    obtain ⟨q₁, re, hq₁, hon₁, s₁, a₁⟩ := step x (by simp) q hq hon sq aq
    obtain ⟨b, rb, hb, honb, sb, ab⟩ := ih (fun y hy => step y (by simp [hy])) hq₁ hon₁ (sq.trans s₁)
      fun w hw => aq w (a₁ w hw)
    refine ⟨b, ?_, hb, honb, s₁.trans sb, fun w hw => a₁ w (ab w hw)⟩
    simp [List.forIn_cons, StateT.run_bind, re, rb]

-- Copied from `BusSidesUForwardFront` (`ForwardU.liftChecked`, `ForwardU.liftThen`).

/-- A replay of a walk that keeps the constant zero ends with the constant zero. -/
private theorem ForwardU.keepZero {α β : Type} {s : Builder} {t : Transcript} {f : Walk α} {p : VerifierProgram β}
    {B : α → Builder → Prop} {R : (Word → UInt64) → α → β → Prop} (h : ForwardU s t f p B R) (ports : ZeroWalk f)
    (zero : s.constants[(0 : UInt64)]? = some 0) :
    ForwardU s t f p (fun a b => B a b ∧ b.constants[(0 : UInt64)]? = some 0) R :=
  ⟨fun sync run =>
    let ⟨a, u, b, re, pre, sync', ha, hr⟩ := h.replay sync run
    ⟨a, u, b, re, pre, sync', ⟨ha, KeepsPorts.eq (inv := zeroCached) (ports _) re zero⟩, hr⟩⟩

/-- A replay whose bound is the constant zero alone. -/
private theorem ForwardU.zeroOnly {α β : Type} {s : Builder} {t : Transcript} {f : Walk α} {p : VerifierProgram β}
    {R : (Word → UInt64) → α → β → Prop}
    (h : ForwardU s t f p (fun _ b => True ∧ b.constants[(0 : UInt64)]? = some 0) R) :
    ForwardU s t f p (fun _ b => b.constants[(0 : UInt64)]? = some 0) R :=
  ⟨fun sync run =>
    let ⟨a, u, b, re, pre, sync', ⟨_, z⟩, hr⟩ := h.replay sync run
    ⟨a, u, b, re, pre, sync', z, hr⟩⟩

/-- The vector of the class among bounded candidates of a grid of configs records gates only. -/
private theorem Ladder.select_replay {s : Builder} (hs : Allocated s) {ladder : Ladder}
    (hst : OneHotBound ladder.stack s) (hra : OneHotBound ladder.rate s) (grid : LadderGrid ladder)
    {candidate : Config → List Val} (hc : ∀ c ∈ ladder.configs.flatten, ListBound (candidate c) s) :
    Replay s (ladder.select candidate) (fun p b => ListBound p b ∧ p.length = ladder.stack.high) := by
  unfold Ladder.select
  refine (Replay.mapM₂ _ hs (P := fun _ y t => ValBound y t) (fun h e => h.lift e) fun i _ t ht st =>
    Ladder.pick_replay ht (hst.grow st) (hra.grow st) grid fun c member => ?_).imp
    fun p _ _ _ h => ⟨fun y hy => (forall₂_mem h hy).choose_spec.2, by simpa using h.length_eq.symm⟩
  rw [List.getD_eq_getElem?_getD]
  cases e : (candidate c)[i]? with
  | none => exact constant_bound _ _
  | some x => exact valBound_grow (hc c member x (List.mem_of_getElem? e)) st

/-- A switched sumcheck whose first `m` round masks read one and whose other masks read zero replays the stock
sumcheck of `m` rounds. Its point reads as the stock point followed by zeros. -/
theorem switchedSumcheck_window {s : Builder} (t : Transcript) (empty : t.sponge.pending = []) {claim : Val} {x : E}
    (hc : ValBound claim s) (ec : NamedValue s eval claim x) {rounds : List Val} (bounds : ListBound rounds s)
    {m : Nat} (hm : m ≤ rounds.length) (masks : rounds.map (eval (hints s)) = ones rounds.length m) :
    ForwardU s t (Universal.switchedSumcheck claim 3 (rounds.map fun sel => (sel, none)))
      (Spec.Verifier.sumcheck x 3 (List.replicate m none)) (fun r b => ListBound r.1 b ∧ ValBound r.2 b)
      (fun w r y => r.1.map (eval w) = y.1 ++ List.replicate (rounds.length - m) 0 ∧ eval w r.2 = y.2 ∧
        y.1.length = m) := by
  have hbounds : ∀ r ∈ rounds.map fun sel => (sel, (none : Option Val)),
      ValBound r.1 s ∧ ∀ y ∈ r.2, ValBound y s := by
    intro r hr
    obtain ⟨sel, hsel, rfl⟩ := List.mem_map.mp hr
    exact ⟨bounds sel hsel, fun _ h => nomatch h⟩
  have bools : ∀ r ∈ rounds.map fun sel => (sel, (none : Option Val)),
      eval (hints s) r.1 = 0 ∨ eval (hints s) r.1 = 1 := by
    intro r hr
    obtain ⟨sel, hsel, rfl⟩ := List.mem_map.mp hr
    obtain ⟨j, -, hj⟩ := List.mem_map.mp (masks ▸ List.mem_map_of_mem hsel : eval (hints s) sel ∈ ones rounds.length m)
    dsimp only
    rw [← hj]
    split <;> simp
  constructor
  intro q q' y sync run
  have hlen : y.1.length = m := by simpa using stockSumcheck_length _ _ _ run
  have hfilter : ((List.replicate m (true, (none : Option E)) ++
      List.replicate (rounds.length - m) (false, none)).filter (fun r : Bool × Option E => r.1)).map
        (fun r : Bool × Option E => r.2) = List.replicate m none := by
    simp [List.filter_append]
  have hspread : spread ((List.replicate m (true, (none : Option E)) ++
      List.replicate (rounds.length - m) (false, none)).map (fun r : Bool × Option E => r.1)) y.1 =
      y.1 ++ List.replicate (rounds.length - m) 0 := by
    subst hlen
    simpa using spread_window 0 (rounds.length - y.1.length) y.1
  have spreadRun : stockRun (switchedStock x 3 (stockRounds (hints s) (rounds.map fun sel => (sel, none)))) q =
      some ((y.1 ++ List.replicate (rounds.length - m) 0, y.2), q') := by
    rw [stockRounds_ones masks hm, switchedStock_spread, hfilter, stockRun_bind, run, ← hspread]
    rfl
  obtain ⟨a, u, b, re, pre, sync', ha, hr⟩ :=
    (switchedSumcheck_forward t empty 3 hc ec _ hbounds bools).replay sync spreadRun
  refine ⟨a, u, b, re, pre, sync', ha, fun w hw => ?_⟩
  obtain ⟨hpoint, hclaim⟩ := Prod.mk.inj (hr w hw)
  exact ⟨hpoint, hclaim, hlen⟩

section

attribute [local instance] zeroCached

/-- After the levels, the residual checks, the final sumcheck and the terminal check replay the stock's last level
after its openings, at the class `c` that the ladder reads and the `last` that the state reads as. The recording keeps
the constant zero. -/
theorem last_forwardU {s : Builder} {t : Transcript} (clear : Clear t.sponge)
    (zero : s.constants[(0 : UInt64)]? = some 0) (opening : Universal.Opening) {top : Config}
    (htop : opening.ladder.top = some top) (shape : LadderShape opening.ladder) (cells : LadderCells opening.ladder s)
    (st : FoldState) (hb : FoldShapeBound top.logN opening.ladder.rounds.length (ladderSlots opening.ladder) st s)
    (hbasis : ∀ q pt, Allocated q → s.values.size ≤ q.values.size → ListBound pt q →
      pt.length = opening.ladder.stack.high → q.constants[(0 : UInt64)]? = some 0 →
      Replay q (opening.basis pt) (fun v b => ValBound v b ∧ b.constants[(0 : UInt64)]? = some 0))
    {c : Config} {G : List E → E} {last : LastRead} (positive : 0 < last.queries.length)
    (reads : ∀ w, Agrees w s → LadderReads w opening.ladder c ∧
      WeightReadsAtU w opening.ladder.stack.high c.logN opening.basis G ∧ LastMatchU w c st last ∧
      SlotCopies w st last.queries.length) :
    ForwardU s t (st.last opening) (stockLastTail c.logN c.folds[0]! (c.folds.length - 1) G last)
      (fun _ b => b.constants[(0 : UInt64)]? = some 0) (fun _ _ _ => True) := by
  obtain ⟨hstack, hrate, -, -, hrounds⟩ := cells
  have hhigh : top.logN = opening.ladder.stack.high := by
    obtain ⟨top', htop', -, hhigh, -⟩ := shape.top
    rw [htop] at htop'
    cases htop'
    exact hhigh
  have grid : LadderGrid opening.ladder := by
    obtain ⟨row, hrow, hc⟩ := Option.bind_eq_some_iff.mp htop
    have member : row ∈ opening.ladder.configs := List.mem_of_getLast? hrow
    refine ⟨shape.table.1, shape.table.2, ?_, ?_⟩
    · rw [← List.length_pos_iff, ← shape.table.1]
      exact List.length_pos_iff.mpr (List.ne_nil_of_mem member)
    · rw [← List.length_pos_iff, ← shape.table.2 row member]
      exact List.length_pos_iff.mpr fun h => by simp [h] at hc
  have atS := reads (hints s) fun _ _ => rfl
  obtain ⟨nonempty, hsum, hlogN, -, hmu⟩ := LadderReads.facts shape htop atS.1
  have halpha : last.state.alphas.length = c.folds.sum := by
    rw [atS.2.2.1.alphas, List.length_map, List.length_take, Nat.min_eq_left atS.2.2.1.length]
  have hf0 : c.folds[0]! < c.logN := by
    obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil nonempty
    have : c.folds[0]! ≤ c.folds.sum := by rw [hal]; simp
    omega
  -- Each query value reads as the residual at the coordinates of its slot.
  have slot : ∀ w, Agrees w s → ((last.queries.zip last.words).all fun x =>
      decide (foldRow (if c.folds.length - 1 = 0 then x.2.reverse.map ofK else extRow x.2) last.alphas =
        novelEval last.folded (subspaceAt (c.logN - c.folds.sum) (K.ofBits x.1)))) = true →
      ∀ x ∈ st.values.zip st.normalized, ∃ W : List K, x.2.map (eval w) = W.map ofK ∧
        novelEval (st.residual.map (eval w)) W = eval w x.1 := by
    intro w hw ok
    obtain ⟨-, -, hM, copies⟩ := reads w hw
    have real : ∀ j v cs, j < last.queries.length → st.values[j]? = some v → st.normalized[j]? = some cs →
        ∃ W : List K, cs.map (eval w) = W.map ofK ∧ novelEval (st.residual.map (eval w)) W = eval w v := by
      intro j v cs hj hv hcs
      have hjw : j < last.words.length := by rw [hM.words]; exact hj
      have hq : last.queries[j]? = some last.queries[j] := List.getElem?_eq_getElem hj
      have hrow : last.words[j]? = some last.words[j] := List.getElem?_eq_getElem hjw
      obtain ⟨v', cs', hv', hcs', hval, n, extra, hn, hcoords⟩ := hM.queries j _ _ hq hrow
      obtain rfl := Option.some.inj (hv'.symm.trans hv)
      obtain rfl := Option.some.inj (hcs'.symm.trans hcs)
      obtain ⟨k, hk⟩ := hM.residual
      have hall := of_decide_eq_true (List.all_eq_true.mp ok (last.queries[j], last.words[j])
        (List.mem_iff_getElem?.mpr ⟨j, List.getElem?_zip_eq_some.mpr ⟨hq, hrow⟩⟩))
      have hidx : (c.folds.length - 1 = 0) = (c.folds.length = 1) :=
        propext (by have := List.length_pos_iff.mpr nonempty; omega)
      refine ⟨_, hcoords, ?_⟩
      rw [hk, novelEval_pad hn _ _ k extra hM.folded, hval, ← hall]
      simp only [hidx]
    intro x hx
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨hv, hcs⟩ := List.getElem?_zip_eq_some.mp hj
    by_cases hlt : j < last.queries.length
    · exact real j _ _ hlt hv hcs
    · obtain ⟨v₀, cs₀, h₀, hc₀, hev, hec⟩ := copies j _ _ (by omega) hv hcs
      obtain ⟨W, hW, hval⟩ := real 0 v₀ cs₀ positive h₀ hc₀
      exact ⟨W, hec.trans hW, hval.trans hev.symm⟩
  unfold FoldState.last stockLastTail
  dsimp only
  rw [halpha]
  refine ForwardU.bindRun (B := fun _ b => True ∧ b.constants[(0 : UInt64)]? = some 0) (R := fun _ _ _ => True)
    ?loop fun _ u₁ b₁ _ run₁ pre₁ ⟨_, zero₁⟩ _ => ?_
  case loop =>
    have e := lift_forIn (st.values.zip st.normalized) PUnit.unit fun x (_ : PUnit) => (do
      let y ← Whir.novelEval st.residual x.2
      y.assertEq x.1
      pure (ForInStep.yield PUnit.unit) : Build (ForInStep PUnit))
    simp only [liftM_bind, liftM_pure] at e
    rw [← e]
    refine ((Forward.test _ _ fun hs hon ok => ?_).toU (KeepsUnits.lift _)).keepZero (transcript_lift
      (keepPorts_for _ _ fun _ _ => PortActions.bind (novelEval_ports _ _) fun _ =>
        PortActions.bind (keepPorts_assert _ _) fun _ => PortActions.pure _)) zero
    refine forIn_honest _ _ (fun x hx q hq honq sq aq => ?_) hs hon le_rfl fun _ => id
    obtain ⟨hmv, hmw⟩ := List.of_mem_zip hx
    obtain ⟨y, q₁, re₁, hq₁, e₁, hy₁⟩ := novelEval_replay hq st.residual x.2 (listBound_grow hb.residual.1 sq)
      (listBound_grow (hb.normalized.1 _ hmw).1 sq) (by rw [hb.residual.2, (hb.normalized.1 _ hmw).2])
    have hon₁ := e₁.honest honq
    have right (w : Word → UInt64) (hw : Agrees w q₁) : eval w y = eval w x.1 := by
      obtain ⟨W, hW, hval⟩ := slot w (aq w (e₁.agrees hw)) ok x hx
      have hlen : st.residual.length = 2 ^ W.length := by
        rw [hb.residual.2, ← List.length_map (f := ofK), ← hW, List.length_map, (hb.normalized.1 _ hmw).2]
      rw [((novelEval_readsAt w (baseOf hq₁ hw) st.residual x.2 W hW hlen).read re₁ (hon₁ w hw).1).2, hval]
    obtain ⟨d, re₂, hd, hond, sd, ad⟩ := assertEq_honest hq₁ hon₁ hy₁
      (valBound_grow (hb.values.1 _ hmv) (sq.trans e₁.size)) right
    refine ⟨d, ?_, hd, hond, e₁.size.trans sd, fun w hw => e₁.agrees (ad w hw)⟩
    simp [StateT.run_bind, re₁, re₂]
  -- The final sumcheck.
  have pending₁ : u₁.sponge.pending = [] := (SpongeRuns.forIn (P := fun p => p.pending = []) (fun _ _ =>
    (SpongeRuns.lift _ _).bind fun _ => (SpongeRuns.lift _ _).bind fun _ => SpongeRuns.pure _ _) _ _).run run₁
      clear.1
  have s₁ := pre₁.size
  have at₁ := (reads (hints b₁) (pre₁.agrees _ fun _ _ => rfl)).1
  refine ((switchedSumcheck_window u₁ pending₁ (valBound_grow hb.claim s₁)
    (fun w hw => (reads w (pre₁.agrees w hw)).2.2.1.claim.symm) (listBound_grow hrounds s₁) hmu
    at₁.rounds).keepZero (switchedSumcheckU_ports _ _ _) zero₁).bindRun ?_
  rintro ⟨tail, claim⟩ u₂ b₂ ⟨stail, sclaim⟩ - pre₂ ⟨⟨htail₂, hclaim₂⟩, zero₂⟩ hr₂
  dsimp only at hr₂ ⊢
  have s₂ := pre₂.size
  have ag₂ (w : Word → UInt64) (hw : Agrees w b₂) : Agrees w s := pre₁.agrees w (pre₂.agrees w hw)
  obtain ⟨htailEval, -, hstl⟩ := hr₂ _ fun _ _ => rfl
  have htl : tail.length = opening.ladder.rounds.length := by
    rw [← List.length_map (f := eval (hints b₂)), htailEval, List.length_append, List.length_replicate, hstl]
    omega
  -- The point of the class reads as the stock point.
  have hcandEval : ∀ w, Agrees w b₂ →
      (st.folds.take c.folds.sum ++ tail.take (c.logN - c.folds.sum)).map (eval w) = last.state.alphas ++ stail := by
    intro w hw
    rw [List.map_append, ← (reads w (ag₂ w hw)).2.2.1.alphas, List.map_take, (hr₂ w hw).1, ← hstl, List.take_left]
  have hcandLen : (st.folds.take c.folds.sum ++ tail.take (c.logN - c.folds.sum)).length = c.logN := by
    rw [← List.length_map (f := eval (hints b₂)), hcandEval _ fun _ _ => rfl, List.length_append, halpha, hstl]
    omega
  have hcand : ∀ c ∈ opening.ladder.configs.flatten,
      ListBound (st.folds.take c.folds.sum ++ tail.take (c.logN - c.folds.sum)) b₂ := by
    intro c _ x hx
    rcases List.mem_append.mp hx with h | h
    · exact valBound_grow (hb.folds x (List.mem_of_mem_take h)) (by omega)
    · exact htail₂ x (List.mem_of_mem_take h)
  refine ForwardU.liftThen _ ((ForwardU.liftChecked _ ()
    (fun h => Ladder.select_replay h (hstack.grow (by omega)) (hrate.grow (by omega)) grid hcand)
    (fun h => Ladder.select_checked h (hstack.grow (by omega)) (hrate.grow (by omega)) hcand)
    fun _ _ _ h => h).keepZero (transcript_lift (keepPorts_list _ fun _ => Whir.Ladder.pick_ports _ _)) zero₂)
    fun point u₃ b₃ pre₃ ⟨⟨hp₃, hpl₃⟩, zero₃⟩ hpoint => ?_
  have s₃ := pre₃.size
  refine ForwardU.liftThen _ ((ForwardU.liftChecked _ ()
    (fun h => Ladder.select_replay h (hstack.grow (by omega)) (hrate.grow (by omega)) grid
      (candidate := fun c => (st.folds.take c.folds.sum ++ tail.take (c.logN - c.folds.sum)).rotateLeft c.folds[0]!)
      fun c hc x hx => valBound_grow (hcand c hc x (mem_rotateLeft hx)) s₃)
    (fun h => Ladder.select_checked h (hstack.grow (by omega)) (hrate.grow (by omega))
      fun c hc x hx => valBound_grow (hcand c hc x (mem_rotateLeft hx)) s₃)
    fun _ _ _ h => h).keepZero (transcript_lift (keepPorts_list _ fun _ => Whir.Ladder.pick_ports _ _)) zero₃)
    fun rotated u₄ b₄ pre₄ ⟨⟨hq₄, hql₄⟩, zero₄⟩ hrotated => ?_
  have s₄ := pre₄.size
  have ag₃ (w : Word → UInt64) (hw : Agrees w b₃) : Agrees w b₂ := pre₃.agrees w hw
  have ag₄ (w : Word → UInt64) (hw : Agrees w b₄) : Agrees w b₃ := pre₄.agrees w hw
  -- The basis at the rotated point.
  refine ForwardU.liftThen (fun w v => eval w v = G ((last.state.alphas ++ stail).drop c.folds[0]! ++
      (last.state.alphas ++ stail).take c.folds[0]!))
    (ForwardU.lift _ () (fun h => hbasis b₄ rotated h (by omega) hq₄ hql₄ zero₄) fun w _ hw => ?_)
    fun basis u₅ b₅ pre₅ ⟨hbv₅, zero₅⟩ hbr => ?_
  · obtain ⟨hL, hG, -⟩ := reads w (ag₂ w (ag₃ w (ag₄ w hw)))
    obtain ⟨r, hr, hc⟩ := hL.rate
    have hR := hrotated w hw c.logN r c hL.stack hr hc
    rw [rotateLeft_of_lt (by rw [hcandLen]; exact hf0), List.map_append, List.map_drop, List.map_take,
      hcandEval w (ag₃ w (ag₄ w hw))] at hR
    exact hG _ _ (hR (by
      rw [List.length_append, List.length_drop, List.length_take, hcandLen, ← hhigh]; omega))
      (by rw [List.length_append, List.length_drop, List.length_take, List.length_append, halpha, hstl]; omega) hql₄
  have s₅ := pre₅.size
  have ag₅ (w : Word → UInt64) (hw : Agrees w b₅) : Agrees w b₄ := pre₅.agrees w hw
  -- The glued claims at the point of the class.
  refine ForwardU.liftThen (fun w v => eval w v = (last.state.glued.map fun g =>
      g.scalar * g.weightAt ((last.state.alphas ++ stail).drop g.foldStart)).sum)
    ((ForwardU.lift _ () (fun h => addEach_replay st.glued h (fun _ e => by cases e) fun g hg q hq sq => ?_)
      fun w _ hw => ?_).keepZero (transcript_lift (gluedSum_ports _ _)) zero₅)
    fun sm u₆ b₆ pre₆ ⟨hsm₆, zero₆⟩ hsr => ?_
  · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hb.glued g hg
    have sq' : s.values.size ≤ q.values.size := by omega
    exact atPoint_replay hq g _ (valBound_grow h₁ sq') (listBound_grow h₂ sq')
      (fun c hc => listBound_grow (h₃ c hc) sq') (listBound_grow h₄ sq')
      (listBound_grow hp₃ (by omega)) (by rw [List.length_drop, hpl₃, ← hhigh]; omega)
  · have w₃ := ag₄ w (ag₅ w hw)
    obtain ⟨hL, -, hM, -⟩ := reads w (ag₂ w (ag₃ w w₃))
    obtain ⟨r, hr, hc⟩ := hL.rate
    have hP := hpoint w w₃ c.logN r c hL.stack hr hc (by rw [hcandLen, ← hhigh]; exact hlogN)
    rw [hcandEval w (ag₃ w w₃)] at hP
    exact hM.glued point _ hP (by rw [List.length_append, halpha, hstl]; omega)
  have s₆ := pre₆.size
  refine ForwardU.liftThen (fun w v => eval w v = eval w basis + eval w sm)
    ((ForwardU.lift _ () (fun h => add_replay h basis sm (valBound_grow hbv₅ s₆) hsm₆)
      fun w base _ => Emits.reads (add_emits w base.oneExt basis sm)).keepZero
      (transcript_lift (keepPorts_add _ _)) zero₆)
    fun weight u₇ b₇ pre₇ ⟨hwt₇, zero₇⟩ hwr => ?_
  have s₇ := pre₇.size
  refine ForwardU.liftThen (fun w v => eval w v =
      Spec.Verifier.multilinearEval (st.residual.map (eval w)) (tail.map (eval w)))
    ((ForwardU.lift _ () (fun h => multilinearEval_replay h st.residual tail
      (listBound_grow hb.residual.1 (by omega)) (listBound_grow htail₂ (by omega)) (by rw [hb.residual.2, htl]))
      fun w base _ => multilinearEval_reads w base.oneExt base.zeroExt st.residual tail).keepZero
      (transcript_lift (mle_ports _ _)) zero₇)
    fun me u₈ b₈ pre₈ ⟨hme₈, zero₈⟩ hmr => ?_
  have s₈ := pre₈.size
  refine ForwardU.liftThen (fun w v => eval w v = eval w weight * eval w me)
    ((ForwardU.lift _ () (fun h => mul_replay h weight me (valBound_grow hwt₇ (by omega)) hme₈)
      fun w base _ => mul_reads w base.oneExt base.zeroExt weight me).keepZero
      (transcript_lift (keepPorts_mul _ _)) zero₈)
    fun pr u₉ b₉ pre₉ ⟨hpr₉, zero₉⟩ hprr => ?_
  have s₉ := pre₉.size
  refine ForwardU.zeroOnly (((assertEq_forward u₉ hpr₉ (valBound_grow hclaim₂ (by omega)) (fun w hw => ?_)
    fun w hw => (hr₂ w (pre₃.agrees w (pre₄.agrees w (pre₅.agrees w (pre₆.agrees w (pre₇.agrees w
      (pre₈.agrees w (pre₉.agrees w hw)))))))).2.1).toU (KeepsUnits.lift _)).keepZero
    (transcript_lift (keepPorts_assert _ _)) zero₉)
  -- The terminal claim.
  have a₈ := pre₉.agrees w hw
  have a₇ := pre₈.agrees w a₈
  have a₆ := pre₇.agrees w a₇
  have a₅ := pre₆.agrees w a₆
  have a₂ := ag₃ w (ag₄ w (ag₅ w a₅))
  obtain ⟨-, -, hM, -⟩ := reads w (ag₂ w a₂)
  obtain ⟨k, hk⟩ := hM.residual
  have hfold : ∀ (l : List GluedClaim) (a : E), l.foldl (fun acc g => acc + g.scalar *
      g.weightAt ((last.state.alphas ++ stail).drop g.foldStart)) a =
      a + (l.map fun g => g.scalar * g.weightAt ((last.state.alphas ++ stail).drop g.foldStart)).sum := by
    intro l
    induction l with
    | nil => intro; simp
    | cons g l ih => intro a; simp [ih, add_assoc]
  have hk' : k = 2 ^ (stail.length + (opening.ladder.rounds.length - (c.logN - c.folds.sum))) -
      2 ^ stail.length := by
    have := congrArg List.length hk
    rw [List.length_map, hb.residual.2, List.length_append, hM.folded, List.length_replicate] at this
    rw [hstl, Nat.add_sub_cancel' hmu]
    omega
  rw [hprr w hw, hwr w a₇, hmr w a₈, hbr w a₅, hsr w a₆, hk, (hr₂ w a₂).1, hk',
    multilinearEval_append_zeros _ _ _ (by rw [hM.folded, hstl]), hfold]

end

end VerifierCircuit.Proof
