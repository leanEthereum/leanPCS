module

public import VerifierCircuit.Proof.BusGkrUStock
public import VerifierCircuit.Proof.BusGkrUWalk
public import VerifierCircuit.Proof.BusGkrUSlots
public import LeanPCS.Spec.VerifierCircuit.Universal.Bus
import Mathlib.Algebra.CharP.Two

open LeanPCS

/-! # The bus GKR of a range at each satisfying assignment

A circuit state of the GKR is read cell by cell, and its stock program is the stock GKR in the form of
`BusGkrUStock`. The children of a step and a layer read as their stock programs from each transcript
(`children_checked`, `layer_at`), so a switched slot reads as a layer where its selector reads one and appends two zeros
where it reads zero (`slots_at`). The whole GKR reads as the stock GKR at the bus depth of the class, its point
continued by zeros to the largest depth of the range (`verifyGkrGrandProductsU_at`). -/

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit Spec.Verifier.Compile
open LeanPCS.Spec.VerifierCircuit.Universal (GkrSlots switchedSumcheck)

theorem CheckedAtU.imp {α β : Type} {w : Word → UInt64} {s : Builder} {t : Transcript} {f : Walk α}
    {p : VerifierProgram β} {v : α → β} {B C : α → Builder → Prop} {pre pre' : Prop} {post post' : α → Prop}
    (h : CheckedAtU w s t f p v B pre post) (hb : ∀ a b, B a b → C a b) (hpre : pre' → pre)
    (hpost : ∀ a, pre' → post a → post' a) : CheckedAtU w s t f p v C pre' post' := by
  constructor
  intro a u b run
  obtain ⟨hb', sb, hu, ha, law⟩ := h.check run
  exact ⟨hb', sb, hu, hb a b ha, fun sat => (law sat).imp_right fun go ok =>
    (go (hpre ok)).imp_left (hpost a ok)⟩

/-- A stock program that runs as `p` from each state. -/
theorem CheckedAtU.stock {α β : Type} {w : Word → UInt64} {s : Builder} {t : Transcript} {f : Walk α}
    {p q : VerifierProgram β} {v : α → β} {B : α → Builder → Prop} {pre : Prop} {post : α → Prop}
    (h : CheckedAtU w s t f p v B pre post) (same : StockEq p q) : CheckedAtU w s t f q v B pre post := by
  constructor
  intro a u b run
  obtain ⟨hb, sb, hu, ha, law⟩ := h.check run
  refine ⟨hb, sb, hu, ha, fun sat => (law sat).imp_right fun go ok => ?_⟩
  obtain ⟨hp, cells, units, scalars, front, us, inside, stock⟩ := go ok
  exact ⟨hp, cells, units, scalars, front, us, inside, fun rest roots log => (same _).symm.trans (stock rest roots log)⟩

/-- A value that agrees on each bounded output. -/
theorem CheckedAtU.value {α β : Type} {w : Word → UInt64} {s : Builder} {t : Transcript} {f : Walk α}
    {p : VerifierProgram β} {v v' : α → β} {B : α → Builder → Prop} {pre : Prop} {post : α → Prop}
    (h : CheckedAtU w s t f p v B pre post) (same : ∀ a b, B a b → v a = v' a) :
    CheckedAtU w s t f p v' B pre post := by
  constructor
  intro a u b run
  obtain ⟨hb, sb, hu, ha, law⟩ := h.check run
  exact ⟨hb, sb, hu, ha, fun sat => (law sat).imp_right fun go ok => same a b ha ▸ go ok⟩

/-- A stock program that runs `q` and applies `g`, read back by a left inverse `h` of `g`. -/
theorem CheckedAtU.unmap {α β γ : Type} {w : Word → UInt64} {s : Builder} {t : Transcript} {f : Walk α}
    {q : VerifierProgram β} {g : β → γ} {h : γ → β} {v : α → γ} {B : α → Builder → Prop} {pre : Prop}
    {post : α → Prop} (hf : CheckedAtU w s t f (g <$> q) v B pre post) (left : ∀ x, h (g x) = x) :
    CheckedAtU w s t f q (fun a => h (v a)) B pre (fun a => post a ∧ g (h (v a)) = v a) := by
  constructor
  intro a u b run
  obtain ⟨hb, sb, hu, ha, law⟩ := hf.check run
  refine ⟨hb, sb, hu, ha, fun sat => (law sat).imp_right fun go ok => ?_⟩
  obtain ⟨hp, cells, units, scalars, front, us, inside, stock⟩ := go ok
  have back (rest : Bytes) (roots : Roots) (log : Read) :
      stockRun q (stockState w t (frontBytes w (activeWords w units t.front.size cells) ++ rest) roots log) =
        some (h (v a), stockState w u rest roots {log with scalars := log.scalars ++ scalars}) ∧
      g (h (v a)) = v a := by
    have run := stock rest roots log
    obtain ⟨x, σ, hx, e⟩ := stockRun_bind_some (k := fun x => Pure.pure (g x)) run
    change some (g x, σ) = some _ at e
    obtain ⟨hg, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    rw [← hg, left]
    exact ⟨hx, rfl⟩
  exact ⟨⟨hp, (back [] [] {}).2⟩, cells, units, scalars, front, us, inside, fun rest roots log =>
    (back rest roots log).1⟩

/-- A stock program that runs as `p` from each state where the precondition holds. -/
theorem CheckedAtU.stockIf {α β : Type} {w : Word → UInt64} {s : Builder} {t : Transcript} {f : Walk α}
    {p q : VerifierProgram β} {v : α → β} {B : α → Builder → Prop} {pre : Prop} {post : α → Prop}
    (h : CheckedAtU w s t f p v B pre post) (same : pre → StockEq p q) : CheckedAtU w s t f q v B pre post := by
  constructor
  intro a u b run
  obtain ⟨hb, sb, hu, ha, law⟩ := h.check run
  refine ⟨hb, sb, hu, ha, fun sat => (law sat).imp_right fun go ok => ?_⟩
  obtain ⟨hp, cells, units, scalars, front, us, inside, stock⟩ := go ok
  exact ⟨hp, cells, units, scalars, front, us, inside, fun rest roots log =>
    (same ok _).symm.trans (stock rest roots log)⟩

/-- A stock program that reads nothing returns the value that the walk reads as. -/
theorem CheckedAtU.pureValue {α β : Type} {w : Word → UInt64} {s : Builder} {t : Transcript} {f : Walk α}
    {x : β} {v : α → β} {B : α → Builder → Prop} {pre : Prop} {post : α → Prop}
    (hf : CheckedAtU w s t f (Pure.pure x) v B pre post) :
    CheckedAtU w s t f (Pure.pure x) v B pre (fun a => post a ∧ v a = x) := by
  constructor
  intro a u b run
  obtain ⟨hb, sb, hu, ha, law⟩ := hf.check run
  refine ⟨hb, sb, hu, ha, fun sat => (law sat).imp_right fun go ok => ?_⟩
  obtain ⟨hp, run⟩ := go ok
  have value : v a = x := by
    obtain ⟨cells, units, scalars, front, us, inside, reads⟩ := run
    have e := reads [] [] {}
    change some (x, _) = some (v a, _) at e
    exact (Prod.mk.inj (Option.some.inj e)).1.symm
  exact ⟨⟨hp, value⟩, run⟩

/-- The bound of each output joins the postcondition. -/
theorem CheckedAtU.boundPost {α β : Type} {w : Word → UInt64} {s : Builder} {t : Transcript} {f : Walk α}
    {p : VerifierProgram β} {v : α → β} {B : α → Builder → Prop} {pre : Prop} {post : α → Prop}
    (h : CheckedAtU w s t f p v B pre post) : CheckedAtU w s t f p v B pre (fun a => post a ∧ ∃ b, B a b) := by
  constructor
  intro a u b run
  obtain ⟨hb, sb, hu, ha, law⟩ := h.check run
  exact ⟨hb, sb, hu, ha, fun sat => (law sat).imp_right fun go ok => (go ok).imp_left fun hp => ⟨hp, b, ha⟩⟩

/-- A result that each run returns joins the bound. -/
theorem CheckedAtU.withResult {α β : Type} {w : Word → UInt64} {s : Builder} {t : Transcript} {f : Walk α}
    {p : VerifierProgram β} {v : α → β} {B : α → Builder → Prop} {Q : α → Prop} {pre : Prop} {post : α → Prop}
    (h : CheckedAtU w s t f p v B pre post) (q : WalkReturns f Q) :
    CheckedAtU w s t f p v (fun a b => B a b ∧ Q a) pre post := by
  constructor
  intro a u b run
  obtain ⟨hb, sb, hu, ha, law⟩ := h.check run
  exact ⟨hb, sb, hu, ⟨ha, q.run run⟩, law⟩

theorem cells_mux (n m : Nat) : MuxChecked (List Val × List Val) (GkrStateBound n m) readGkrState :=
  MuxChecked.prod (MuxChecked.list MuxChecked.val n) (MuxChecked.list MuxChecked.val m)

private theorem tree_checked {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (value : Val)
    (n : Nat) : CheckedWalk s t (paddedTree value n) (fun _ => VerifierProgram.readScalars n)
      (fun w => List.map (eval w)) (fun xs b => ListBound xs b ∧ xs.length = n) :=
  CheckedWalk.ofStage (paddedTree_stage hs ht value n) fun w h => paddedTree_stock w h value n

/-- The children of a step read as the stock children from each transcript. -/
theorem children_checked {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) {values : List Val}
    (hv : values.length = 3) {claim combiner : Val} (hc : ValBound claim s) (hr : ValBound combiner s)
    {step : Nat} (two : step ≤ 2) :
    CheckedWalk s t (Universal.children values claim combiner step)
      (fun w => childrenStock step (eval w claim) (eval w combiner)) readGkrState (GkrStateBound 3 2) := by
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, values = [a, b, c] := by
    match values, hv with | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
  rw [children_trees]
  unfold childrenStock
  apply (tree_checked hs ht a (2 ^ step)).bind
  intro x u₁ b₁ hb₁ s₁ hu₁ hx
  apply (tree_checked hb₁ hu₁ b (2 ^ step)).bind
  intro y u₂ b₂ hb₂ s₂ hu₂ hy
  apply (tree_checked hb₂ hu₂ c (2 ^ step)).bind
  intro z u₃ b₃ hb₃ s₃ hu₃ hz
  have rows (row : List Val) (mem : row ∈ [x, y, z]) : ListBound row b₃ ∧ row.length = 2 ^ step := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact ⟨listBound_grow hx.1 (s₂.trans s₃), hx.2⟩
    · exact ⟨listBound_grow hy.1 s₃, hy.2⟩
    · exact hz
  let after := fun (w : Word → UInt64) (p : E) => do
    VerifierProgram.require (eval w claim = p)
    let y' ← VerifierProgram.sampleChallenges step
    return ([x, y, z].map (fun (row : List Val) => Spec.Verifier.multilinearEval (row.map (eval w)) y'),
      y' ++ List.replicate (2 - step) (0 : E))
  simp only [List.map_cons, List.map_nil]
  apply CheckedWalk.letValue (fun w ps => after w (Spec.Verifier.polyEval ps (eval w combiner)))
    (CheckedWalk.liftValue hu₃ (Replay.listMap [x, y, z] hb₃ (fun h e => h.lift e) fun row mem _ hq sq =>
        product_replay hq row (listBound_grow (rows row mem).1 sq))
      fun w base => Reads.mapList _ _ (product_reads w base) [x, y, z])
  intro ps u₄ b₄ hb₄ s₄ hu₄ hps
  have size := s₁.trans (s₂.trans (s₃.trans s₄))
  apply CheckedWalk.letValue after (CheckedWalk.liftValue hu₄ (polyEval_replay hb₄ ps hps combiner
    (valBound_grow hr size)) fun w base => polyEval_reads w base ps combiner)
  intro p u₅ b₅ hb₅ s₅ hu₅ hp
  apply (assertEq_stock hb₅ hu₅ claim p (valBound_grow hc (size.trans s₅)) hp).bind
  intro _ u₆ b₆ hb₆ s₆ hu₆ _
  apply (CheckedWalk.ofStage (Stage.mapList_length (List.range step) hb₆ hu₆ fun _ _ _ _ hb _ hu =>
    sample_stage hb hu.1) fun w base => samples_stock w base step).bind
  intro y' u₇ b₇ hb₇ s₇ hu₇ ⟨hy', len'⟩
  rw [List.length_range] at len'
  have later := s₄.trans (s₅.trans (s₆.trans s₇))
  have evals : Replay b₇ ([x, y, z].mapM (multilinearEval · y')) (fun vs c => (∀ v ∈ vs, ValBound v c) ∧
      vs.length = 3) := by
    have one (row : List Val) (mem : row ∈ [x, y, z]) (c : Builder) (hc : Allocated c)
        (sc : b₇.values.size ≤ c.values.size) : Replay c (multilinearEval row y') ValBound :=
      multilinearEval_replay hc row y' (listBound_grow (rows row mem).1 (later.trans sc)) (listBound_grow hy' sc)
        (by rw [(rows row mem).2, len'])
    simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
    refine (one x (by simp) b₇ hb₇ le_rfl).bind fun p c hc ec hp => (one y (by simp) c hc ec.size).bind
      fun q d hd ed hq => (one z (by simp) d hd (ec.size.trans ed.size)).bind fun r e he ee hr =>
        Replay.pure he ⟨?_, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨(hp.lift ed).lift ee, hq.lift ee, hr⟩
  refine CheckedWalk.letValue (fun w vs => pure (vs, y'.map (eval w) ++ List.replicate (2 - step) 0))
    (CheckedWalk.liftValue hu₇ evals fun w base =>
      Reads.mapList _ _ (fun row => multilinearEval_reads w base.oneExt base.zeroExt row y') [x, y, z])
    fun vs u₈ b₈ hb₈ s₈ hu₈ hvs => ?_
  refine CheckedWalk.ret hb₈ hu₈ (fun w => ?_) ⟨⟨hvs.2, hvs.1⟩, by simp [len']; omega, fun v mem => ?_⟩
  · simp
  · rcases List.mem_append.mp mem with mem | mem
    · exact valBound_grow (hy' v mem) s₈
    · obtain rfl := List.eq_of_mem_replicate mem
      exact constant_bound 0 b₈

/-- A layer below the root reads as its stock program from each transcript, that is the sumcheck over the coordinates of
the point, the last where `even` reads one, then the children of two levels. -/
theorem layer_at {w : Word → UInt64} (base : BaseWords w) {s : Builder} {t : Transcript} (hs : Allocated s)
    (ht : Ready t s) {even : Val} (he : ValBound even s) {values point : List Val}
    (hv : values.length = 3 ∧ ∀ x ∈ values, ValBound x s) (hp : ∀ x ∈ point, ValBound x s) (nonempty : point ≠ []) :
    CheckedAtU w s t (Universal.layer even values point)
      (layerStock (decide (eval w even = 1)) (values.map (eval w)) (point.map (eval w))) (readGkrState w)
      (GkrStateBound 3 (point.length + 2)) (eval w even = 0 ∨ eval w even = 1) (fun _ => True) := by
  obtain ⟨init, last, rfl⟩ : ∃ init last, point = init ++ [last] :=
    ⟨point.dropLast, point.getLast nonempty, (List.dropLast_append_getLast nonempty).symm⟩
  have rounds : stockRounds w (init.map (fun p => (Val.constant 1, some p)) ++ [(even, some last)]) =
      layerRounds (decide (eval w even = 1)) (init.map (eval w)) (eval w last) := by
    simp [stockRounds, layerRounds]
  simp only [Universal.layer, layerStock, List.getLast?_append, List.getLast?_singleton, Option.some_or,
    List.map_append, List.map_cons, List.map_nil, List.dropLast_append_of_ne_nil, List.dropLast_singleton,
    List.append_nil, ne_eq, List.cons_ne_nil, not_false_eq_true]
  rw [← rounds]
  refine ((CheckedWalk.ofStage (sample_stage hs ht.1) fun w base => sample_stock w base.zero base.one).atU
    KeepsUnits.sample w base _).plainBind fun combiner u₁ b₁ hb₁ s₁ hu₁ hcomb => ?_
  refine CheckedAtU.letValue (fun c => switchedStock c 5 (stockRounds w (init.map (fun p => (Val.constant 1, some p)) ++
      [(even, some last)])) >>= fun x => childrenStock 2 x.2 (eval w combiner) >>= fun y => pure (y.1, y.2 ++ x.1))
    ((CheckedWalk.liftValue hu₁ (polyEval_replay hb₁ values
      (fun x mem => valBound_grow (hv.2 x mem) s₁) combiner hcomb) fun w base =>
    polyEval_reads w base values combiner).atU (KeepsUnits.lift _) w base _) fun claim u₂ b₂ hb₂ s₂ hu₂ hclaim => ?_
  have bounds : ∀ r ∈ init.map (fun p => (Val.constant 1, some p)) ++ [(even, some last)],
      ValBound r.1 b₂ ∧ ∀ x ∈ r.2, ValBound x b₂ := by
    intro r mem
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at mem
    rcases mem with ⟨p, mem, rfl⟩ | rfl
    · exact ⟨constant_bound 1 b₂, fun x hx => by cases hx; exact valBound_grow (hp p (by simp [mem])) (s₁.trans s₂)⟩
    · exact ⟨valBound_grow he (s₁.trans s₂), fun x hx =>
      by cases hx; exact valBound_grow (hp _ (by simp)) (s₁.trans s₂)⟩
  refine (((switchedSumcheck_at hb₂ hu₂ base claim hclaim 5 _ bounds).withResult
      ⟨fun run => switchedSumcheck_length _ _ _ run⟩).weaken fun ok r mem => ?_).plainBind
    fun ⟨x, claim'⟩ u₃ b₃ hb₃ s₃ hu₃ ⟨⟨hx, hcl⟩, lenx⟩ => ?_
  · simp only [List.mem_append, List.mem_map, List.mem_singleton] at mem
    rcases mem with ⟨p, -, rfl⟩ | rfl
    · simp
    · exact ok
  refine ((children_checked hb₃ hu₃ hv.1 hcl (valBound_grow hcomb (s₂.trans s₃)) (le_refl 2)).atU
    (KeepsUnits.children _ _ _ _) w base _).plainBind fun ⟨vs, y⟩ u₄ b₄ hb₄ s₄ hu₄ ⟨⟨hvsl, hvs⟩, hyl, hy⟩ => ?_
  refine CheckedAtU.pure hb₄ hu₄ ⟨⟨hvsl, hvs⟩, ?_, fun z mem => ?_⟩ fun _ => ⟨trivial, by simp [readGkrState]⟩
  · dsimp only at lenx
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil, hyl, lenx]
    omega
  · rcases List.mem_append.mp mem with mem | mem
    · exact hy z mem
    · exact valBound_grow (hx z mem) s₄

/-- A switched slot reads as a layer where its selector reads one and appends two zeros where it reads zero. -/
theorem slot_at {w : Word → UInt64} (base : BaseWords w) {s : Builder} {t : Transcript} (hs : Allocated s)
    (ht : Ready t s) {even active : Val} (he : ValBound even s) (ha : ValBound active s) {p : List Val × List Val}
    (hp : GkrStateBound 3 p.2.length p s) (nonempty : p.2 ≠ []) :
    CheckedAtU w s t (Transcript.switched active (p.1, p.2 ++ [.constant 0, .constant 0])
        (Universal.layer even p.1 p.2))
      (if decide (eval w active = 1) then layerStock (decide (eval w even = 1))
        (readGkrState w p).1 (readGkrState w p).2
        else pure ((readGkrState w p).1, (readGkrState w p).2 ++ [0, 0]))
      (readGkrState w) (GkrStateBound 3 (p.2.length + 2))
      ((eval w even = 0 ∨ eval w even = 1) ∧ (eval w active = 0 ∨ eval w active = 1)) (fun _ => True) := by
  have keep : GkrStateBound 3 (p.2.length + 2) (p.1, p.2 ++ [.constant 0, .constant 0]) s :=
    ⟨hp.1, by simp, fun x mem => (List.mem_append.mp mem).elim (hp.2.2 x) fun mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> exact constant_bound 0 s⟩
  have step := switched_at (cells_mux 3 (p.2.length + 2)) base hs ht ha keep (post := fun _ => True)
    (layer_at base hs ht he hp.1 hp.2.2 nonempty)
    (layer_at base hs (t := { t with cursor := { proof := [] }, reads := false }) ht he hp.1 hp.2.2 nonempty)
  refine (step.imp (fun _ _ h => h) id fun _ _ _ => trivial).stock (StockEq.of_eq ?_)
  by_cases one : eval w active = 1 <;> simp [one, readGkrState]

/-- The slots after the root read as the stock slots at the readings of their selectors. -/
theorem slots_at {w : Word → UInt64} (base : BaseWords w) {even : Val} :
    ∀ (actives : List Val) {s : Builder} {t : Transcript}, Allocated s → Ready t s → ValBound even s →
      (∀ a ∈ actives, ValBound a s) → ∀ {p : List Val × List Val}, GkrStateBound 3 p.2.length p s → p.2 ≠ [] →
    CheckedAtU w s t (slotsWalk even actives p)
      (slotsStock (decide (eval w even = 1)) (actives.map fun a => decide (eval w a = 1)) (readGkrState w p))
      (readGkrState w) (GkrStateBound 3 (p.2.length + 2 * actives.length))
      ((eval w even = 0 ∨ eval w even = 1) ∧ ∀ a ∈ actives, eval w a = 0 ∨ eval w a = 1) (fun _ => True)
  | [], _, _, hs, ht, _, _, _, hp, _ => CheckedAtU.pure hs ht (by simpa using hp) fun _ => ⟨trivial, rfl⟩
  | a :: as, s, t, hs, ht, he, ha, p, hp, nonempty => by
    simp only [slotsWalk, List.foldlM_cons, List.map_cons]
    rw [slotsStock]
    have head := (slot_at base hs ht he (ha a (by simp)) hp nonempty).imp (fun _ _ h => h)
      (fun (ok : (eval w even = 0 ∨ eval w even = 1) ∧ ∀ x ∈ a :: as, eval w x = 0 ∨ eval w x = 1) =>
        ⟨ok.1, ok.2 a (by simp)⟩) fun _ _ _ => trivial
    refine (head.plainBind (k := fun next => slotsStock (decide (eval w even = 1))
      (as.map fun a => decide (eval w a = 1)) next) fun p' u b hb sb hu hp' => ?_).stock
        (StockEq.of_eq (by split <;> rfl))
    have len := hp'.2.1
    have rest := slots_at base as hb hu (valBound_grow he sb) (fun x mem => valBound_grow (ha x (by simp [mem])) sb)
      (p := p') ⟨hp'.1, rfl, hp'.2.2⟩ (by rw [← List.length_pos_iff, len]; omega)
    exact rest.imp (fun _ _ h => ⟨h.1, by rw [h.2.1, len]; simp; omega, h.2.2⟩)
      (fun ⟨ev, all⟩ => ⟨ev, fun x mem => all x (by simp [mem])⟩) fun _ _ _ => trivial

/-- The root layer reads as the stock step of one level at an odd depth and of two at an even depth. -/
theorem root_at {w : Word → UInt64} (base : BaseWords w) {s : Builder} {t : Transcript} (hs : Allocated s)
    (ht : Ready t s) {even : Val} (he : ValBound even s) {values : List Val}
    (hv : values.length = 3 ∧ ∀ x ∈ values, ValBound x s) :
    CheckedAtU w s t (rootWalk even values) (rootStock (decide (eval w even = 1)) (values.map (eval w)))
      (readGkrState w) (GkrStateBound 3 2) (eval w even = 0 ∨ eval w even = 1) (fun _ => True) := by
  unfold rootWalk
  let vals := values.map (eval w)
  let units := fun (claim combiner odd : E) =>
    (if odd = 1 then childrenStock 1 claim combiner else pure (vals, [0, 0])) >>= fun root =>
      if eval w even = 1 then childrenStock 2 claim combiner else pure root
  have same : eval w even = 0 ∨ eval w even = 1 →
      StockEq (VerifierProgram.sampleChallenge >>= fun c => units (Spec.Verifier.polyEval vals c) c (1 + eval w even))
        (rootStock (decide (eval w even = 1)) vals) := by
    intro bool
    refine StockEq.bind (StockEq.of_eq rfl) fun _ c _ _ => StockEq.of_eq ?_
    rcases bool with zero | one
    · simp only [units, zero, add_zero, ite_true, zero_ne_one, ite_false, decide_false, Bool.false_eq_true]
      exact program_bind_pure _
    · simp only [units, one, CharTwo.add_self_eq_zero, ite_true, decide_true]
      rfl
  refine CheckedAtU.stockIf ?_ same
  refine ((CheckedWalk.ofStage (sample_stage hs ht.1) fun w base => sample_stock w base.zero base.one).atU
    KeepsUnits.sample w base _).plainBind fun combiner u₁ b₁ hb₁ s₁ hu₁ hcomb => ?_
  refine CheckedAtU.letValue (fun c => units c (eval w combiner) (1 + eval w even))
    ((CheckedWalk.liftValue hu₁ (polyEval_replay hb₁ values (fun x mem => valBound_grow (hv.2 x mem) s₁) combiner
      hcomb) fun w base => polyEval_reads w base values combiner).atU (KeepsUnits.lift _) w base _)
    fun claim u₂ b₂ hb₂ s₂ hu₂ hclaim => ?_
  have he₂ := valBound_grow he (s₁.trans s₂)
  have oddStep := (CheckedWalk.liftValue hu₂ (add_replay hb₂ _ even (constant_bound 1 b₂) he₂)
    (v := fun w a => eval w a) (b := fun w => 1 + eval w even) fun w base =>
      (Emits.reads (add_emits w base.oneExt _ even)).imp fun _ h => by rw [h, eval_constant]).atU
        (KeepsUnits.lift _) w base (eval w even = 0 ∨ eval w even = 1)
  refine (CheckedAtU.pureValue oddStep).bind (k := fun o => units (eval w claim) (eval w combiner) o)
    fun odd u₃ b₃ hb₃ s₃ hu₃ hodd => ?_
  have hv₃ : values.length = 3 ∧ ∀ x ∈ values, ValBound x b₃ :=
    ⟨hv.1, fun x mem => valBound_grow (hv.2 x mem) (s₁.trans (s₂.trans s₃))⟩
  have keep : GkrStateBound 3 2 (values, [.constant 0, .constant 0]) b₃ :=
    ⟨hv₃, rfl, fun x mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> exact constant_bound 0 b₃⟩
  have child (step : Nat) (two : step ≤ 2) {b : Builder} {u : Transcript} (hb : Allocated b) (hu : Ready u b)
      (sb : b₃.values.size ≤ b.values.size) :=
    (children_checked (t := u) hb hu hv₃.1 (valBound_grow hclaim (s₃.trans sb))
      (valBound_grow hcomb (s₂.trans (s₃.trans sb))) two).atU (KeepsUnits.children _ _ _ _) w base
        ((eval w even = 0 ∨ eval w even = 1) ∧ True ∧ eval w odd = 1 + eval w even)
  have first := switched_at (cells_mux 3 2) base hb₃ hu₃ hodd keep (post := fun _ => True)
    (child 1 (by decide) hb₃ hu₃ le_rfl)
    (child 1 (by decide) hb₃ (u := { u₃ with cursor := { proof := [] }, reads := false }) hu₃ le_rfl)
  have bool (ok : (eval w even = 0 ∨ eval w even = 1) ∧ True ∧ eval w odd = 1 + eval w even) :
      eval w odd = 0 ∨ eval w odd = 1 := by
    rcases ok.1 with zero | one
    · exact .inr (by rw [ok.2.2, zero, add_zero])
    · exact .inl (by rw [ok.2.2, one, CharTwo.add_self_eq_zero])
  refine ((first.imp (fun _ _ h => h) (fun ok => ⟨ok, bool ok⟩) fun _ _ _ => trivial).plainBind
    (k := fun root => if eval w even = 1 then childrenStock 2 (eval w claim) (eval w combiner) else pure root)
    fun root u₄ b₄ hb₄ s₄ hu₄ hroot => ?_).stock (StockEq.of_eq (by simp [units, readGkrState, vals]))
  have second := switched_at (cells_mux 3 2) base hb₄ hu₄ (valBound_grow he₂ (s₃.trans s₄)) hroot
    (post := fun _ => True) (child 2 le_rfl hb₄ hu₄ s₄)
    (child 2 le_rfl hb₄ (u := { u₄ with cursor := { proof := [] }, reads := false }) hu₄ s₄)
  exact second.imp (fun _ _ h => h) (fun ok => ⟨ok, ok.1⟩) fun _ _ _ => trivial

/-- At an assignment whose slot selectors read as those of the bus depth `d` of the class, between one and the largest
depth of the range, the universal GKR reads as the stock GKR at depth `d`. Its point has the largest depth, the stock
point first and zeros after it. -/
theorem verifyGkrGrandProductsU_at {w : Word → UInt64} (base : BaseWords w) {s : Builder} {t : Transcript}
    (hs : Allocated s) (ht : Ready t s) {slots : GkrSlots} (he : ValBound slots.even s)
    (ha : ∀ a ∈ slots.active, ValBound a s) (shape : slots.active.length = (slots.depth + 1) / 2 - 1) {d : Nat}
    (pos : 1 ≤ d) :
    CheckedAtU w s t (Universal.verifyGkrGrandProducts slots) (Spec.Verifier.verifyGkrGrandProducts d)
      (fun r => (eval w r.1, (r.2.1.map (eval w)).take d, r.2.2.map (eval w)))
      (fun r b => ValBound r.1 b ∧ ListBound r.2.1 b ∧ ListBound r.2.2 b ∧ r.2.1.length = slots.depth ∧
        r.2.2.length = 3)
      (SlotsAt w slots d ∧ d ≤ slots.depth)
      (fun r => (r.2.1.map (eval w)).drop d = List.replicate (slots.depth - d) 0) := by
  have fits : slots.depth ≤ 2 + 2 * slots.active.length := by omega
  let raw := fun (r : Val × List Val × List Val) => (eval w r.1, r.2.1.map (eval w), r.2.2.map (eval w))
  let bits := slots.active.map fun a => decide (eval w a = 1)
  let cut := 2 + 2 * slots.active.length - slots.depth
  have boolean (ok : SlotsAt w slots d) :
      (eval w slots.even = 0 ∨ eval w slots.even = 1) ∧ ∀ a ∈ slots.active, eval w a = 0 ∨ eval w a = 1 := by
    refine ⟨by rw [ok.1]; split <;> simp, fun a mem => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
    rw [ok.2 i hi]
    split <;> simp
  have scalar {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) :=
    (CheckedWalk.ofStage (nextScalar_stage hs ht) fun w h => nextScalar_stock w h.zero h.oneExt).atU
      KeepsUnits.nextScalar w base (SlotsAt w slots d ∧ d ≤ slots.depth)
  have chain : CheckedAtU w s t (Universal.verifyGkrGrandProducts slots)
      (gkrStockU (decide (eval w slots.even = 1)) bits cut) raw
      (fun r b => ValBound r.1 b ∧ ListBound r.2.1 b ∧ ListBound r.2.2 b ∧ r.2.1.length = slots.depth ∧
        r.2.2.length = 3) (SlotsAt w slots d ∧ d ≤ slots.depth) (fun _ => True) := by
    rw [gkrU_grouped]
    refine (scalar hs ht).plainBind fun shared u₁ b₁ hb₁ s₁ hu₁ hshared => ?_
    refine (scalar hb₁ hu₁).plainBind fun count u₂ b₂ hb₂ s₂ hu₂ hcount => ?_
    have hv : [shared, shared, count].length = 3 ∧ ∀ x ∈ [shared, shared, count], ValBound x b₂ := by
      refine ⟨rfl, fun x mem => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact valBound_grow hshared s₂
      · exact valBound_grow hshared s₂
      · exact hcount
    refine ((root_at base hb₂ hu₂ (valBound_grow he (s₁.trans s₂)) hv).imp (fun _ _ h => h)
      (fun ok => (boolean ok.1).1) fun _ _ _ => trivial).plainBind fun root u₃ b₃ hb₃ s₃ hu₃ hroot => ?_
    have size := s₁.trans (s₂.trans s₃)
    refine ((slots_at base slots.active hb₃ hu₃ (valBound_grow he size)
      (fun a mem => valBound_grow (ha a mem) size) ⟨hroot.1, rfl, hroot.2.2⟩ (by
        rw [← List.length_pos_iff, hroot.2.1]; omega)).imp (fun _ _ h => h) (fun ok => boolean ok.1)
        fun _ _ _ => trivial).plainBind
      fun final u₄ b₄ hb₄ s₄ hu₄ hfinal => ?_
    have len : final.2.length = 2 + 2 * slots.active.length := by rw [hfinal.2.1, hroot.2.1]
    refine CheckedAtU.pure hb₄ hu₄ ⟨valBound_grow hcount (s₃.trans s₄), fun x mem =>
      hfinal.2.2 x (List.mem_of_mem_take mem), hfinal.1.2, by simp [len]; omega, hfinal.1.1⟩
      fun _ => ⟨trivial, ?_⟩
    simp only [raw, List.length_map, len, List.map_take, cut]
    congr 3
    omega
  have same (ok : SlotsAt w slots d ∧ d ≤ slots.depth) : StockEq (gkrStockU (decide (eval w slots.even = 1)) bits cut)
      ((fun r => (r.1, r.2.1 ++ List.replicate (slots.depth - d) 0, r.2.2)) <$>
        Spec.Verifier.verifyGkrGrandProducts d) := by
    have parity : decide (eval w slots.even = 1) = decide (d % 2 = 0) := by
      rw [ok.1.1]
      split <;> simp_all
    have slotBits : bits = List.replicate ((d - 1) / 2) true ++
        List.replicate (slots.active.length - (d - 1) / 2) false := by
      apply List.ext_getElem (by simp [bits]; omega)
      intro i h₁ h₂
      simp only [bits, List.getElem_map, ok.1.2 i (by simpa [bits] using h₁), List.getElem_append,
        List.getElem_replicate, List.length_replicate]
      split <;> split <;> simp_all <;> omega
    rw [parity, slotBits]
    exact gkrStockU_eq d slots.depth slots.active.length pos ok.2 fits
  refine (((chain.stockIf same).unmap (h := fun r => (r.1, r.2.1.take (r.2.1.length - (slots.depth - d)), r.2.2))
    fun x => by simp).boundPost.value fun r b hr => ?_).imp (fun _ _ h => h) id fun r ok ⟨⟨_, padded⟩, b, hr⟩ => ?_
  · simp only [raw, List.length_map, hr.2.2.2.1, Prod.mk.injEq, List.take_eq_take_iff]
    exact ⟨trivial, by omega, trivial⟩
  · simp only [raw, List.length_map, hr.2.2.2.1, Prod.mk.injEq] at padded
    have cut : slots.depth - (slots.depth - d) = d := by have := ok.2; omega
    rw [cut] at padded
    rw [← padded.2.1, List.drop_append_of_le_length (by simp; omega)]
    simp

end VerifierCircuit.Proof
