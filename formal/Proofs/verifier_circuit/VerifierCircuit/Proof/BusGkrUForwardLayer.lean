module

public import VerifierCircuit.Proof.BusGkrUForwardChildren
public import VerifierCircuit.Proof.BusGkrURecords
public import VerifierCircuit.Proof.WalkSwitchSumcheckForward
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.BusGkrU

/-! # A layer of the universal GKR from an accepting stock run

An active layer after the root replays the stock layer (`layerU_forward`). An inactive layer runs from the empty proof.
Each round of its sumcheck reads the polynomial that is its claim, and the children of each tree are its value, then
ones, so the check of the layer holds (`layer_padding`).
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit Spec.Verifier.Compile

/-- A replay holds against a stock program that runs the same from each state. -/
theorem ForwardU.stock {α β : Type} {s : Builder} {t : Transcript} {f : Walk α} {p q : VerifierProgram β}
    {B : α → Builder → Prop} {R : (Word → UInt64) → α → β → Prop} (h : ForwardU s t f p B R) (same : StockEq p q) :
    ForwardU s t f q B R :=
  ⟨fun sync run => h.replay sync ((same _).trans run)⟩

/-- A relation that follows from the bound and the relation of each replay. -/
theorem ForwardU.imp {α β : Type} {s : Builder} {t : Transcript} {f : Walk α} {p : VerifierProgram β}
    {B : α → Builder → Prop} {R S : (Word → UInt64) → α → β → Prop} (h : ForwardU s t f p B R)
    (imp : ∀ a b y, B a b → (∀ w, Agrees w b → R w a y) → ∀ w, Agrees w b → S w a y) : ForwardU s t f p B S :=
  ⟨fun sync run =>
    let ⟨a, u, b, re, pre, sync', ha, hr⟩ := h.replay sync run
    ⟨a, u, b, re, pre, sync', ha, imp a b _ ha hr⟩⟩

/-- A weaker bound of the output. -/
theorem ForwardU.mono {α β : Type} {s : Builder} {t : Transcript} {f : Walk α} {p : VerifierProgram β}
    {B C : α → Builder → Prop} {R : (Word → UInt64) → α → β → Prop} (h : ForwardU s t f p B R)
    (imp : ∀ a b, B a b → C a b) : ForwardU s t f p C R :=
  ⟨fun sync run =>
    let ⟨a, u, b, re, pre, sync', ha, hr⟩ := h.replay sync run
    ⟨a, u, b, re, pre, sync', imp a b ha, hr⟩⟩

/-- A lifted recorder step whose output reads as `z` keeps the transcript, then a continuation that has the value. -/
theorem ForwardU.recordKeep {α β γ δ : Type} {s : Builder} {t : Transcript} {f : Build α} {g : α → Walk β}
    {z : γ} {p : VerifierProgram δ} {B : α → Builder → Prop} {C : β → Builder → Prop}
    {value : (Word → UInt64) → α → γ} {R : (Word → UInt64) → β → δ → Prop}
    (hf : ForwardU s t (liftM f) (Pure.pure z) B (fun w a y => value w a = y))
    (hg : ∀ a b, ForwardPrefixU s t b t → B a b → NamedValue b value a z → ForwardU b t (g a) p C R) :
    ForwardU s t (liftM f >>= g) p C R := by
  constructor
  intro q q' y sync run
  obtain ⟨a, u, b, step, pre, mid, bound, names⟩ := hf.replay (q' := q) sync rfl
  obtain rfl : u = t := by
    cases e : f.run s with
    | none => simp [e] at step
    | some r =>
      obtain ⟨_, _⟩ := r
      simp [e] at step
      exact step.1.2.symm
  obtain ⟨v, tr, d, rest, pref, out, bv, val⟩ := (hg a b pre bound names).replay mid run
  refine ⟨v, tr, d, ?_, pre.trans pref, out, bv, val⟩
  change ((((liftM f : Walk α).run u).run s).bind _) = _
  rw [step]
  exact rest

/-- A layer after the root appends front words and units over them. -/
theorem Appends.layer (even : Val) (values point : List Val) : Appends (Universal.layer even values point) := by
  unfold Universal.layer
  refine KeepsUnits.sample.appends.bind fun _ => (KeepsUnits.lift _).appends.bind fun _ => ?_
  split
  · exact (Appends.switchedSumcheck _ _ _).bind fun _ => (KeepsUnits.children _ _ _ _).appends.bind fun _ =>
      Appends.pure _
  · exact ⟨fun run => by simp [StateT.run_failure, Option.failure_eq_none] at run⟩

/-- The rounds of a layer at a nonempty point, written as rounds on equality factors. -/
private theorem layer_rounds (even : Val) (init : List Val) (last : Val) :
    init.map (fun p => (Val.constant 1, some p)) ++ [(even, some last)] =
      (init.map (fun p => (Val.constant 1, p)) ++ [(even, last)]).map fun r => (r.1, some r.2) := by
  simp

/-- Where the transcript reads proof bytes, an active layer after the root replays the stock layer. -/
theorem layerU_forward {s : Builder} {t : Transcript} (reads : t.reads = true) (ground : t.sponge.ground = none)
    {even : Val} (he : ValBound even s) (bool : eval (hints s) even = 0 ∨ eval (hints s) even = 1)
    {p : List Val × List Val} {y : List E × List E} (hp : GkrStateBound 3 p.2.length p s)
    (named : NamedValue s readGkrState p y) (nonempty : p.2 ≠ []) :
    ForwardU s t (Universal.layer even p.1 p.2) (layerStock (decide (eval (hints s) even = 1)) y.1 y.2)
      (GkrStateBound 3 (p.2.length + 2)) (fun w a y => readGkrState w a = y) := by
  obtain ⟨values, point⟩ := p
  obtain rfl : readGkrState (hints s) (values, point) = y := named _ fun _ _ => rfl
  obtain ⟨init, last, rfl⟩ : ∃ init last, point = init ++ [last] :=
    ⟨point.dropLast, point.getLast nonempty, (List.dropLast_append_getLast nonempty).symm⟩
  have hv : ∀ x ∈ values, ValBound x s := hp.1.2
  have hpt : ∀ x ∈ init ++ [last], ValBound x s := hp.2.2
  simp only [Universal.layer, layerStock, readGkrState, List.getLast?_append, List.getLast?_singleton,
    Option.some_or, List.map_append, List.map_cons, List.map_nil, List.dropLast_append_of_ne_nil,
    List.dropLast_singleton, List.append_nil, ne_eq, List.cons_ne_nil, not_false_eq_true]
  refine ((sample_forward s t).toU KeepsUnits.sample).bindRun fun c u₁ b₁ cE run₁ pre₁ hc ec => ?_
  have clear₁ := sample_pending.run run₁ ground
  refine ForwardU.recordKeep ((polyEval_forward u₁ (listBound_grow hv pre₁.size) hc
    (fun w hw => List.map_congr_left fun x mem => eval_agrees (hv x mem) (pre₁.agrees w hw)) ec).toU
      (KeepsUnits.lift _)) fun claim b₂ pre₂ hclaim eclaim => ?_
  have size₂ := pre₁.size.trans pre₂.size
  have back₂ (w : Word → UInt64) (hw : Agrees w b₂) : Agrees w s := pre₁.agrees w (pre₂.agrees w hw)
  have bounds : ∀ r ∈ init.map (fun p => (Val.constant 1, some p)) ++ [(even, some last)],
      ValBound r.1 b₂ ∧ ∀ x ∈ r.2, ValBound x b₂ := by
    intro r mem
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at mem
    rcases mem with ⟨p, mem, rfl⟩ | rfl
    · exact ⟨constant_bound 1 b₂, fun x hx => by cases hx; exact valBound_grow (hpt p (by simp [mem])) size₂⟩
    · exact ⟨valBound_grow he size₂, fun x hx => by cases hx; exact valBound_grow (hpt _ (by simp)) size₂⟩
  have bools : ∀ r ∈ init.map (fun p => (Val.constant 1, some p)) ++ [(even, some last)],
      eval (hints b₂) r.1 = 0 ∨ eval (hints b₂) r.1 = 1 := by
    intro r mem
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at mem
    rcases mem with ⟨p, -, rfl⟩ | rfl
    · exact .inr (eval_constant _ 1)
    · rw [eval_agrees he (back₂ _ fun _ _ => rfl)]
      exact bool
  have rounds : stockRounds (hints b₂) (init.map (fun p => (Val.constant 1, some p)) ++ [(even, some last)]) =
      layerRounds (decide (eval (hints s) even = 1)) (init.map (eval (hints s))) (eval (hints s) last) := by
    have agrees := back₂ _ fun _ _ => rfl
    simp only [stockRounds, layerRounds, List.map_append, List.map_map, List.map_cons, List.map_nil,
      Option.map_some, eval_agrees he agrees, eval_agrees (hpt last (by simp)) agrees]
    congr 1
    exact List.map_congr_left fun x mem => by simp [eval_agrees (hpt x (by simp [mem])) agrees]
  rw [← rounds]
  refine (switchedSumcheck_forward u₁ clear₁.1 5 hclaim eclaim _ bounds bools).bindRun
    fun ⟨x, claim'⟩ u₃ b₃ ⟨pt, yE⟩ run₃ pre₃ ⟨hx, hcl⟩ ex => ?_
  have lenx := switchedSumcheck_length _ _ _ run₃
  refine (childrenU_forward (pre₃.reads.trans (pre₁.reads.trans reads)) hp.1.1 hcl
    (valBound_grow hc (pre₂.size.trans pre₃.size)) (fun w hw => (Prod.mk.inj (ex w hw)).2)
    (fun w hw => ec w (pre₂.agrees w (pre₃.agrees w hw))) le_rfl).bind fun ⟨vs, yy⟩ u₄ b₄ ⟨zs, ys⟩ pre₄ hvs evs => ?_
  refine ForwardU.pure _ _ ⟨hvs.1, ?_, fun z mem => ?_⟩ fun w hw => ?_
  · simp only [List.length_append, hvs.2.1, lenx, List.length_map, List.length_cons, List.length_nil]
    omega
  · rcases List.mem_append.mp mem with mem | mem
    · exact hvs.2.2 z mem
    · exact valBound_grow (hx z mem) pre₄.size
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj (evs w hw)
    simp [e₁, e₂, (Prod.mk.inj (ex w (pre₄.agrees w hw))).1]

/-- Inside an inactive step a layer after the root runs honestly. Its sumcheck keeps the claim, and its children check
against it. -/
theorem layer_padding {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (honest : Honest s)
    (reads : t.reads = false) (proof : t.cursor.proof = []) {even : Val} (he : ValBound even s)
    (bool : eval (hints s) even = 0 ∨ eval (hints s) even = 1) {p : List Val × List Val}
    (hp : GkrStateBound 3 p.2.length p s) (nonempty : p.2 ≠ []) :
    HonestRun s t (Universal.layer even p.1 p.2) (fun r b => Ready r.2 b ∧ GkrStateBound 3 (p.2.length + 2) r.1 b) := by
  obtain ⟨values, point⟩ := p
  obtain ⟨init, last, rfl⟩ : ∃ init last, point = init ++ [last] :=
    ⟨point.dropLast, point.getLast nonempty, (List.dropLast_append_getLast nonempty).symm⟩
  have hv : ∀ x ∈ values, ValBound x s := hp.1.2
  have hpt : ∀ x ∈ init ++ [last], ValBound x s := hp.2.2
  simp only [Universal.layer, List.getLast?_append, List.getLast?_singleton, Option.some_or,
    List.dropLast_append_of_ne_nil, List.dropLast_singleton, List.append_nil, ne_eq, List.cons_ne_nil,
    not_false_eq_true]
  refine ((HonestRun.ofReplay honest (sample_empty hs ht)).withRun fun _ _ re =>
    And.intro (sample_keepsCursor re).1 (KeepsUnits.sample.run re).2.1).bind
      fun c u₁ b₁ hb₁ hon₁ s₁ a₁ ⟨⟨hu₁, hc, empty₁⟩, cursor₁, reads₁⟩ => ?_
  refine (HonestRun.lift hon₁ hu₁ (polyEval_replay hb₁ values (listBound_grow hv s₁) c hc) fun w base _ =>
    polyEval_reads w base values c).bind fun claim u₂ b₂ hb₂ hon₂ s₂ a₂ ⟨eu₂, hu₂, hcl, ecl⟩ => ?_
  obtain rfl : u₂ = u₁ := eu₂
  have size₂ := s₁.trans s₂
  rw [layer_rounds]
  have bounds : ∀ r ∈ init.map (fun p => (Val.constant 1, p)) ++ [(even, last)], ValBound r.1 b₂ ∧ ValBound r.2 b₂ := by
    intro r mem
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at mem
    rcases mem with ⟨p, mem, rfl⟩ | rfl
    · exact ⟨constant_bound 1 b₂, valBound_grow (hpt p (by simp [mem])) size₂⟩
    · exact ⟨valBound_grow he size₂, valBound_grow (hpt _ (by simp)) size₂⟩
  have bools : ∀ r ∈ init.map (fun p => (Val.constant 1, p)) ++ [(even, last)],
      eval (hints b₂) r.1 = 0 ∨ eval (hints b₂) r.1 = 1 := by
    intro r mem
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at mem
    rcases mem with ⟨p, -, rfl⟩ | rfl
    · exact .inr (eval_constant _ 1)
    · rw [eval_agrees he (a₁ _ (a₂ _ fun _ _ => rfl))]
      exact bool
  refine ((switchedSumcheck_empty _ hb₂ hu₂ hon₂ empty₁ (by rw [cursor₁]; exact proof) hcl bounds bools).withRun
    fun _ _ re => switchedSumcheck_length _ _ _ re).bind
      fun ⟨x, claim'⟩ u₃ b₃ hb₃ hon₃ s₃ a₃ ⟨⟨hu₃, _, _, reads₃, hx, hcl', kept⟩, lenx⟩ => ?_
  have agrees₃ : Agrees (hints b₃) b₂ := a₃ _ fun _ _ => rfl
  have named : eval (hints b₃) claim' = Spec.Verifier.polyEval (values.map (eval (hints b₃))) (eval (hints b₃) c) := by
    rw [kept _ fun _ _ => rfl, eval_agrees hcl agrees₃, ecl _ fun _ _ => rfl, eval_agrees (valBound_grow hc s₂) agrees₃]
    congr 1
    exact List.map_congr_left fun x mem => (eval_agrees (valBound_grow (hv x mem) size₂) agrees₃).symm
  refine (children_padding hb₃ hu₃ hon₃ (reads₃.trans (reads₁.trans reads))
    ⟨hp.1.1, fun x mem => valBound_grow (hv x mem) (size₂.trans s₃)⟩ hcl'
    (valBound_grow hc (s₂.trans s₃)) named le_rfl).bind fun ⟨vs, yy⟩ u₄ b₄ hb₄ hon₄ s₄ a₄ ⟨hu₄, hvs⟩ => ?_
  refine HonestRun.pure hb₄ hon₄ _ ⟨hu₄, hvs.1, ?_, fun z mem => ?_⟩
  · simp only [List.length_append, hvs.2.1, lenx, List.length_map, List.length_cons, List.length_nil]
    omega
  · rcases List.mem_append.mp mem with mem | mem
    · exact hvs.2.2 z mem
    · exact valBound_grow (hx z mem) s₄

end VerifierCircuit.Proof
