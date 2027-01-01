module

public import VerifierCircuit.Proof.BusGkrUForwardLayer
public import VerifierCircuit.Proof.BusGkrUSlots
import Mathlib.Algebra.CharP.Two

/-! # The bus GKR of a range from an accepting stock run

At the hints of the slot selectors of the bus depth `d` of the class, the universal GKR replays the stock GKR at depth
`d`, and its point is zero after `d` (`verifyGkrGrandProductsU_forward`). The root layer replays the stock step of one
level at an odd depth and of two at an even depth (`rootU_forward`), and the slots replay the stock slots
(`slotsU_forward`). An inactive unit runs from the empty proof with honest hints (`children_padding`,
`layer_padding`).
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit Spec.Verifier.Compile
open LeanPCS.Spec.VerifierCircuit.Universal (GkrSlots)

private theorem children_clears (values : List Val) (claim combiner : Val) {step : Nat} (one : 1 ≤ step) :
    SpongeRuns (Universal.children values claim combiner step) Clear Clear :=
  (children_clear values claim combiner one).imp (fun _ h => h.2) fun _ h => h

/-- Where the transcript reads proof bytes, the root layer replays the stock step of one level at an odd depth and
of two at an even depth. -/
theorem rootU_forward {s : Builder} {t : Transcript} (reads : t.reads = true) (ground : t.sponge.ground = none)
    {even : Val} (he : ValBound even s) (bool : eval (hints s) even = 0 ∨ eval (hints s) even = 1)
    {values : List Val} {vs : List E} (hv : values.length = 3 ∧ ∀ x ∈ values, ValBound x s)
    (named : NamedValue s (fun w => List.map (eval w)) values vs) :
    ForwardU s t (rootWalk even values) (rootStock (decide (eval (hints s) even = 1)) vs) (GkrStateBound 3 2)
      (fun w a y => readGkrState w a = y) := by
  let ev := eval (hints s) even
  let units := fun (claim combiner : E) =>
    (if 1 + ev = 1 then childrenStock 1 claim combiner else pure (vs, [0, 0])) >>= fun root =>
      if ev = 1 then childrenStock 2 claim combiner else pure root
  have same : StockEq (VerifierProgram.sampleChallenge >>= fun c => units (Spec.Verifier.polyEval vs c) c)
      (rootStock (decide (ev = 1)) vs) := by
    refine StockEq.bind (StockEq.of_eq rfl) fun _ c _ _ => StockEq.of_eq ?_
    rcases bool with zero | one
    · simp only [units, ev, zero, add_zero, ite_true, zero_ne_one, ite_false, decide_false, Bool.false_eq_true]
      exact program_bind_pure _
    · simp only [units, ev, one, CharTwo.add_self_eq_zero, zero_ne_one, ite_true, ite_false, decide_true]
      rfl
  refine ForwardU.stock ?_ same
  unfold rootWalk
  refine ((sample_forward s t).toU KeepsUnits.sample).bindRun fun c u₁ b₁ cE run₁ pre₁ hc ec => ?_
  have clear₁ : Clear u₁.sponge := sample_pending.run run₁ ground
  have reads₁ : u₁.reads = true := pre₁.reads.trans reads
  refine ForwardU.recordKeep ((polyEval_forward u₁ (fun x mem => valBound_grow (hv.2 x mem) pre₁.size) hc
    (fun w hw => named w (pre₁.agrees w hw)) ec).toU (KeepsUnits.lift _)) fun claim b₂ pre₂ hcl ecl => ?_
  have back₂ (w : Word → UInt64) (hw : Agrees w b₂) : Agrees w s := pre₁.agrees w (pre₂.agrees w hw)
  have he₂ := valBound_grow he (pre₁.size.trans pre₂.size)
  refine ForwardU.recordKeep (value := eval) (z := 1 + ev) (ForwardU.lift _ (1 + ev)
    (fun hb => add_replay hb _ even (constant_bound 1 _) he₂) fun w base hw =>
      (Emits.reads (add_emits w base.oneExt _ even)).imp fun _ h => by
        rw [h, eval_constant, eval_agrees he (back₂ w hw)]) fun odd b₃ pre₃ hodd eodd => ?_
  have back₃ (w : Word → UInt64) (hw : Agrees w b₃) : Agrees w s := back₂ w (pre₃.agrees w hw)
  have size₃ := pre₁.size.trans (pre₂.size.trans pre₃.size)
  have hv₃ : values.length = 3 ∧ ∀ x ∈ values, ValBound x b₃ := ⟨hv.1, fun x mem => valBound_grow (hv.2 x mem) size₃⟩
  have hc₃ := valBound_grow hc (pre₂.size.trans pre₃.size)
  have hcl₃ := valBound_grow hcl pre₃.size
  have eval₃ (b : Builder) (hb : ∀ w, Agrees w b → Agrees w b₃) :
      eval (hints b) claim = Spec.Verifier.polyEval (values.map (eval (hints b))) (eval (hints b) c) := by
    have hw := hb _ fun _ _ => rfl
    have values : values.map (eval (hints b)) = vs := named _ (back₃ _ hw)
    rw [ecl _ (pre₃.agrees _ hw), values, ec _ (pre₂.agrees _ (pre₃.agrees _ hw))]
  have odd₃ : eval (hints b₃) odd = 1 + ev := eodd _ fun _ _ => rfl
  have keep : GkrStateBound 3 2 (values, [.constant 0, .constant 0]) b₃ :=
    ⟨hv₃, rfl, fun x mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> exact constant_bound 0 b₃⟩
  have first := switched_forwardHonest (cells_mux 3 2) (cells_replay 3 2)
    (keep := (values, [.constant 0, .constant 0])) (y₀ := (vs, [0, 0])) clear₁.1 hodd keep
    (fun w hw => by simp [readGkrState, named w (back₃ w hw)])
    (by rw [odd₃]; rcases bool with zero | one
        · exact .inr (by simp [ev, zero])
        · exact .inl (by simp [ev, one, CharTwo.add_self_eq_zero]))
    (children_clears _ _ _ le_rfl)
    (fun _ => childrenU_forward reads₁ hv.1 hcl₃ hc₃ (fun w hw => ecl w (pre₃.agrees w hw))
      (fun w hw => ec w (pre₂.agrees w (pre₃.agrees w hw))) (by decide))
    (fun _ hb ht hon => children_padding (t := { u₁ with cursor := { proof := [] }, reads := false }) hb ht hon rfl
      hv₃ hcl₃ hc₃ (eval₃ b₃ fun _ hw => hw) (by decide))
    (KeepsUnits.children _ _ _ _).appends
  rw [odd₃] at first
  refine first.bindRun fun root u₄ b₄ ry run₄ pre₄ hroot eroot => ?_
  have clear₄ : Clear u₄.sponge := (switched_clear _ _ (children_clears _ _ _ le_rfl)).run run₄ clear₁
  have back₄ (w : Word → UInt64) (hw : Agrees w b₄) : Agrees w b₃ := pre₄.agrees w hw
  have second := switched_forwardHonest (cells_mux 3 2) (cells_replay 3 2) (keep := root) (y₀ := ry)
    clear₄.1 (valBound_grow he₂ (pre₃.size.trans pre₄.size)) hroot eroot
    (by rw [eval_agrees he (back₃ _ (back₄ _ fun _ _ => rfl))]; exact bool)
    (children_clears _ _ _ (by decide))
    (fun _ => childrenU_forward (pre₄.reads.trans reads₁) hv.1 (valBound_grow hcl₃ pre₄.size)
      (valBound_grow hc₃ pre₄.size) (fun w hw => ecl w (pre₃.agrees w (back₄ w hw)))
      (fun w hw => ec w (pre₂.agrees w (pre₃.agrees w (back₄ w hw)))) le_rfl)
    (fun _ hb ht hon => children_padding (t := { u₄ with cursor := { proof := [] }, reads := false }) hb ht hon rfl
      ⟨hv.1, fun x mem => valBound_grow (hv₃.2 x mem) pre₄.size⟩ (valBound_grow hcl₃ pre₄.size)
      (valBound_grow hc₃ pre₄.size) (eval₃ b₄ back₄) le_rfl)
    (KeepsUnits.children _ _ _ _).appends
  rw [eval_agrees he (back₃ _ (back₄ _ fun _ _ => rfl))] at second
  exact second

/-- From a clear sponge, where the transcript reads proof bytes and at boolean hints of the selectors, the slots after
the root replay the stock slots. -/
theorem slotsU_forward {even : Val} :
    ∀ (actives : List Val) {s : Builder} {t : Transcript} {p : List Val × List Val} {y : List E × List E},
      t.reads = true → Clear t.sponge → ValBound even s → (eval (hints s) even = 0 ∨ eval (hints s) even = 1) →
      (∀ a ∈ actives, ValBound a s ∧ (eval (hints s) a = 0 ∨ eval (hints s) a = 1)) →
      GkrStateBound 3 p.2.length p s → NamedValue s readGkrState p y → p.2 ≠ [] →
    ForwardU s t (slotsWalk even actives p)
      (slotsStock (decide (eval (hints s) even = 1)) (actives.map fun a => decide (eval (hints s) a = 1)) y)
      (GkrStateBound 3 (p.2.length + 2 * actives.length)) (fun w a y => readGkrState w a = y)
  | [], _, _, p, y, _, _, _, _, _, hp, named, _ => ForwardU.pure p y (by simpa using hp) named
  | a :: actives, s, t, p, y, reads, clear, he, bool, ha, hp, named, nonempty => by
    simp only [slotsWalk, List.foldlM_cons, List.map_cons]
    rw [slotsStock]
    have keep : GkrStateBound 3 (p.2.length + 2) (p.1, p.2 ++ [.constant 0, .constant 0]) s :=
      ⟨hp.1, by simp, fun x mem => (List.mem_append.mp mem).elim (hp.2.2 x) fun mem => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl <;> exact constant_bound 0 s⟩
    have layers : SpongeRuns (Universal.layer even p.1 p.2) Clear Clear :=
      (layer_clear _ _ _).imp (fun _ h => h.2) fun _ h => h
    have head := switched_forwardHonest (cells_mux 3 (p.2.length + 2)) (cells_replay 3 _)
      (keep := (p.1, p.2 ++ [.constant 0, .constant 0])) (y₀ := (y.1, y.2 ++ [0, 0])) clear.1
      (ha a (by simp)).1 keep (fun w hw => by simp [readGkrState, ← named w hw]) (ha a (by simp)).2 layers
      (fun _ => layerU_forward reads clear.2 he bool hp named nonempty)
      (fun _ hb ht hon => layer_padding (t := { t with cursor := { proof := [] }, reads := false }) hb ht hon rfl rfl
        he bool hp nonempty) (Appends.layer _ _ _)
    refine (head.bindRun (k := fun next => slotsStock (decide (eval (hints s) even = 1))
      (actives.map fun a => decide (eval (hints s) a = 1)) next) fun p' u b y' run pre hp' named' => ?_).stock
        (StockEq.of_eq (by split <;> simp_all))
    have agrees : Agrees (hints b) s := pre.agrees _ fun _ _ => rfl
    have len := hp'.2.1
    have rest := slotsU_forward actives (p := p') (pre.reads.trans reads)
      ((switched_clear _ _ layers).run run clear) (valBound_grow he pre.size)
      (by rw [eval_agrees he agrees]; exact bool)
      (fun x mem => ⟨valBound_grow (ha x (by simp [mem])).1 pre.size,
        by rw [eval_agrees (ha x (by simp [mem])).1 agrees]; exact (ha x (by simp [mem])).2⟩)
      ⟨hp'.1, rfl, hp'.2.2⟩ named' (by rw [← List.length_pos_iff, len]; omega)
    rw [eval_agrees he agrees, List.map_congr_left fun x mem => by
      rw [eval_agrees (ha x (by simp [mem])).1 agrees]] at rest
    exact rest.mono fun _ _ h => ⟨h.1, by rw [h.2.1, len]; simp; omega, h.2.2⟩

/-- At selectors that read as those of the bus depth `d`, the universal GKR in stock form runs as the stock GKR at
depth `d` with its point continued by zeros. -/
private theorem gkrStockU_slots {w : Word → UInt64} {slots : GkrSlots} {d : Nat} (ok : SlotsAt w slots d)
    (shape : slots.active.length = (slots.depth + 1) / 2 - 1) (pos : 1 ≤ d) (le : d ≤ slots.depth) :
    StockEq (gkrStockU (decide (eval w slots.even = 1)) (slots.active.map fun a => decide (eval w a = 1))
        (2 + 2 * slots.active.length - slots.depth))
      ((fun r => (r.1, r.2.1 ++ List.replicate (slots.depth - d) 0, r.2.2)) <$>
        Spec.Verifier.verifyGkrGrandProducts d) := by
  have parity : decide (eval w slots.even = 1) = decide (d % 2 = 0) := by
    rw [ok.1]
    split <;> simp_all
  have slotBits : slots.active.map (fun a => decide (eval w a = 1)) = List.replicate ((d - 1) / 2) true ++
      List.replicate (slots.active.length - (d - 1) / 2) false := by
    apply List.ext_getElem (by simp; omega)
    intro i h₁ h₂
    simp only [List.getElem_map, ok.2 i (by simpa using h₁), List.getElem_append, List.getElem_replicate,
      List.length_replicate]
    split <;> split <;> simp_all <;> omega
  rw [parity, slotBits]
  exact gkrStockU_eq d slots.depth slots.active.length pos le (by omega)

/-- Where the transcript reads proof bytes, at the hints of the slot selectors of the bus depth `d` of the class,
between one and the largest depth of the range, the universal GKR replays the stock GKR at depth `d`. Its point has
the largest depth, the stock point first and zeros after it. -/
theorem verifyGkrGrandProductsU_forward (s : Builder) (t : Transcript) {slots : GkrSlots} (reads : t.reads = true)
    (he : ValBound slots.even s) (ha : ∀ a ∈ slots.active, ValBound a s)
    (shape : slots.active.length = (slots.depth + 1) / 2 - 1) {d : Nat} (pos : 1 ≤ d) (le : d ≤ slots.depth)
    (slotsAt : SlotsAt (hints s) slots d) :
    ForwardU s t (Universal.verifyGkrGrandProducts slots) (Spec.Verifier.verifyGkrGrandProducts d)
      (fun r b => ValBound r.1 b ∧ ListBound r.2.1 b ∧ ListBound r.2.2 b ∧ r.2.1.length = slots.depth ∧
        r.2.2.length = 3)
      (fun w r z => (eval w r.1, (r.2.1.map (eval w)).take d, r.2.2.map (eval w)) = z ∧
        (r.2.1.map (eval w)).drop d = List.replicate (slots.depth - d) 0) := by
  have evenBool : eval (hints s) slots.even = 0 ∨ eval (hints s) slots.even = 1 := by
    rw [slotsAt.1]
    split <;> simp
  have activeBool (a : Val) (mem : a ∈ slots.active) : eval (hints s) a = 0 ∨ eval (hints s) a = 1 := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
    rw [slotsAt.2 i hi]
    split <;> simp
  let raw := fun (w : Word → UInt64) (r : Val × List Val × List Val) =>
    (eval w r.1, r.2.1.map (eval w), r.2.2.map (eval w))
  have chain : ForwardU s t (Universal.verifyGkrGrandProducts slots)
      (gkrStockU (decide (eval (hints s) slots.even = 1)) (slots.active.map fun a => decide (eval (hints s) a = 1))
        (2 + 2 * slots.active.length - slots.depth))
      (fun r b => ValBound r.1 b ∧ ListBound r.2.1 b ∧ ListBound r.2.2 b ∧ r.2.1.length = slots.depth ∧
        r.2.2.length = 3) (fun w r y => raw w r = y) := by
    rw [gkrU_grouped]
    unfold gkrStockU
    refine ((nextScalar_forward s t).toU KeepsUnits.nextScalar).bind fun shared u₁ b₁ x pre₁ hsh esh => ?_
    refine ((nextScalar_forward b₁ u₁).toU KeepsUnits.nextScalar).bindRun
      fun count u₂ b₂ y run₂ pre₂ hcount ecount => ?_
    have ground₂ : u₂.sponge.ground = none := (nextScalar_ground (fun _ => True)).run run₂ trivial
    have size₂ := pre₁.size.trans pre₂.size
    have agrees₂ : Agrees (hints b₂) s := pre₁.agrees _ (pre₂.agrees _ fun _ _ => rfl)
    have hv : [shared, shared, count].length = 3 ∧ ∀ v ∈ [shared, shared, count], ValBound v b₂ := by
      refine ⟨rfl, fun v mem => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact valBound_grow hsh pre₂.size
      · exact valBound_grow hsh pre₂.size
      · exact hcount
    have root := rootU_forward (pre₂.reads.trans (pre₁.reads.trans reads)) ground₂ (valBound_grow he size₂)
      (by rw [eval_agrees he agrees₂]; exact evenBool) hv (vs := [x, x, y])
      (fun w hw => by simp [esh w (pre₂.agrees w hw), ecount w hw])
    rw [eval_agrees he agrees₂] at root
    refine root.bindRun fun r u₃ b₃ ry run₃ pre₃ hr er => ?_
    have size₃ := size₂.trans pre₃.size
    have agrees₃ : Agrees (hints b₃) s := pre₁.agrees _ (pre₂.agrees _ (pre₃.agrees _ fun _ _ => rfl))
    have tail := slotsU_forward slots.active (p := r) (y := ry)
      (pre₃.reads.trans (pre₂.reads.trans (pre₁.reads.trans reads))) ((rootWalk_clear _ _).run run₃ ground₂)
      (valBound_grow he size₃) (by rw [eval_agrees he agrees₃]; exact evenBool)
      (fun a mem => ⟨valBound_grow (ha a mem) size₃, by rw [eval_agrees (ha a mem) agrees₃]; exact activeBool a mem⟩)
      ⟨hr.1, rfl, hr.2.2⟩ er (by rw [← List.length_pos_iff, hr.2.1]; omega)
    rw [eval_agrees he agrees₃, List.map_congr_left fun a mem => by rw [eval_agrees (ha a mem) agrees₃]] at tail
    refine tail.bind fun final u₄ b₄ fy pre₄ hfinal efinal => ?_
    have len : final.2.length = 2 + 2 * slots.active.length := by rw [hfinal.2.1, hr.2.1]
    refine ForwardU.pure _ _ ⟨valBound_grow hcount (pre₃.size.trans pre₄.size),
      fun v mem => hfinal.2.2 v (List.mem_of_mem_take mem), hfinal.1.2, by simp [len]; omega, hfinal.1.1⟩
      fun w hw => ?_
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj (efinal w hw)
    have flen : fy.2.length = final.2.length := by rw [← e₂, List.length_map]
    simp only [raw, ecount w (pre₃.agrees w (pre₄.agrees w hw)), List.map_take, e₁, e₂, flen, len]
    congr 3
    omega
  refine (chain.stock (gkrStockU_slots slotsAt shape pos le)).unmap.imp fun r b y hr named w hw => ?_
  have eqs := named w hw
  simp only [raw, Prod.mk.injEq] at eqs
  obtain ⟨e₁, e₂, e₃⟩ := eqs
  have ylen : y.2.1.length = d := by
    have := congrArg List.length e₂
    simp only [List.length_map, hr.2.2.2.1, List.length_append, List.length_replicate] at this
    omega
  refine ⟨?_, by rw [e₂, List.drop_left' ylen]⟩
  rw [e₁, e₂, e₃, List.take_left' ylen]

end VerifierCircuit.Proof
