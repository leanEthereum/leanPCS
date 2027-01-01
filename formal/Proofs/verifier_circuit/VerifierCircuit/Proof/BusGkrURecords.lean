module

public import VerifierCircuit.Proof.BusGkrUWalk
public import VerifierCircuit.Proof.BusGkrUReadOffsets
public import VerifierCircuit.Proof.WalkSwitchSumcheck
public import VerifierCircuit.Proof.KeccakUSponge
public import VerifierCircuit.Proof.WalkHornerWires
import Batteries.Control.Lemmas

open LeanPCS

/-! # The records of the bus GKR of a range

The children of a step record for any bounded claim, since the combined products of the new reads have wires
(`children_records`). A switched unit records where its step records from both cursors and ends with a clear sponge
(`switched_clearRecords`, `*_clear`), so the root, the slots and the whole GKR record
(`verifyGkrGrandProductsU_records`). -/

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit
open LeanPCS.Spec.VerifierCircuit.Universal (GkrSlots)

private theorem add_after {s : Builder} (hs : Allocated s) (a b : Val) (ha : ValBound a s) (hb : ValBound b s)
    {k : Nat} (le : k ≤ s.values.size) (wa : WiresAfter k a) (wb : WiresAfter k b) :
    Replay s (a.add b) (fun v t => ValBound v t ∧ WiresAfter k v) := by
  obtain ⟨ac, x⟩ := a
  obtain ⟨bc, y⟩ := b
  cases ac <;> cases bc
  · exact Replay.pure hs ⟨(fun _ h => nomatch h), fun _ h => nomatch h⟩
  · exact Replay.pure hs ⟨hb, wb⟩
  · exact Replay.pure hs ⟨ha, wa⟩
  · rename_i c d
    by_cases eq : c = d
    · subst d
      simp only [Val.add, beq_self_eq_true, ↓reduceIte, pure_bind]
      exact Replay.pure hs ⟨(fun _ h => nomatch h), fun _ h => nomatch h⟩
    · simp only [Val.add, beq_eq_false_iff_ne.mpr eq, Bool.false_eq_true, ite_false]
      rw [← bind_pure_comp, bind_assoc]
      obtain ⟨g, t, raw, ht, st, hg⟩ := gate_replay hs c oneExt d (ha _ rfl) (base_bounds hs).1 (hb _ rfl)
      exact ⟨⟨some g, x + y⟩, t, Option.bind_eq_some_iff.mpr ⟨_, raw, rfl⟩, ht, st, fun _ e => by cases e; exact hg.1,
        fun _ e => by cases e; rw [gate_first raw]; exact le⟩

private theorem polyEval_after {s : Builder} (hs : Allocated s) (cs : List Val) (hcs : ListBound cs s) (r : Val)
    (hr : ValBound r s) {k : Nat} (le : k ≤ s.values.size) (after : ∀ v ∈ cs, WiresAfter k v ∧ v.offset = 0) :
    Replay s (polyEval cs r) (fun v b => ValBound v b ∧ WiresAfter k v ∧ v.offset = 0) := by
  refine Replay.listFold cs.reverse _ hs ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), rfl⟩
    fun c mem b hb sb a ⟨ha, wa, za⟩ => ?_
  have ⟨wc, zc⟩ := after c (List.mem_reverse.mp mem)
  refine ((mul_after hb a r ha (valBound_grow hr sb) k (le.trans sb) (fun _ => .inr za) (fun _ => .inl wa)).withResult
    (mul_offset_zero a r (.inl za))).bind fun v d hd bd ⟨⟨hv, wv⟩, zv⟩ => ?_
  exact ((add_after hd v c hv (valBound_grow (hcs c (List.mem_reverse.mp mem)) (sb.trans bd.size))
    (le.trans (sb.trans bd.size)) wv wc).withResult (add_zero_offsets v c zv zc)).imp
    fun _ _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩

/-- Horner evaluation keeps the wires of the constant coefficient when the other coefficients are newer. -/
private theorem polyEval_cells {s : Builder} (hs : Allocated s) (c : Val) (cs : List Val) (r : Val)
    (hc : ValBound c s) (hcs : ListBound cs s) (hr : ValBound r s) (wire : c.cells.isSome) {k : Nat}
    (le : k ≤ s.values.size) (low : ∀ d, c.cells = some d → d[0] < k)
    (after : ∀ v ∈ cs, WiresAfter k v ∧ v.offset = 0) :
    Replay s (polyEval (c :: cs) r) (fun v b => ValBound v b ∧ v.cells.isSome) := by
  have form : polyEval (c :: cs) r = (do let a ← polyEval cs r; (← a.mul r).add c) := by
    simp only [polyEval, List.reverse_cons, List.foldlM_append, List.foldlM_cons, List.foldlM_nil, bind_pure]
  rw [form]
  refine (polyEval_after hs cs hcs r hr le after).bind fun a b hb sb ⟨ha, wa, za⟩ => ?_
  refine (mul_after hb a r ha (hr.lift sb) k (le.trans sb.size) (fun _ => .inr za) (fun _ => .inl wa)).bind
    fun v d hd bd ⟨hv, wv⟩ => ?_
  exact (add_replay hd v c hv ((hc.lift sb).lift bd)).withResult
    (add_separate_wires v c (.inr wire) fun e h same => Nat.not_le_of_gt (low e same) (wv e h))

/-- The product of at least two values with wires is a new wire. -/
private theorem product_after {s : Builder} (hs : Allocated s) (xs : List Val) (hx : ListBound xs s)
    (cells : ∀ x ∈ xs, x.cells.isSome) (zero : ZeroOffsets xs) (two : 2 ≤ xs.length) :
    Replay s (product xs) (fun v b => ValBound v b ∧ v.cells.isSome ∧ WiresAfter s.values.size v ∧ v.offset = 0) := by
  obtain ⟨x₀, x₁, rest, rfl⟩ : ∃ x₀ x₁ rest, xs = x₀ :: x₁ :: rest := by
    match xs, two with | x₀ :: x₁ :: rest, _ => exact ⟨x₀, x₁, rest, rfl⟩
  have some (x : Val) (mem : x ∈ x₀ :: x₁ :: rest) (none : x.cells = none) : False := by
    simpa [none] using cells x mem
  have first : (Val.constant 1).mul x₀ = pure x₀ := by
    obtain ⟨_ | d, o⟩ := x₀
    · exact (some _ (List.mem_cons.mpr (.inl rfl)) rfl).elim
    · simp [Val.mul, Val.scale, Val.constant]
  suffices main : Replay s (product (x₀ :: x₁ :: rest))
      (fun v b => ValBound v b ∧ v.cells.isSome ∧ WiresAfter s.values.size v) from
    (main.withResult (product_zero_offsets _ (by simp) zero)).imp fun _ _ _ _ h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩
  simp only [product, List.foldlM_cons, first, pure_bind]
  refine ((mul_after hs x₀ x₁ (hx _ (by simp)) (hx _ (by simp)) _ le_rfl (fun h => (some _ (by simp) h).elim)
    (fun h => (some _ (by simp) h).elim)).withResult (mul_wires x₀ x₁ (cells _ (by simp)) (cells _ (by simp)))).bind
    fun v b hb sb ⟨⟨hv, wv⟩, cv⟩ => ?_
  refine Replay.listFold rest v hb ⟨hv, cv, wv⟩ fun y mem c hc bc a ⟨ha, ca, wa⟩ => ?_
  have hy : y ∈ x₀ :: x₁ :: rest := by simp [mem]
  exact ((mul_after hc a y ha (valBound_grow (hx y hy) (sb.size.trans bc)) _ (sb.size.trans bc)
    (fun h => by simp [h] at ca) (fun h => (some y hy h).elim)).withResult (mul_wires a y ca (cells y hy))).imp
    fun _ _ _ _ h => ⟨h.1.1, h.2, h.1.2⟩

/-- The products of three rows of at least two values with wires, combined by any bounded value, have wires. -/
private theorem products_replay {s : Builder} (hs : Allocated s) {x y z : List Val}
    (rows : ∀ row ∈ [x, y, z], ListBound row s ∧ (∀ v ∈ row, v.cells.isSome) ∧ ZeroOffsets row ∧ 2 ≤ row.length) :
    Replay s ([x, y, z].mapM product) (fun ps b => ∀ r, ValBound r b →
      Replay b (polyEval ps r) (fun v b' => ValBound v b' ∧ v.cells.isSome)) := by
  have row (q : List Val) (mem : q ∈ [x, y, z]) {b : Builder} (hb : Allocated b) (sb : s.values.size ≤ b.values.size) :=
    product_after hb q (listBound_grow (rows q mem).1 sb) (rows q mem).2.1 (rows q mem).2.2.1 (rows q mem).2.2.2
  simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
  refine (row x (by simp) hs le_rfl).bind fun p₁ b₁ hb₁ s₁ ⟨h₁, c₁, _, _⟩ => ?_
  refine (row y (by simp) hb₁ s₁.size).bind fun p₂ b₂ hb₂ s₂ ⟨h₂, _, w₂, z₂⟩ => ?_
  refine (row z (by simp) hb₂ (s₁.size.trans s₂.size)).bind fun p₃ b₃ hb₃ s₃ ⟨h₃, _, w₃, z₃⟩ => ?_
  refine Replay.pure hb₃ fun r hr => polyEval_cells hb₃ p₁ [p₂, p₃] r ((h₁.lift s₂).lift s₃) ?_ hr c₁
    (s₂.size.trans s₃.size) (fun d e => h₁ d e d[0] (by simp)) ?_
  · simpa [ListBound] using ⟨h₂.lift s₃, h₃⟩
  · simpa using ⟨⟨w₂, z₂⟩, fun d e => s₂.size.trans (w₃ d e), z₃⟩

private theorem nextScalarOr_cells (padding : E) :
    WalkReturns (Transcript.nextScalarOr padding) (fun v => v.cells.isSome) := by
  unfold Transcript.nextScalarOr
  have observed (v : Val) (wire : v.cells.isSome) : WalkReturns (do Transcript.observe v; pure v) (·.cells.isSome) :=
    WalkReturns.skip _ fun _ => WalkReturns.pure wire
  refine WalkReturns.skip _ fun t => ?_
  dsimp only
  split
  · refine WalkReturns.bind (P := fun v : Val => v.cells.isSome) ?_ fun v hv => observed v hv
    unfold Transcript.next
    iterate 3 (apply WalkReturns.skip; intro z)
    exact WalkReturns.pure rfl
  · exact WalkReturns.skip _ fun _ => observed _ rfl

/-- The children of one tree are `n` bounded values with wires and zero offsets. -/
private theorem tree_stage {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (value : Val) (n : Nat) :
    Stage s t (paddedTree value n)
      (fun xs b => ListBound xs b ∧ xs.length = n ∧ (∀ x ∈ xs, x.cells.isSome) ∧ ZeroOffsets xs) := by
  have cells : WalkReturns (paddedTree value n) (fun xs => ∀ x ∈ xs, x.cells.isSome) := by
    unfold paddedTree
    exact WalkReturns.skip _ fun _ => WalkReturns.mapList _ fun _ _ => nextScalarOr_cells _
  exact (((paddedTree_stage hs ht value n).withResult cells).withResult (paddedTree_offsets value n)).imp
    fun _ _ _ _ h => ⟨h.1, h.2.1.1.1, h.2.1.1.2, h.2.1.2, h.2.2.2⟩

private theorem nextScalarOr_ground (padding : E) (P : Sponge → Prop) :
    SpongeRuns (Transcript.nextScalarOr padding) P (·.ground = none) := by
  have observed (v : Val) : SpongeRuns (do Transcript.observe v; pure v) (fun _ => True) (·.ground = none) :=
    (observe_ground v _).bind fun _ => SpongeRuns.pure _ _
  unfold Transcript.nextScalarOr
  refine (SpongeRuns.any _ P).bind fun t => ?_
  dsimp only
  split
  · exact (SpongeRuns.any _ _).bind fun v => observed v
  · exact (SpongeRuns.any _ _).bind fun _ => observed _

private theorem samples_clear (n : Nat) (one : 1 ≤ n) :
    SpongeRuns (Transcript.samples n) (·.ground = none) Clear := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold Transcript.samples
  rw [List.range_succ, List.mapM_append, List.mapM_cons, List.mapM_nil]
  exact (SpongeRuns.mapM (fun _ => sample_pending.imp (fun _ h => h) fun _ h => h.2) _).bind fun _ =>
    (sample_pending.bind fun _ => SpongeRuns.pure _ _).bind fun _ => SpongeRuns.pure _ _

/-- The children of a step of at least one level end with a clear sponge. -/
theorem children_clear (values : List Val) (claim combiner : Val) {step : Nat} (one : 1 ≤ step) :
    SpongeRuns (Universal.children values claim combiner step) (·.ground = none) Clear :=
  (SpongeRuns.mapM (fun _ => (SpongeRuns.lift _ _).bind fun _ => SpongeRuns.mapM (fun _ => nextScalarOr_ground _ _) _)
    values).bind fun _ => (SpongeRuns.lift _ _).bind fun _ => (SpongeRuns.lift _ _).bind fun _ =>
      (SpongeRuns.lift _ _).bind fun _ => (samples_clear step one).bind fun _ => (SpongeRuns.lift _ _).bind fun _ =>
        SpongeRuns.pure _ _

/-- A layer after the root ends with a clear sponge. -/
theorem layer_clear (even : Val) (values point : List Val) :
    SpongeRuns (Universal.layer even values point) (·.ground = none) Clear := by
  unfold Universal.layer
  refine sample_pending.bind fun combiner => (SpongeRuns.lift _ _).bind fun claim => ?_
  split
  · exact (switchedSumcheck_clear _ _ _).bind fun _ => ((children_clear _ _ _ (by decide)).imp (fun _ h => h.2)
      fun _ h => h).bind fun _ => SpongeRuns.pure _ _
  · exact ⟨fun run => by simp [Option.failure_eq_none] at run⟩

/-- The root layer ends with a clear sponge. -/
theorem rootWalk_clear (even : Val) (values : List Val) :
    SpongeRuns (rootWalk even values) (·.ground = none) Clear := by
  unfold rootWalk
  exact sample_pending.bind fun _ => (SpongeRuns.lift _ _).bind fun _ => (SpongeRuns.lift _ _).bind fun _ =>
    (switched_clear _ _ ((children_clear _ _ _ le_rfl).imp (fun _ h => h.2) fun _ h => h)).bind fun _ =>
      switched_clear _ _ ((children_clear _ _ _ (by decide)).imp (fun _ h => h.2) fun _ h => h)

theorem RecordingStage.bindSponge {α β : Type} {s : Builder} {t : Transcript} {f : Walk α} {g : α → Walk β}
    {P : α → Builder → Prop} {Q : β → Builder → Prop} {pre post : Sponge → Prop} (h : RecordingStage s t f P)
    (runs : SpongeRuns f pre post) (start : pre t.sponge)
    (k : ∀ a u b, Allocated b → s.values.size ≤ b.values.size → Ready u b → post u.sponge → P a b →
      RecordingStage b u (g a) Q) :
    RecordingStage s t (f >>= g) Q := by
  obtain ⟨a, u, b, raw, hb, sb, hu, hp⟩ := h
  obtain ⟨z, v, d, last, hd, bd, hv, hq⟩ := k a u b hb sb hu (runs.run raw start) hp
  exact ⟨z, v, d, Option.bind_eq_some_iff.mpr ⟨_, raw, last⟩, hd, sb.trans bd, hv, hq⟩

/-- A switched step from a clear sponge records where its step records from the transcript and from the transcript
with the empty proof, and its step ends with a clear sponge. -/
theorem switched_clearRecords {α : Type} [Mux α] {Bound : α → Builder → Prop} (replay : MuxReplay α Bound)
    (grow : ∀ {x : α} {s t : Builder}, Bound x s → s.values.size ≤ t.values.size → Bound x t)
    {s : Builder} {t : Transcript} {sel : Val} {keep : α} {step : Walk α}
    (hs : Allocated s) (ht : Ready t s) (empty : t.sponge.pending = []) (hsel : ValBound sel s) (hkeep : Bound keep s)
    (clear : SpongeRuns step Clear Clear) (on : RecordingStage s t step Bound)
    (off : RecordingStage s { t with cursor := { proof := [] }, reads := false } step Bound) :
    RecordingStage s t (Transcript.switched sel keep step) Bound := by
  by_cases c1 : sel = .constant 1
  · subst c1
    rwa [switched_one]
  by_cases c0 : sel = .constant 0
  · subst c0
    rw [switched_zero]
    exact (Stage.pure hs ht hkeep).recording
  have first : ∃ y v c, ((Transcript.readIf sel step).run t).run s = some ((y, v), c) ∧ Allocated c ∧
      s.values.size ≤ c.values.size ∧ Ready v c ∧ Bound y c ∧ v.sponge.pending = [] := by
    by_cases hint : sel.assigned (s.values[·]!) = 1
    · obtain ⟨y, v, c, run, hc, sc, hv, hy⟩ := on
      refine ⟨y, { v with units := v.units.push (t.front.size, v.front.size, sel) }, c, ?_, hc, sc, hv, hy,
        (clear.run run ⟨empty, ht.2⟩).1⟩
      rw [readIf_run, ite_eq_left hint, run]
      rfl
    · obtain ⟨y, v, c, run, hc, sc, hv, hy⟩ := off
      let unit := (t.front.size, v.front.size, sel)
      refine ⟨y, { v with cursor := t.cursor, reads := t.reads, units := v.units.push unit }, c, ?_, hc, sc, hv, hy,
        (clear.run run ⟨empty, ht.2⟩).1⟩
      rw [readIf_run, ite_eq_right hint, run]
      rfl
  obtain ⟨y, v, c, run, hc, sc, hv, hy, drained⟩ := first
  obtain ⟨sp, d, spRun, hd, cd, hsp⟩ :=
    sponge_replay hc (valBound_grow hsel sc) hv (Ready.grow ht sc) (by rw [drained, empty])
  obtain ⟨x, e, xRun, he, de, hx⟩ :=
    replay hd (valBound_grow hsel (sc.trans cd.size)) (grow hy cd.size) (grow hkeep (sc.trans cd.size))
  refine ⟨x, { v with sponge := sp }, e, ?_, he, sc.trans (cd.size.trans de.size), ⟨hsp.1.lift de, hsp.2⟩, hx⟩
  rw [switched_run_eq c1 c0]
  simp [StateT.run_bind, run, spRun, xRun]

private theorem cells_grow {n m : Nat} {p : List Val × List Val} {s t : Builder} (h : GkrStateBound n m p s)
    (size : s.values.size ≤ t.values.size) : GkrStateBound n m p t :=
  ⟨⟨h.1.1, fun x hx => valBound_grow (h.1.2 x hx) size⟩, h.2.1, fun x hx => valBound_grow (h.2.2 x hx) size⟩

theorem cells_replay (n m : Nat) : MuxReplay (List Val × List Val) (GkrStateBound n m) :=
  have grow {xs : List Val} {k : Nat} {s t : Builder} (h : xs.length = k ∧ ∀ x ∈ xs, ValBound x s)
      (size : s.values.size ≤ t.values.size) : xs.length = k ∧ ∀ x ∈ xs, ValBound x t :=
    ⟨h.1, fun x hx => valBound_grow (h.2 x hx) size⟩
  MuxReplay.prod (A := fun (xs : List Val) b => xs.length = n ∧ ∀ x ∈ xs, ValBound x b)
    (B := fun (xs : List Val) b => xs.length = m ∧ ∀ x ∈ xs, ValBound x b) grow grow
    (MuxReplay.list (Bound := ValBound) valBound_grow MuxReplay.val n)
    (MuxReplay.list (Bound := ValBound) valBound_grow MuxReplay.val m)

/-- The children of a step record for any bounded claim and combiner. -/
theorem children_records {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) {values : List Val}
    (hv : values.length = 3) {claim combiner : Val} (hc : ValBound claim s) (hr : ValBound combiner s) {step : Nat}
    (one : 1 ≤ step) (two : step ≤ 2) :
    RecordingStage s t (Universal.children values claim combiner step) (GkrStateBound 3 2) := by
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, values = [a, b, c] := by
    match values, hv with | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
  have wide : 2 ≤ 2 ^ step := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) one
  rw [children_trees]
  refine (tree_stage hs ht a _).recording.bind fun x u₁ b₁ hb₁ s₁ hu₁ hx => ?_
  refine (tree_stage hb₁ hu₁ b _).recording.bind fun y u₂ b₂ hb₂ s₂ hu₂ hy => ?_
  refine (tree_stage hb₂ hu₂ c _).recording.bind fun z u₃ b₃ hb₃ s₃ hu₃ hz => ?_
  have rows (q : List Val) (mem : q ∈ [x, y, z]) :
      ListBound q b₃ ∧ q.length = 2 ^ step ∧ (∀ v ∈ q, v.cells.isSome) ∧ ZeroOffsets q := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact ⟨listBound_grow hx.1 (s₂.trans s₃), hx.2⟩
    · exact ⟨listBound_grow hy.1 s₃, hy.2⟩
    · exact hz
  refine (Stage.liftBuild hu₃ (products_replay hb₃ fun q mem =>
    ⟨(rows q mem).1, (rows q mem).2.2.1, (rows q mem).2.2.2, (rows q mem).2.1 ▸ wide⟩)).recording.bind
    fun ps u₄ b₄ hb₄ s₄ hu₄ hps => ?_
  have early := s₁.trans (s₂.trans (s₃.trans s₄))
  refine (Stage.liftBuild hu₄ (hps combiner (valBound_grow hr early))).recording.bind
    fun v u₅ b₅ hb₅ s₅ hu₅ ⟨hv, wire⟩ => ?_
  refine (assertEq_cells_records hb₅ hu₅ (valBound_grow hc (early.trans s₅)) hv (.inr wire)).bind
    fun _ u₆ b₆ hb₆ s₆ hu₆ _ => ?_
  have count : WalkReturns (Transcript.samples step) (fun ys => ys.length = step) :=
    ⟨fun re => by simpa using walkMapM_length (fun _ => Transcript.sample) (List.range step) _ _ re⟩
  refine ((samples_stage hb₆ hu₆ step).withResult count).recording.bind fun y' u₇ b₇ hb₇ s₇ hu₇ ⟨hy', len⟩ => ?_
  have later := s₄.trans (s₅.trans (s₆.trans s₇))
  have one (q : List Val) (mem : q ∈ [x, y, z]) (d : Builder) (hd : Allocated d)
      (sd : b₇.values.size ≤ d.values.size) : Replay d (multilinearEval q y') ValBound :=
    multilinearEval_replay hd q y' (listBound_grow (rows q mem).1 (later.trans sd)) (listBound_grow hy' sd)
      (by rw [(rows q mem).2.1, len])
  have evals : Replay b₇ ([x, y, z].mapM (multilinearEval · y'))
      (fun vs d => vs.length = 3 ∧ ∀ v ∈ vs, ValBound v d) := by
    simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
    refine (one x (by simp) b₇ hb₇ le_rfl).bind fun p d hd ed hp => (one y (by simp) d hd ed.size).bind
      fun q e he ee hq => (one z (by simp) e he (ed.size.trans ee.size)).bind fun r f hf ef hr =>
        Replay.pure hf ⟨rfl, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨(hp.lift ee).lift ef, hq.lift ef, hr⟩
  refine (Stage.liftBuild hu₇ evals).recording.bind fun vs u₈ b₈ hb₈ s₈ hu₈ hvs => ?_
  refine (Stage.pure hb₈ hu₈ ⟨hvs, by simp [len]; omega, fun v mem => ?_⟩).recording
  rcases List.mem_append.mp mem with mem | mem
  · exact valBound_grow (hy' v mem) s₈
  · obtain rfl := List.eq_of_mem_replicate mem
    exact constant_bound 0 b₈

/-- A layer after the root records for bounded values and a nonempty bounded point. -/
theorem layer_records {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) {even : Val}
    (he : ValBound even s) {values point : List Val} (hv : GkrStateBound 3 point.length (values, point) s)
    (nonempty : point ≠ []) :
    RecordingStage s t (Universal.layer even values point) (GkrStateBound 3 (point.length + 2)) := by
  obtain ⟨init, last, rfl⟩ : ∃ init last, point = init ++ [last] :=
    ⟨point.dropLast, point.getLast nonempty, (List.dropLast_append_getLast nonempty).symm⟩
  simp only [Universal.layer, List.getLast?_append, List.getLast?_singleton, Option.some_or,
    List.dropLast_append_of_ne_nil, List.dropLast_singleton, List.append_nil, ne_eq, List.cons_ne_nil,
    not_false_eq_true]
  refine (sample_stage hs ht.1).recording.bindSponge sample_pending ht.2
    fun combiner u₁ b₁ hb₁ s₁ hu₁ clear hcomb => ?_
  refine (Stage.liftBuild hu₁ (polyEval_replay hb₁ values (listBound_grow hv.1.2 s₁) combiner hcomb)).recording
    |>.bindSponge (SpongeRuns.lift _ Clear) clear fun claim u₂ b₂ hb₂ s₂ hu₂ clear hclaim => ?_
  have point (p : Val) (mem : p ∈ init ++ [last]) : ValBound p b₂ := valBound_grow (hv.2.2 p mem) (s₁.trans s₂)
  have bounds : ∀ r ∈ init.map (fun p => (Val.constant 1, some p)) ++ [(even, some last)],
      ValBound r.1 b₂ ∧ ∀ x ∈ r.2, ValBound x b₂ := by
    intro r mem
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at mem
    rcases mem with ⟨p, mem, rfl⟩ | rfl
    · exact ⟨constant_bound 1 b₂, fun x hx => by cases hx; exact point p (by simp [mem])⟩
    · exact ⟨valBound_grow he (s₁.trans s₂), fun x hx => by cases hx; exact point _ (by simp)⟩
  refine ((switchedSumcheck_stage hb₂ hu₂ clear.1 claim hclaim 5 _ bounds).stage.withResult
      ⟨fun run => switchedSumcheck_length _ _ _ run⟩).recording.bind
    fun ⟨x, claim'⟩ u₃ b₃ hb₃ s₃ hu₃ ⟨⟨hx, hcl⟩, lenx⟩ => ?_
  refine (children_records hb₃ hu₃ hv.1.1 hcl (valBound_grow hcomb (s₂.trans s₃)) (by decide) le_rfl).bind
    fun ⟨vs, y⟩ u₄ b₄ hb₄ s₄ hu₄ ⟨hvs, hyl, hy⟩ => ?_
  refine (Stage.pure hb₄ hu₄ ⟨hvs, ?_, fun z mem => ?_⟩).recording
  · dsimp only at lenx
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil, hyl, lenx]
    omega
  · rcases List.mem_append.mp mem with mem | mem
    · exact hy z mem
    · exact valBound_grow (hx z mem) s₄

/-- The root layer records for three bounded values. -/
theorem rootWalk_records {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) {even : Val}
    (he : ValBound even s) {values : List Val} (hv : values.length = 3 ∧ ∀ x ∈ values, ValBound x s) :
    RecordingStage s t (rootWalk even values) (GkrStateBound 3 2) := by
  unfold rootWalk
  refine (sample_stage hs ht.1).recording.bindSponge sample_pending ht.2
    fun combiner u₁ b₁ hb₁ s₁ hu₁ clear hcomb => ?_
  refine (Stage.liftBuild hu₁ (polyEval_replay hb₁ values (fun x h => valBound_grow (hv.2 x h) s₁) combiner
    hcomb)).recording |>.bindSponge (SpongeRuns.lift _ Clear) clear fun claim u₂ b₂ hb₂ s₂ hu₂ clear hclaim => ?_
  refine (Stage.liftBuild hu₂ (add_replay hb₂ _ _ (constant_bound 1 _) (valBound_grow he (s₁.trans s₂)))).recording
    |>.bindSponge (SpongeRuns.lift _ Clear) clear fun odd u₃ b₃ hb₃ s₃ hu₃ clear hodd => ?_
  have unit (step : Nat) (one : 1 ≤ step) (two : step ≤ 2) {q : Builder} {u : Transcript} (hq : Allocated q)
      (hu : Ready u q) (sq : b₂.values.size ≤ q.values.size) :=
    children_records hq hu hv.1 (valBound_grow hclaim sq) (valBound_grow hcomb (s₂.trans sq)) one two
  have keep : GkrStateBound 3 2 (values, [.constant 0, .constant 0]) b₃ :=
    ⟨⟨hv.1, fun x h => valBound_grow (hv.2 x h) (s₁.trans (s₂.trans s₃))⟩, rfl, by
      simpa using constant_bound 0 b₃⟩
  have clears (step : Nat) (one : 1 ≤ step) :
      SpongeRuns (Universal.children values claim combiner step) Clear Clear :=
    (children_clear _ _ _ one).imp (fun _ h => h.2) fun _ h => h
  refine (switched_clearRecords (cells_replay 3 2) cells_grow hb₃ hu₃ clear.1 hodd keep (clears 1 le_rfl)
    (unit 1 le_rfl (by decide) hb₃ hu₃ s₃) (unit 1 le_rfl (by decide) hb₃ (u := { u₃ with
      cursor := { proof := [] }, reads := false }) hu₃ s₃)).bindSponge (switched_clear _ _ (clears 1 le_rfl))
    clear fun root u₄ b₄ hb₄ s₄ hu₄ clear' hroot => ?_
  have s₂₄ := s₃.trans s₄
  exact switched_clearRecords (cells_replay 3 2) cells_grow hb₄ hu₄ clear'.1
    (valBound_grow he (s₁.trans (s₂.trans s₂₄))) hroot (clears 2 (by decide))
    (unit 2 (by decide) le_rfl hb₄ hu₄ s₂₄) (unit 2 (by decide) le_rfl hb₄ (u := { u₄ with
      cursor := { proof := [] }, reads := false }) hu₄ s₂₄)

/-- The slots after the root record from a sponge with no pending value. -/
theorem slotsWalk_records {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (empty : t.sponge.pending = []) {even : Val} (he : ValBound even s) (actives : List Val)
    (ha : ∀ a ∈ actives, ValBound a s) {p : List Val × List Val} (hp : GkrStateBound 3 p.2.length p s)
    (nonempty : p.2 ≠ []) :
    RecordingStage s t (slotsWalk even actives p) (GkrStateBound 3 (p.2.length + 2 * actives.length)) := by
  induction actives generalizing s t p with
  | nil => exact (Stage.pure hs ht hp).recording
  | cons a actives ih =>
    unfold slotsWalk
    rw [List.foldlM_cons]
    have keep : GkrStateBound 3 (p.2.length + 2) (p.1, p.2 ++ [.constant 0, .constant 0]) s :=
      ⟨hp.1, by simp, fun x mem => (List.mem_append.mp mem).elim (hp.2.2 x) fun mem => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl <;> exact constant_bound 0 s⟩
    have clears : SpongeRuns (Universal.layer even p.1 p.2) Clear Clear :=
      (layer_clear _ _ _).imp (fun _ h => h.2) fun _ h => h
    refine (switched_clearRecords (cells_replay 3 (p.2.length + 2)) cells_grow hs ht empty (ha a (by simp)) keep clears
      (layer_records hs ht he hp nonempty) (layer_records (t := { t with cursor := { proof := [] }, reads := false })
        hs ht he hp nonempty)).bindSponge (switched_clear _ _ clears) ⟨empty, ht.2⟩
      fun q u b hb sb hu clear hq => ?_
    have next := ih hb hu clear.1 (valBound_grow he sb) (fun x hx => valBound_grow (ha x (by simp [hx])) sb)
      (p := q) (by rw [hq.2.1]; exact hq) (by rw [← List.length_pos_iff, hq.2.1]; omega)
    have e : q.2.length + 2 * actives.length = p.2.length + 2 * (a :: actives).length := by
      rw [hq.2.1, List.length_cons]
      omega
    rw [← e]
    exact next

/-- The bus GKR of a range records its count root with wires, its point and the three leaf values. -/
theorem verifyGkrGrandProductsU_records {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    {slots : GkrSlots} (he : ValBound slots.even s) (ha : ∀ a ∈ slots.active, ValBound a s)
    (fits : slots.depth ≤ 2 + 2 * slots.active.length) :
    RecordingStage s t (Universal.verifyGkrGrandProducts slots) (fun (c, pt, vs) b =>
      ValBound c b ∧ c.cells.isSome ∧ ListBound pt b ∧ ListBound vs b ∧ pt.length = slots.depth ∧ vs.length = 3) := by
  rw [gkrU_grouped]
  refine ((nextScalar_stage hs ht).withResult nextScalar_wire).recording.bind fun a u b hb sb hu ⟨ha', _⟩ => ?_
  refine ((nextScalar_stage hb hu).withResult nextScalar_wire).recording.bind fun c v d hd bd hv ⟨hc, wire, _⟩ => ?_
  have values : [a, a, c].length = 3 ∧ ∀ x ∈ [a, a, c], ValBound x d := by
    refine ⟨rfl, fun x h => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    exacts [valBound_grow ha' bd, valBound_grow ha' bd, hc]
  refine (rootWalk_records hd hv (valBound_grow he (sb.trans bd)) values).bindSponge (rootWalk_clear _ _) hv.2
    fun root u₁ b₁ hb₁ s₁ hu₁ clear hroot => ?_
  have early := (sb.trans bd).trans s₁
  refine (slotsWalk_records hb₁ hu₁ clear.1 (valBound_grow he early) slots.active
    (fun x hx => valBound_grow (ha x hx) early) (p := root) (by rw [hroot.2.1]; exact hroot)
    (by rw [← List.length_pos_iff, hroot.2.1]; omega)).bind fun final u₂ b₂ hb₂ s₂ hu₂ hfinal => ?_
  refine (Stage.pure hb₂ hu₂ ⟨valBound_grow hc (s₁.trans s₂), wire, fun x hx => hfinal.2.2 x (List.mem_of_mem_take hx),
    hfinal.1.2, ?_, hfinal.1.1⟩).recording
  simp only [List.length_take, hfinal.2.1, hroot.2.1]
  omega

end VerifierCircuit.Proof
