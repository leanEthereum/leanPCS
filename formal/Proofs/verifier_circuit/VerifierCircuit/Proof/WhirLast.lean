module

public import VerifierCircuit.Proof.WhirLevel
import Batteries.Control.Lemmas

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Word
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

theorem Checked.ofPartial {α : Type} {s : Builder} {f : Build α} {B : α → Builder → Prop}
    {P : (Word → UInt64) → α → Prop} (alloc : PartialReplay s f B)
    (reads : ∀ w, BaseWords w → Reads w f (P w)) : Checked s f B P := by
  constructor
  intro a t he
  obtain ⟨ht, e, hb⟩ := alloc.run he
  refine ⟨ht, e.size, hb, fun w base hw => ?_⟩
  obtain ⟨raw, p⟩ := (reads w base).read he hw.1
  exact ⟨⟨raw, (e.copies w).mp hw.2⟩, p⟩

theorem RawAction.forIn {α β : Type} {w : Word → UInt64} {f : α → β → Build (ForInStep β)}
    (hf : ∀ a b, RawAction w (f a b)) (xs : List α) (b : β) : RawAction w (forIn xs b f) := by
  induction xs generalizing b with
  | nil => exact Reads.pure w b trivial
  | cons a xs ih =>
    rw [List.forIn_cons]
    exact (hf a b).bind fun | .done c => Reads.pure w c trivial | .yield c => ih c

private theorem liftM_head_raw (w : Word → UInt64) (ys : List Val) : RawAction w (liftM ys.head? : Build Val) := by
  cases ys with
  | nil => exact ⟨fun h => by cases h⟩
  | cons y _ => exact Reads.pure w y trivial

private theorem pairs_raw (w : Word → UInt64) (base : BaseWords w) (r : Val) :
    ∀ xs : List Val, RawAction w (foldPairs (fun a b => do a.add (← r.mul b)) xs)
  | a :: b :: rest => ((mul_reads w base.oneExt base.zeroExt r b).raw.bind
      fun _ => (Emits.reads (add_emits w base.oneExt a _)).raw).bind
      fun _ => (pairs_raw w base r rest).bind fun _ => Reads.pure w _ trivial
  | [] => Reads.pure w _ trivial
  | [_] => ⟨fun h => by simp [Spec.VerifierCircuit.foldPairs] at h⟩

private theorem pairs_partial (r : Val) : ∀ (xs : List Val) {s : Builder}, Allocated s → ValBound r s →
    ListBound xs s → PartialReplay s (foldPairs (fun a b => do a.add (← r.mul b)) xs) ListBound
  | a :: b :: rest, s, hs, hr, hx => by
    apply (((mul_replay hs r b hr (hx b (by simp))).bind
      fun rb t ht st hrb => add_replay ht a rb ((hx a (by simp)).lift st) hrb).partial).bind
    intro v t ht st hv
    apply (pairs_partial r rest ht (hr.lift st) fun x h => (hx x (by simp [h])).lift st).bind
    intro ys u hu tu hy
    exact (Replay.pure hu fun x h => (List.mem_cons.mp h).elim (· ▸ hv.lift tu) (hy x)).partial
  | [], _, hs, _, _ => (Replay.pure hs (by simp [ListBound])).partial
  | [_], _, _, _, _ => ⟨fun h => by simp [Spec.VerifierCircuit.foldPairs] at h⟩

/-- Each run of `novelEval` keeps the bounds, for coordinates of each length. -/
theorem novelEval_checked {s : Builder} (hs : Allocated s) (cs what : List Val) (hc : ListBound cs s)
    (hw : ListBound what s) : Checked s (Whir.novelEval cs what) ValBound (fun _ _ => True) := by
  unfold Whir.novelEval
  refine Checked.ofPartial ((PartialReplay.listFold what cs hs hc fun r hr b hb sb xs hx =>
    pairs_partial r xs hb (valBound_grow (hw r hr) sb) hx).bind fun ys t ht _ hy => ?_)
    fun w base => (RawAction.fold _ (fun xs r => pairs_raw w base r xs) what cs).bind (liftM_head_raw w)
  cases ys with
  | nil => exact ⟨fun h => by cases h⟩
  | cons y _ => exact (Replay.pure ht (hy y (by simp))).partial

theorem atPoint_raw (w : Word → UInt64) (base : BaseWords w) (g : Whir.Glued) (point : List Val) :
    RawAction w (g.atPoint point) := by
  unfold Whir.Glued.atPoint
  refine (RawAction.forIn (fun cw induced => ?_) _ _).bind fun induced => ?_
  · refine (RawAction.forIn (fun rx acc => ?_) _ _).bind fun x => ?_
    all_goals repeat first
      | exact Reads.pure w _ trivial
      | apply (mul_reads w base.oneExt base.zeroExt _ _).raw.bind
      | apply (Emits.reads (add_emits w base.oneExt _ _)).raw.bind
      | intro _
  · repeat first
      | apply (mul_reads w base.oneExt base.zeroExt _ _).raw
      | apply (mul_reads w base.oneExt base.zeroExt _ _).raw.bind
      | apply (Emits.reads (add_emits w base.oneExt _ _)).raw.bind
      | apply (eqEval_reads w base _ _).raw.bind
      | intro _

/-- The sum that adds each `f x` to `a` as soon as it is computed allocates bounded values. -/
theorem addEach_replay {α : Type} {f : α → Build Val} (xs : List α) {s : Builder} (hs : Allocated s) {a : Val}
    (ha : ValBound a s)
    (step : ∀ x ∈ xs, ∀ t, Allocated t → s.values.size ≤ t.values.size → Replay t (f x) ValBound) :
    Replay s (xs.foldlM (fun acc x => do acc.add (← f x)) a) ValBound := by
  induction xs generalizing s a with
  | nil => exact Replay.pure hs ha
  | cons x xs ih =>
    rw [List.foldlM_cons]
    refine ((step x (by simp) s hs le_rfl).bind fun y t ht st hy => add_replay ht a y (ha.lift st) hy).bind
      fun v u hu su hv => ih hu hv fun x' hx' r hr ur => step x' (by simp [hx']) r hr (su.size.trans ur)

/-- The sum that adds each `f x` to `a` as soon as it is computed is `a` plus the values of the `f x`. -/
theorem addEach_reads {α : Type} (w : Word → UInt64) (base : BaseWords w) {f : α → Build Val}
    (hf : ∀ x, RawAction w (f x)) (xs : List α) (a : Val) :
    Reads w (xs.foldlM (fun acc x => do acc.add (← f x)) a) (fun v => ∃ ys,
      List.Forall₂ (fun x y => ∀ Q, Reads w (f x) Q → Q y) xs ys ∧
      eval w v = (ys.map (eval w)).foldl (· + ·) (eval w a)) := by
  induction xs generalizing a with
  | nil => exact Reads.pure w a ⟨[], .nil, rfl⟩
  | cons x xs ih =>
    rw [List.foldlM_cons]
    refine Reads.bind (P := fun v => ∃ y, (∀ Q, Reads w (f x) Q → Q y) ∧ eval w v = eval w a + eval w y)
      (Reads.bind (P := fun y => ∀ Q, Reads w (f x) Q → Q y) (Q := fun y v => eval w v = eval w a + eval w y)
        ⟨fun he ht => ⟨((hf x).read he ht).1, fun _ hq => (hq.read he ht).2⟩⟩
        (fun y => Emits.reads (add_emits w base.oneExt a y)) fun y v hy hv => ⟨y, hy, hv⟩)
      (fun v => ih v) ?_
    rintro v r ⟨y, hy, hv⟩ ⟨ys, hys, hr⟩
    exact ⟨y :: ys, .cons hy hys, by simp [hr, hv]⟩

end VerifierCircuit.Proof
