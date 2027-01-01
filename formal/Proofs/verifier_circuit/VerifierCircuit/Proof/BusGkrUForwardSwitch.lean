module

public import VerifierCircuit.Proof.WalkSwitchForward
public import VerifierCircuit.Proof.KeccakUSponge

/-! # Switched steps with a check from an accepting stock run

A step with a check, such as the children of a GKR step, adds a copy, so it does not extend its start state and
`switched_forwardU` does not apply. Where the hint of the selector is zero, such a step runs from the empty proof with
hints that satisfy its checks (`HonestRun`). `switched_forwardHonest` takes this run in place of the recording with no
new copy.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- A run of `f` from `t` whose hints satisfy each constraint, that keeps the earlier values and ends with `P`. -/
def HonestRun {α : Type} (s : Builder) (t : Transcript) (f : Walk α) (P : α × Transcript → Builder → Prop) : Prop :=
  ∃ r b, (f.run t).run s = some (r, b) ∧ Allocated b ∧ Honest b ∧ s.values.size ≤ b.values.size ∧
    (∀ w, Agrees w b → Agrees w s) ∧ P r b

theorem HonestRun.bind {α β : Type} {s : Builder} {t : Transcript} {f : Walk α} {g : α → Walk β}
    {P : α × Transcript → Builder → Prop} {Q : β × Transcript → Builder → Prop} (hf : HonestRun s t f P)
    (hg : ∀ a u b, Allocated b → Honest b → s.values.size ≤ b.values.size → (∀ w, Agrees w b → Agrees w s) →
      P (a, u) b → HonestRun b u (g a) Q) : HonestRun s t (f >>= g) Q := by
  obtain ⟨⟨a, u⟩, b, first, hb, honest, size, agrees, hp⟩ := hf
  obtain ⟨r, c, last, hc, honest', size', agrees', hq⟩ := hg a u b hb honest size agrees hp
  refine ⟨r, c, ?_, hc, honest', size.trans size', fun w hw => agrees w (agrees' w hw), hq⟩
  change ((f.run t).run s).bind _ = _
  rw [first]
  exact last

theorem HonestRun.pure {α : Type} {s : Builder} {t : Transcript} (hs : Allocated s) (honest : Honest s) (a : α)
    {P : α × Transcript → Builder → Prop} (h : P (a, t) s) : HonestRun s t (Pure.pure a) P :=
  ⟨(a, t), s, rfl, hs, honest, le_rfl, fun _ hw => hw, h⟩

theorem HonestRun.imp {α : Type} {s : Builder} {t : Transcript} {f : Walk α} {P Q : α × Transcript → Builder → Prop}
    (h : HonestRun s t f P) (imp : ∀ r b, P r b → Q r b) : HonestRun s t f Q :=
  let ⟨r, b, re, hb, honest, size, agrees, hp⟩ := h
  ⟨r, b, re, hb, honest, size, agrees, imp r b hp⟩

/-- A fact of each run joins the end facts. -/
theorem HonestRun.withRun {α : Type} {s : Builder} {t : Transcript} {f : Walk α} {P : α × Transcript → Builder → Prop}
    {Q : α × Transcript → Prop} (h : HonestRun s t f P) (q : ∀ r b, (f.run t).run s = some (r, b) → Q r) :
    HonestRun s t f (fun r b => P r b ∧ Q r) :=
  let ⟨r, b, re, hb, honest, size, agrees, hp⟩ := h
  ⟨r, b, re, hb, honest, size, agrees, hp, q r b re⟩

/-- A step with no new copy runs honestly from honest hints. -/
theorem HonestRun.ofReplay {α : Type} {s : Builder} {t : Transcript} {f : Walk α}
    {P : α × Transcript → Builder → Prop} (honest : Honest s) (h : Replay s (f.run t) P) : HonestRun s t f P := by
  obtain ⟨r, b, run, hb, e, hp⟩ := h
  exact ⟨r, b, run, hb, e.honest honest, e.size, fun _ hw => e.agrees hw, hp⟩

/-- A lifted recorder step with no new copy runs honestly, and its output reads at each assignment that agrees with
the hints. -/
theorem HonestRun.lift {α : Type} {s : Builder} {t : Transcript} {f : Build α} {B : α → Builder → Prop}
    {P : (Word → UInt64) → α → Prop} (honest : Honest s) (ht : Ready t s) (h : Replay s f B)
    (read : ∀ w, BaseWords w → Agrees w s → Reads w f (P w)) :
    HonestRun s t (liftM f) (fun r b => r.2 = t ∧ Ready t b ∧ B r.1 b ∧ ∀ w, Agrees w b → P w r.1) := by
  obtain ⟨a, b, run, hb, e, ha⟩ := h
  have honest' := e.honest honest
  refine ⟨(a, t), b, by simp [run], hb, honest', e.size, fun _ hw => e.agrees hw, rfl, ht.lift e, ha,
    fun w hw => ?_⟩
  have base : BaseWords w := ⟨(hw 1 hb.base).trans hb.one, (hw 0 (by have := hb.base; omega)).trans hb.zero⟩
  exact ((read w base (e.agrees hw)).read run (honest' w hw).1).2

/-- A check of two values that agree under the hints runs honestly. -/
theorem HonestRun.assertEq {s : Builder} {t : Transcript} (hs : Allocated s) (honest : Honest s) (ht : Ready t s)
    {a b : Val} (ha : ValBound a s) (hb : ValBound b s) (eq : eval (hints s) a = eval (hints s) b) :
    HonestRun s t (liftM (a.assertEq b)) (fun r c => r.2 = t ∧ Ready t c) := by
  obtain ⟨d, re, law⟩ := assertEq_replay hs ha hb eq
  refine ⟨((), t), d, by simp [re], law.allocated, fun w hw => ?_, law.size, fun _ hw => law.checks.agrees hw, rfl,
    Ready.grow ht law.size⟩
  have old := law.checks.agrees hw
  have prior := honest w old
  have raw := law.raw_write w hw prior.1
  have base : Base w := base_reads law.allocated hw
  exact ⟨raw, (law.copies w base.fields.1 raw).mpr
    ⟨prior.2, (eval_agrees ha old).trans (eq.trans (eval_agrees hb old).symm)⟩⟩

/-- A switched step from a clear sponge replays its step where the hint of the selector is one. Where the hint is
zero, the stock program gives the value `y₀` of `keep`, the step runs honestly from the empty proof, and the walk
continues with the stock state, the cursor and the sponge before the step. The step may add checks. -/
theorem switched_forwardHonest {α β : Type} [Mux α] {Bound : α → Builder → Prop} {read : (Word → UInt64) → α → β}
    (checked : MuxChecked α Bound read) (replay : MuxReplay α Bound) {s : Builder} {t : Transcript} {sel : Val}
    {keep : α} {y₀ : β} {step : Walk α} {p : VerifierProgram β} (empty : t.sponge.pending = [])
    (hsel : ValBound sel s) (hkeep : Bound keep s) (named : NamedValue s read keep y₀)
    (bool : eval (hints s) sel = 0 ∨ eval (hints s) sel = 1) (clear : SpongeRuns step Clear Clear)
    (on : eval (hints s) sel = 1 → ForwardU s t step p Bound (fun w x y => read w x = y))
    (off : eval (hints s) sel = 0 → Allocated s → Ready t s → Honest s →
      HonestRun s { t with cursor := { proof := [] }, reads := false } step (fun r b => Ready r.2 b ∧ Bound r.1 b))
    (grows : Appends step) :
    ForwardU s t (Transcript.switched sel keep step) (if eval (hints s) sel = 1 then p else pure y₀) Bound
      (fun w a y => read w a = y) := by
  refine switched_forwardRuns checked replay hsel hkeep named bool on
    (fun _ _ ht _ _ re => (clear.run re ⟨empty, ht.2⟩).1.trans empty.symm) (fun zero hs ht honest => ?_) grows
  obtain ⟨r, c, re, hc, honest', size, agrees, hv, hx⟩ := off zero hs ht honest
  exact ⟨r, c, re, hc, honest', size, agrees, hv, hx, (clear.run re ⟨empty, ht.2⟩).1.trans empty.symm⟩

/-- A stock program that maps the result of `p` is replayed by the replay of `p`. -/
theorem ForwardU.unmap {α β γ : Type} {s : Builder} {t : Transcript} {f : Walk α} {p : VerifierProgram β}
    {g : β → γ} {B : α → Builder → Prop} {R : (Word → UInt64) → α → γ → Prop} (h : ForwardU s t f (g <$> p) B R) :
    ForwardU s t f p B (fun w a y => R w a (g y)) := by
  constructor
  intro q q' y sync run
  have mapped : stockRun (g <$> p) q = some (g y, q') := by
    change stockRun (p >>= fun x => Pure.pure (g x)) q = _
    rw [stockRun_bind, run]
    rfl
  exact h.replay sync mapped

end VerifierCircuit.Proof
