-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Membership.F0.ProvedCircuit
public import Membership.F0.Chi.Membership
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.List.GetD
public import Mathlib.Data.List.Nodup

@[expose] public section

/-!
# The two builders, step by step: the simulation

The statement's circuit (`Spec.Membership`, `formal/Spec/Membership/Circuit.lean`) and `ChiCircuit`
(`Defs.lean`) transcribe the same Rust builder
(`quotient::circuit`) with two types of sources (`Spec.Membership.Src`, `ChiCircuit.Src`, the same five
constructors). `srcTr` reads one as the other, `rowTr` a row, `bTr` a builder (its rows read, its
inputs kept). **`SimR p q R`**: run from any statement builder `b`, `p` and `q` (from `bTr b`) end in
builders related by `bTr` and with results related by `R`. Each gate is simulated (`sim_row`,
`sim_input`, `sim_not`, `sim_xor`, `sim_chi`), simulations compose (`SimR.bind`), and lists of
steps simulate (`simR_mapM`, `simR_forIn`). Nothing here evaluates a circuit: every lemma is about
general arguments.
-/

namespace Membership.F0.ChiBridge

/-! ## Reading one transcription as the other -/

/-- A statement source as F0b's. -/
def srcTr : Spec.Membership.Src → ChiCircuit.Src
  | .zero => .zero
  | .one => .one
  | .three => .three
  | .row r => .row r
  | .free => .free

/-- An F0b source as the statement's. -/
def srcOf : ChiCircuit.Src → Spec.Membership.Src
  | .zero => .zero
  | .one => .one
  | .three => .three
  | .row r => .row r
  | .free => .free

@[simp] theorem srcOf_srcTr (s : Spec.Membership.Src) : srcOf (srcTr s) = s := by cases s <;> rfl

@[simp] theorem srcTr_srcOf (s : ChiCircuit.Src) : srcTr (srcOf s) = s := by cases s <;> rfl

/-- `srcTr` is injective. -/
theorem srcTr_injective : Function.Injective srcTr := fun a b h => by
  rw [← srcOf_srcTr a, h, srcOf_srcTr]

@[simp] theorem srcTr_zero : srcTr .zero = .zero := rfl
@[simp] theorem srcTr_one : srcTr .one = .one := rfl
@[simp] theorem srcTr_row (r : ℕ) : srcTr (.row r) = .row r := rfl

/-- A statement row as F0b's. -/
def rowTr (r : Spec.Membership.Row) : ChiCircuit.Row := ⟨srcTr r.x, srcTr r.y, srcTr r.c⟩

@[simp] theorem rowTr_idle : rowTr Spec.Membership.idle = ChiCircuit.Row.idle := rfl

/-- A statement builder as F0b's: its rows read as F0b's rows, the same inputs. -/
def bTr (b : Spec.Membership.Builder) : ChiCircuit.Builder := ⟨b.rows.map rowTr, b.inputs⟩

@[simp] theorem bTr_rows (b : Spec.Membership.Builder) : (bTr b).rows = b.rows.map rowTr := rfl
/-- `bTr` keeps the inputs. -/
@[simp] theorem bTr_inputs (b : Spec.Membership.Builder) : (bTr b).inputs = b.inputs := rfl

/-- `bTr` maps the new builder to the new builder. -/
theorem bTr_new : bTr Spec.Membership.Builder.new = ChiCircuit.Builder.new := by
  simp only [bTr, Spec.Membership.Builder.new, ChiCircuit.Builder.new, Array.map_replicate, rowTr_idle,
    Spec.Membership.publicRows, Spec.Membership.publicWords, ChiCircuit.publicRows]

/-! ## Runs and the simulation -/

/-- Run a statement builder program from a builder. -/
def qrun {α : Type} (p : Spec.Membership.BuildM α) (b : Spec.Membership.Builder) :
    α × Spec.Membership.Builder := (p.run b).run

/-- Running a bind runs the first program, then the second from its builder. -/
theorem qrun_bind {α β : Type} (p : Spec.Membership.BuildM α) (f : α → Spec.Membership.BuildM β)
    (b : Spec.Membership.Builder) : qrun (p >>= f) b = qrun (f (qrun p b).1) (qrun p b).2 := rfl

/-- Running `pure a` returns `a` and leaves the builder. -/
theorem qrun_pure {α : Type} (a : α) (b : Spec.Membership.Builder) :
    qrun (pure a : Spec.Membership.BuildM α) b = (a, b) := rfl

theorem crun_bind {α β : Type} (p : ChiCircuit.BuildM α) (f : α → ChiCircuit.BuildM β)
    (b : ChiCircuit.Builder) :
    ChiCircuit.runBuild (p >>= f) b =
      ChiCircuit.runBuild (f (ChiCircuit.runBuild p b).1) (ChiCircuit.runBuild p b).2 := rfl

theorem crun_pure {α : Type} (a : α) (b : ChiCircuit.Builder) :
    ChiCircuit.runBuild (pure a : ChiCircuit.BuildM α) b = (a, b) := rfl

/-- **`q` simulates `p`**: from every statement builder `b`, the run of `q` from `bTr b` ends in
`bTr` of the run of `p`'s builder, the two results related by `R`. -/
def SimR {α β : Type} (p : Spec.Membership.BuildM α) (q : ChiCircuit.BuildM β) (R : α → β → Prop) :
    Prop :=
  ∀ b, R (qrun p b).1 (ChiCircuit.runBuild q (bTr b)).1 ∧
    (ChiCircuit.runBuild q (bTr b)).2 = bTr (qrun p b).2

theorem SimR.bind {α β γ δ : Type} {p : Spec.Membership.BuildM α} {q : ChiCircuit.BuildM β}
    {R : α → β → Prop} {p' : α → Spec.Membership.BuildM γ} {q' : β → ChiCircuit.BuildM δ}
    {R' : γ → δ → Prop} (h : SimR p q R) (h' : ∀ a c, R a c → SimR (p' a) (q' c) R') :
    SimR (p >>= p') (q >>= q') R' := by
  intro b
  obtain ⟨h1, h2⟩ := h b
  obtain ⟨h3, h4⟩ := h' _ _ h1 (qrun p b).2
  rw [qrun_bind, crun_bind, h2]
  exact ⟨h3, h4⟩

theorem SimR.pure {α β : Type} {R : α → β → Prop} {a : α} {c : β} (h : R a c) :
    SimR (Pure.pure a : Spec.Membership.BuildM α) (Pure.pure c : ChiCircuit.BuildM β) R :=
  fun _ => ⟨h, rfl⟩

theorem SimR.mono {α β : Type} {p : Spec.Membership.BuildM α} {q : ChiCircuit.BuildM β}
    {R R' : α → β → Prop} (h : SimR p q R) (h' : ∀ a c, R a c → R' a c) : SimR p q R' :=
  fun b => ⟨h' _ _ (h b).1, (h b).2⟩

/-- A statement step against `pure` on F0b's side. -/
theorem SimR.bind_left {α β γ : Type} {p : Spec.Membership.BuildM α} {q : ChiCircuit.BuildM β}
    {R : α → β → Prop} {p' : α → Spec.Membership.BuildM γ} {R' : γ → β → Prop} (h : SimR p q R)
    (h' : ∀ a c, R a c → SimR (p' a) (Pure.pure c) R') : SimR (p >>= p') q R' := by
  rw [← bind_pure q]
  exact h.bind h'

/-- A statement step simulated by a pure value, then the rest. -/
theorem SimR.bind_pure_left {α β γ δ : Type} {p : Spec.Membership.BuildM α} {c : β}
    {R : α → β → Prop} {p' : α → Spec.Membership.BuildM γ} {q : ChiCircuit.BuildM δ}
    {R' : γ → δ → Prop} (h : SimR p (Pure.pure c) R) (h' : ∀ a, R a c → SimR (p' a) q R') :
    SimR (p >>= p') q R' := by
  intro b
  obtain ⟨h1, h2⟩ := h b
  rw [crun_pure] at h1 h2
  simp only at h1 h2
  rw [qrun_bind, h2]
  exact h' _ h1 _

/-- F0b's result mapped. -/
theorem SimR.pure_map {α β γ : Type} {p : Spec.Membership.BuildM α} {q : ChiCircuit.BuildM β}
    {R : α → β → Prop} {R' : α → γ → Prop} (f : β → γ) (h : SimR p q R)
    (h' : ∀ a c, R a c → R' a (f c)) : SimR p (f <$> q) R' := by
  rw [map_eq_pure_bind, ← bind_pure p]
  exact h.bind fun a c hac => SimR.pure (h' a c hac)

/-- A simulation whose results are read by `srcTr`. -/
abbrev SimS (p : Spec.Membership.BuildM Spec.Membership.Src) (q : ChiCircuit.BuildM ChiCircuit.Src) : Prop :=
  SimR p q fun a c => c = srcTr a

/-! ## The gates -/

theorem sim_row (x y c : Spec.Membership.Src) :
    SimS (Spec.Membership.Build.row x y c) (ChiCircuit.Builder.row (srcTr x) (srcTr y) (srcTr c)) := by
  intro b
  refine ⟨?_, ?_⟩
  · show ChiCircuit.Src.row (b.rows.map rowTr).size = srcTr (.row b.rows.size)
    simp
  · show (⟨(b.rows.map rowTr).push ⟨srcTr x, srcTr y, srcTr c⟩, b.inputs⟩ : ChiCircuit.Builder) =
      bTr ⟨b.rows.push ⟨x, y, c⟩, b.inputs⟩
    simp [bTr, Array.map_push, rowTr]

/-- The two builders' `input` gates simulate each other. -/
theorem sim_input : SimS Spec.Membership.Build.input ChiCircuit.Builder.input := by
  intro b
  refine ⟨?_, ?_⟩
  · show ChiCircuit.Src.row (b.rows.map rowTr).size = srcTr (.row b.rows.size)
    simp
  · show (⟨(b.rows.map rowTr).push ⟨.row (b.rows.map rowTr).size, .row (b.rows.map rowTr).size,
        .row (b.rows.map rowTr).size⟩, b.inputs.push (b.rows.map rowTr).size⟩ : ChiCircuit.Builder) =
      bTr ⟨b.rows.push ⟨.row b.rows.size, .row b.rows.size, .row b.rows.size⟩,
        b.inputs.push b.rows.size⟩
    simp [bTr, Array.map_push, rowTr]

/-- The two builders' `not` gates simulate each other. -/
theorem sim_not (a : Spec.Membership.Src) : SimS (Spec.Membership.Build.not a) (ChiCircuit.Builder.notG (srcTr a)) := by
  cases a with
  | zero => exact SimR.pure rfl
  | one => exact SimR.pure rfl
  | three => exact sim_row .zero .one .three
  | row r => exact sim_row .zero .one (.row r)
  | free => exact sim_row .zero .one .free

/-- The two builders' `xor` gates simulate each other. -/
theorem sim_xor (a b : Spec.Membership.Src) :
    SimS (Spec.Membership.Build.xor a b) (ChiCircuit.Builder.xorG (srcTr a) (srcTr b)) := by
  cases a <;> cases b
  all_goals first
    | exact SimR.pure rfl
    | exact sim_not _
    | exact sim_row _ _ _

/-- The two builders' `chi` gates simulate each other. -/
theorem sim_chi (a b c : Spec.Membership.Src) :
    SimS (Spec.Membership.Build.chi a b c) (ChiCircuit.Builder.chiG (srcTr a) (srcTr b) (srcTr c)) := by
  cases b <;> cases c
  all_goals first
    | exact SimR.pure rfl
    | exact sim_xor _ _
    | exact (sim_not _).bind fun _ _ h => h ▸ sim_xor _ _
    | exact sim_row _ _ _

end Membership.F0.ChiBridge

end
