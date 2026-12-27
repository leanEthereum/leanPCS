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

The statement's circuit (`Spec.Membership`, `formal/Spec/Membership/Circuit.lean`) and `ChiCircuit` (`Defs.lean`)
transcribe the same Rust builder (`quotient::circuit`) with two types of sources (`Spec.Membership.Src`,
`ChiCircuit.Src`, the same five constructors). `srcTr` reads one as the other, `rowTr` a row, `bTr` a builder (its
rows read, its inputs kept). **`Sim tr p q R`**: run from any state `s` of a statement builder (membership's, or
ML-DSA-87's `Gb`), `p` and `q` (from `tr s`) end in states related by `tr` and with results related by `R`;
membership's is `SimR`, through `bTr`. Simulations compose (`Sim.bind`). The gadgets of any statement builder
(`Spec.Membership.Gates`) simulate F0b's once their rows and XORs do (`GatesSim`: `not`, `chi`; `BridgeKeccak.lean`:
Keccak-f[1600]); membership's do (`gatesSim`: `sim_row`, `sim_xor`; also `sim_input`). Nothing here evaluates a
circuit: every lemma is about general arguments.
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

/-- Run a program of a state monad from a state. -/
def srun {σ α : Type} (p : StateM σ α) (s : σ) : α × σ := (p.run s).run

/-- Run a statement builder program from a builder. -/
abbrev qrun {α : Type} (p : Spec.Membership.BuildM α) (b : Spec.Membership.Builder) :
    α × Spec.Membership.Builder := srun p b

/-- Running a bind runs the first program, then the second from its state. -/
theorem srun_bind {σ α β : Type} (p : StateM σ α) (f : α → StateM σ β) (s : σ) :
    srun (p >>= f) s = srun (f (srun p s).1) (srun p s).2 := rfl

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

/-- **`q` simulates `p` through `tr`**: from every state `s` of a statement builder, the run of `q` from `tr s` ends
in `tr` of the run of `p`'s state, the two results related by `R`. -/
def Sim {σ α β : Type} (tr : σ → ChiCircuit.Builder) (p : StateM σ α) (q : ChiCircuit.BuildM β)
    (R : α → β → Prop) : Prop :=
  ∀ s, R (srun p s).1 (ChiCircuit.runBuild q (tr s)).1 ∧ (ChiCircuit.runBuild q (tr s)).2 = tr (srun p s).2

/-- The simulation of membership's statement builder, through `bTr`. -/
abbrev SimR {α β : Type} (p : Spec.Membership.BuildM α) (q : ChiCircuit.BuildM β) (R : α → β → Prop) : Prop :=
  Sim bTr p q R

/-- A simulation whose results are read by `srcTr`. -/
abbrev SimS {σ : Type} (tr : σ → ChiCircuit.Builder) (p : StateM σ Spec.Membership.Src)
    (q : ChiCircuit.BuildM ChiCircuit.Src) : Prop :=
  Sim tr p q fun a c => c = srcTr a

section

variable {σ : Type} {tr : σ → ChiCircuit.Builder}

theorem Sim.bind {α β γ δ : Type} {p : StateM σ α} {q : ChiCircuit.BuildM β}
    {R : α → β → Prop} {p' : α → StateM σ γ} {q' : β → ChiCircuit.BuildM δ}
    {R' : γ → δ → Prop} (h : Sim tr p q R) (h' : ∀ a c, R a c → Sim tr (p' a) (q' c) R') :
    Sim tr (p >>= p') (q >>= q') R' := by
  intro s
  obtain ⟨h1, h2⟩ := h s
  obtain ⟨h3, h4⟩ := h' _ _ h1 (srun p s).2
  rw [srun_bind, crun_bind, h2]
  exact ⟨h3, h4⟩

theorem Sim.pure {α β : Type} {R : α → β → Prop} {a : α} {c : β} (h : R a c) :
    Sim tr (Pure.pure a : StateM σ α) (Pure.pure c : ChiCircuit.BuildM β) R :=
  fun _ => ⟨h, rfl⟩

theorem Sim.mono {α β : Type} {p : StateM σ α} {q : ChiCircuit.BuildM β}
    {R R' : α → β → Prop} (h : Sim tr p q R) (h' : ∀ a c, R a c → R' a c) : Sim tr p q R' :=
  fun s => ⟨h' _ _ (h s).1, (h s).2⟩

/-- A statement step against `pure` on F0b's side. -/
theorem Sim.bind_left {α β γ : Type} {p : StateM σ α} {q : ChiCircuit.BuildM β}
    {R : α → β → Prop} {p' : α → StateM σ γ} {R' : γ → β → Prop} (h : Sim tr p q R)
    (h' : ∀ a c, R a c → Sim tr (p' a) (Pure.pure c) R') : Sim tr (p >>= p') q R' := by
  rw [← bind_pure q]
  exact h.bind h'

/-- A statement step simulated by a pure value, then the rest. -/
theorem Sim.bind_pure_left {α β γ δ : Type} {p : StateM σ α} {c : β}
    {R : α → β → Prop} {p' : α → StateM σ γ} {q : ChiCircuit.BuildM δ}
    {R' : γ → δ → Prop} (h : Sim tr p (Pure.pure c) R) (h' : ∀ a, R a c → Sim tr (p' a) q R') :
    Sim tr (p >>= p') q R' := by
  intro s
  obtain ⟨h1, h2⟩ := h s
  rw [crun_pure] at h1 h2
  simp only at h1 h2
  rw [srun_bind, h2]
  exact h' _ h1 _

/-- F0b's result mapped. -/
theorem Sim.pure_map {α β γ : Type} {p : StateM σ α} {q : ChiCircuit.BuildM β}
    {R : α → β → Prop} {R' : α → γ → Prop} (f : β → γ) (h : Sim tr p q R)
    (h' : ∀ a c, R a c → R' a (f c)) : Sim tr p (f <$> q) R' := by
  rw [map_eq_pure_bind, ← bind_pure p]
  exact h.bind fun a c hac => Sim.pure (h' a c hac)

end

/-! ## The gates -/

theorem sim_row (x y c : Spec.Membership.Src) :
    SimS bTr (Spec.Membership.Build.row x y c) (ChiCircuit.Builder.row (srcTr x) (srcTr y) (srcTr c)) := by
  intro b
  refine ⟨?_, ?_⟩
  · show ChiCircuit.Src.row (b.rows.map rowTr).size = srcTr (.row b.rows.size)
    simp
  · show (⟨(b.rows.map rowTr).push ⟨srcTr x, srcTr y, srcTr c⟩, b.inputs⟩ : ChiCircuit.Builder) =
      bTr ⟨b.rows.push ⟨x, y, c⟩, b.inputs⟩
    simp [bTr, Array.map_push, rowTr]

/-- The two builders' `input` gates simulate each other. -/
theorem sim_input : SimS bTr Spec.Membership.Build.input ChiCircuit.Builder.input := by
  intro b
  refine ⟨?_, ?_⟩
  · show ChiCircuit.Src.row (b.rows.map rowTr).size = srcTr (.row b.rows.size)
    simp
  · show (⟨(b.rows.map rowTr).push ⟨.row (b.rows.map rowTr).size, .row (b.rows.map rowTr).size,
        .row (b.rows.map rowTr).size⟩, b.inputs.push (b.rows.map rowTr).size⟩ : ChiCircuit.Builder) =
      bTr ⟨b.rows.push ⟨.row b.rows.size, .row b.rows.size, .row b.rows.size⟩,
        b.inputs.push b.rows.size⟩
    simp [bTr, Array.map_push, rowTr]

/-! ## Gadgets on any statement builder -/

/-- `not` on a row that simulates F0b's `row` is F0b's `notG`. -/
theorem sim_notOf {σ : Type} {tr : σ → ChiCircuit.Builder} {row : Spec.Membership.Src → Spec.Membership.Src →
      Spec.Membership.Src → StateM σ Spec.Membership.Src}
    (h : ∀ x y c, SimS tr (row x y c) (ChiCircuit.Builder.row (srcTr x) (srcTr y) (srcTr c)))
    (a : Spec.Membership.Src) : SimS tr (Spec.Membership.Gates.notOf row a) (ChiCircuit.Builder.notG (srcTr a)) := by
  cases a with
  | zero => exact Sim.pure rfl
  | one => exact Sim.pure rfl
  | three => exact h .zero .one .three
  | row r => exact h .zero .one (.row r)
  | free => exact h .zero .one .free

/-- **A statement builder's gadgets `G` simulate F0b's on the XOR `xor`**, through `tr`: its rows and its XORs. -/
structure GatesSim {σ : Type} (tr : σ → ChiCircuit.Builder) (G : Spec.Membership.Gates (StateM σ))
    (xor : ChiCircuit.Src → ChiCircuit.Src → ChiCircuit.BuildM ChiCircuit.Src) : Prop where
  row : ∀ x y c, SimS tr (G.row x y c) (ChiCircuit.Builder.row (srcTr x) (srcTr y) (srcTr c))
  xor : ∀ a b, SimS tr (G.xor a b) (xor (srcTr a) (srcTr b))

namespace GatesSim

variable {σ : Type} {tr : σ → ChiCircuit.Builder} {G : Spec.Membership.Gates (StateM σ)}
  {xor : ChiCircuit.Src → ChiCircuit.Src → ChiCircuit.BuildM ChiCircuit.Src}

/-- The gadgets' `not` is F0b's `notG`. -/
theorem not (h : GatesSim tr G xor) (a : Spec.Membership.Src) :
    SimS tr (G.not a) (ChiCircuit.Builder.notG (srcTr a)) :=
  sim_notOf h.row a

/-- The gadgets' `chi` is F0b's on `xor`. -/
theorem chi (h : GatesSim tr G xor) (a b c : Spec.Membership.Src) :
    SimS tr (G.chi a b c) (ChiCircuit.Builder.chiOf xor (srcTr a) (srcTr b) (srcTr c)) := by
  cases b <;> cases c
  all_goals first
    | exact Sim.pure rfl
    | exact h.xor _ _
    | exact (h.not _).bind fun _ _ h' => h' ▸ h.xor _ _
    | exact h.row _ _ _

end GatesSim

/-- Membership's XOR is F0b's `xorG`. -/
theorem sim_xor (a b : Spec.Membership.Src) :
    SimS bTr (Spec.Membership.Build.xor a b) (ChiCircuit.Builder.xorG (srcTr a) (srcTr b)) := by
  cases a <;> cases b
  all_goals first
    | exact Sim.pure rfl
    | exact sim_notOf sim_row _
    | exact sim_row _ _ _

/-- **Membership's gadgets simulate F0b's**, on `xorG`. -/
theorem gatesSim : GatesSim bTr Spec.Membership.Build.gates ChiCircuit.Builder.xorG := ⟨sim_row, sim_xor⟩

/-- The two builders' `not` gates simulate each other. -/
theorem sim_not (a : Spec.Membership.Src) :
    SimS bTr (Spec.Membership.Build.not a) (ChiCircuit.Builder.notG (srcTr a)) := gatesSim.not a

/-- The two builders' `chi` gates simulate each other. -/
theorem sim_chi (a b c : Spec.Membership.Src) :
    SimS bTr (Spec.Membership.Build.chi a b c) (ChiCircuit.Builder.chiG (srcTr a) (srcTr b) (srcTr c)) :=
  gatesSim.chi a b c

end Membership.F0.ChiBridge

end
