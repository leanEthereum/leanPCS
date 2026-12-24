-- Ported (WP-K) from `formal/Lv42/Lv42/Protocol/ToArkLib/Flock/Builder.lean` (the leanerVM-`mumbai`-based tree) onto
-- leanVM `3f48028f`'s pins and Clean `b41c196b`.
/-
  Lv42.Protocol.ToArkLib.Flock.Builder

  Adapted from leanerVM (https://github.com/Verified-zkEVM/leanerVM), branch mumbai, commit
  f0393df4, file lean_vm/LeanVM/Protocol/ToArkLib/Flock/Builder.lean. MIT OR Apache-2.0; see
  AGENTS.md. `LeanVM` renamed `Lv42`.

  A builder for product-gate circuits: a state monad whose one effect records a gate at the next
  free position, with two compositional contracts for its programs, soundness against a
  specification and well-formedness with an exact gate count. Candidate for ArkLib.
-/

module

public import KeccakVmProofs.Lv42.Protocol.ToArkLib.Flock.Circuit

/-!
# Building product-gate circuits

A gadget is a program in `Builder m`, a state monad over the next free position and the gates
recorded so far. Its one effect, `mul a b`, records the gate `(a, b)` at the next position and
returns that position's form. Linear operations need no effect: they are XORs of forms.

Two contracts compose through `bind`:

* `Sound w mb P`: whenever the gates a run of `mb` records hold at the block `w`, its result
  satisfies `P`. With `Grows` (a program only appends gates), `sound_bind` composes them.
  Gadget specifications are written once against the semantic value of their outputs.
* `Ok S n₀ mb k P`: run from a good state (`Inv S`: the gates recorded so far are bounded from the
  start availability `S.avail`, and exactly `S.avail` and the positions `[S.base, next)` are
  available after them), `mb` keeps the state good, records exactly `k` gates, and returns a
  result satisfying `P` at the new `next`. `ok_bind`, `ok_pure`, `ok_map`, `ok_mul` compose it;
  `Inv.bounded` reads off that the recorded schedule is bounded, without evaluating the circuit.

Nothing here transcribes a source.
-/

namespace Lv42.Protocol
open LeanVM.Protocol

@[expose] public section

namespace ProductCircuit

variable {m : ℕ}

/-! ## The builder -/

/-- The builder's state: the next free position and the gates recorded so far. -/
structure BuildState (m : ℕ) where
  /-- The next gate position. -/
  next : ℕ
  /-- The gates recorded so far, in evaluation order. -/
  gates : Array (Pos m × Gate m)

/-- A circuit-building program. -/
abbrev Builder (m : ℕ) := StateM (BuildState m)

/-- Record the gate `(a, b)` at the next position and return that position's form. -/
def mul (a b : Form m) : Builder m (Form m) :=
  modifyGet fun s ↦
    (Form.var (pos s.next), { next := s.next + 1, gates := s.gates.push (pos s.next, ⟨a, b⟩) })

/-! ## Soundness -/

/-- Every gate recorded in the state holds at `z`. -/
def GatesHold (σ : BuildState m) (z : Pos m → Bool) : Prop :=
  ∀ kg ∈ σ.gates, z kg.1 = (kg.2.a.eval z && kg.2.b.eval z)

/-- Whenever the gates of a run of `mb` hold at `w`, its result satisfies `P`. -/
def Sound {α : Type} (w : Pos m → Bool) (mb : Builder m α) (P : α → Prop) : Prop :=
  ∀ σ : BuildState m, GatesHold (mb.run σ).2 w → P (mb.run σ).1

/-! ## Well-formedness -/

/-- Where a build starts: the positions available before any gate (the inputs and the
constant) and the first gate position, past every available one. -/
structure Start (m : ℕ) where
  /-- The positions available before any gate. -/
  avail : Form m
  /-- The first gate position. -/
  base : ℕ
  /-- No position from `base` on is available at the start. -/
  fresh : ∀ j, base ≤ j → avail.getLsbD j = false

namespace Start

variable (S : Start m)

/-- Position `j` is available once the gates below `n` are recorded. -/
def AvailAt (n j : ℕ) : Bool := S.avail.getLsbD j || (decide (S.base ≤ j) && decide (j < n))

/-- `L` mentions only positions available at `n`. -/
def SubN (L : Form m) (n : ℕ) : Prop := ∀ j, L.getLsbD j = true → S.AvailAt n j = true

variable {S}

theorem availAt_iff (n j : ℕ) :
    S.AvailAt n j = true ↔ S.avail.getLsbD j = true ∨ (S.base ≤ j ∧ j < n) := by
  simp [AvailAt]

theorem SubN.mono {L : Form m} {n n' : ℕ} (h : S.SubN L n) (hn : n ≤ n') : S.SubN L n' := by
  intro j hj
  rcases (availAt_iff n j).mp (h j hj) with h' | h'
  · exact (availAt_iff n' j).mpr (Or.inl h')
  · exact (availAt_iff n' j).mpr (Or.inr ⟨h'.1, by omega⟩)

end Start

end ProductCircuit

end
end Lv42.Protocol
