-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import LeanPCS.Spec.Mldsa.Circuit.Gb
public import Membership.F0.Chi.BridgeLoops
public import Mldsa.Shake.Gadgets

open LeanPCS

@[expose] public section

/-!
# The Statement's gadgets and the proofs' builder, step by step: the simulation

The Statement's ML-DSA circuit (`Spec.Mldsa.Circuit`, `GbM`: a state `Gb` of rows from row `8` on, bit rows,
equalities, caches) and the proofs' builder (`Membership.F0.ChiCircuit.BuildM`, a state of rows from row `0`, the
anchors idle, and input rows), in which `Mldsa.Shake` (membership's `xorG`, `chiG`, `keccakF`; `Gb.shake256`) states
what the rows compute. `gTr` reads a `Gb` as a builder: the `8` idle anchors, then its rows read by `rowTr`, its
bit rows as the inputs (what `Gb::finish` replays). **`SimG p q R`** is membership's simulation
(`Membership.F0.ChiBridge.Sim`) through `gTr`: run from any `Gb`, `p` and `q` (from `gTr g`) end in states related by
`gTr` and with results related by `R`; its composition and loops are membership's. The rows are simulated (`sim_row`,
`sim_require`), so `gatesSim`: `Gb.gates` simulates membership's gadgets, `not`, `xor`, `chi` and Keccak-f[1600]
(`Membership.F0.ChiBridge.GatesSim`).
-/

namespace Mldsa.Circuit

open Membership.F0
open Membership.F0.ChiBridge (srcTr rowTr Sim SimS srun GatesSim)
open LeanPCS.Spec.Mldsa.Circuit (Gb GbM)

/-! ## Reading a `Gb` as a builder -/

/-- A `Gb` as the proofs' builder: the idle anchors, then its rows read by `rowTr`; its bit rows the inputs. -/
def gTr (g : Gb) : ChiCircuit.Builder :=
  ⟨Array.replicate ChiCircuit.publicRows ChiCircuit.Row.idle ++ g.rows.map rowTr, g.bitRows⟩

/-- The builder's rows count is the `Gb`'s next row. -/
theorem gTr_size (g : Gb) : (gTr g).rows.size = Spec.Membership.publicRows + g.rows.size := by
  simp [gTr, ChiCircuit.publicRows, Spec.Membership.publicRows, Spec.Membership.publicWords]

/-- Run a gadget from a `Gb`. -/
abbrev grun {α : Type} (p : GbM α) (g : Gb) : α × Gb := srun p g

/-- **`q` simulates `p`**: from every `Gb`, the run of `q` from `gTr g` ends in `gTr` of the run of `p`'s state, the
two results related by `R`. -/
abbrev SimG {α β : Type} (p : GbM α) (q : ChiCircuit.BuildM β) (R : α → β → Prop) : Prop := Sim gTr p q R

/-! ## The gadgets -/

/-- `Gb.row` is the builder's `row`. -/
theorem sim_row (x y c : Spec.Membership.Src) :
    SimS gTr (Gb.row x y c) (ChiCircuit.Builder.row (srcTr x) (srcTr y) (srcTr c)) := by
  intro g
  refine ⟨?_, ?_⟩
  · show ChiCircuit.Src.row (gTr g).rows.size = srcTr (.row (Spec.Membership.publicRows + g.rows.size))
    rw [gTr_size]
    rfl
  · show (⟨(gTr g).rows.push ⟨srcTr x, srcTr y, srcTr c⟩, g.bitRows⟩ : ChiCircuit.Builder) =
      gTr { g with rows := g.rows.push ⟨x, y, c⟩ }
    simp [gTr, Array.map_push, rowTr, Array.push_append]

/-- **`Gb`'s gadgets simulate membership's**: its rows do. -/
theorem gatesSim : GatesSim gTr Gb.gates := ⟨sim_row⟩

/-- `Gb.require` changes no row: it is `pure ()`. -/
theorem sim_require (b : Bool) : SimG (Gb.require b) (Pure.pure ()) fun _ _ => True := by
  intro g
  refine ⟨trivial, ?_⟩
  unfold Gb.require
  cases b <;> rfl

end Mldsa.Circuit

end
