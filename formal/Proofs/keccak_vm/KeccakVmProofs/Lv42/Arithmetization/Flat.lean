-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. The tables, the ensemble and its witness are Clean
-- `42fe4b26`'s (`Clean/Air/FlatComponent.lean`, `Clean/Air/FlatEnsemble.lean`, MIT, Copyright (c) 2024-2025
-- zkSecurity, LLC), which the arithmetization was written against, restated over Clean `b41c196b`'s components.
module

public import KeccakVmProofs.Lv42.Arithmetization.Channels
public import Clean.Air.FlatComponent

/-!
# Tables of rows and an ensemble's witness

The arithmetization reads a witness as Clean `42fe4b26` did: a list of tables, each a component's rows with one
prover data, and the verifier run once on the public input as one more table. Clean `b41c196b`'s own tables and
ensembles carry the prover's witness generation (fixed columns, prover data derived from the rows), which no
statement here reads; so they are restated here, over its components:

* `component c`: the component of a row circuit (its witness generation a placeholder that answers nothing:
  the rows are the prover's, never generated here);
* `Table`: a component, a width, rows of that width and the prover data; its `environment`, `interactions`,
  `Constraints`;
* `Ensemble`: the components, the channels and the verifier (a circuit on the public input, `localLength = 0`);
  `EnsembleWitness`: one table per component, all with the witness's data, and the public input;
  `verifierTable` (the verifier's one row, the public input), `allTables`, `interactions`, `Constraints`.
-/

@[expose] public section

namespace Lv42.Flat

open LeanVM.Parameters hiding Opcode minLogMem maxLogMem maxLogBytecode
open Lv42.Arithmetization
open Air.Flat (Component)

/-- The component of a row circuit. Its witness generation answers no message (its guard is false) and is never
run: the rows are the prover's. -/
abbrev component {Row Out : TypeMap} [ProvableType Row] [ProvableType Out] (c : GeneralFormalCircuit K Row Out) :
    Component K where
  circuit := c
  generation := .demand
    { channel := StatePush
      trigger := .push
      guard := fun _ ↦ .false
      input := fun _ ↦ pure (fromElements (Vector.replicate _ (.witness (.const 0)))) }
  Assumptions := c.Assumptions
  circuit_assumptions_of_assumptions _ _ _ _ _ h := h

@[simp, circuit_norm] theorem component_circuit {Row Out : TypeMap} [ProvableType Row] [ProvableType Out]
    (c : GeneralFormalCircuit K Row Out) : (component c).circuit = c := rfl

/-- The row operations of a row circuit's component: its main on the row's variables. -/
@[circuit_norm] theorem rowOperations_component {Row Out : TypeMap} [ProvableType Row] [ProvableType Out]
    (c : GeneralFormalCircuit K Row Out) :
    (component c).rowOperations = (c.main (varFromOffset Row 0)).operations (size Row) := rfl

variable {F : Type} [FiniteField F]

/-- Concrete rows of one width and prover data for one component. -/
structure Table (F : Type) [FiniteField F] where
  component : Component F
  width : ℕ
  table : List (Array F)
  data : ProverData F
  uniform_width : ∀ row ∈ table, row.size = width

namespace Table

/-- The environment of a row: its cells, then zeros, with the table's data. -/
def environment (table : Table F) (row : Array F) : Environment F :=
  Environment.fromArray row table.data

/-- Every row's constraints hold. -/
def Constraints (table : Table F) : Prop :=
  ∀ row ∈ table.table, table.component.operations.ConstraintsHold (table.environment row)

/-- Every row meets its circuit's assumptions. -/
def Assumptions (table : Table F) : Prop :=
  ∀ row ∈ table.table, table.component.CircuitAssumptions (table.environment row)

/-- The interactions of every row, in order. -/
def interactions (table : Table F) : List (Interaction F) :=
  table.table.flatMap fun row ↦ table.component.operations.interactionValues (table.environment row)

end Table

variable {PublicIO : TypeMap} [ProvableType PublicIO]

/-- An ensemble: its components, its channels, and the verifier, a circuit on the public input. -/
structure Ensemble (PublicIO : TypeMap) [ProvableType PublicIO] where
  tables : List (Component K)
  channels : List (RawChannel K)
  verifier : GeneralFormalCircuit K PublicIO unit

namespace Ensemble

/-- The verifier as a component. -/
def verifierTable (ens : Ensemble PublicIO) : Component K := component ens.verifier

/-- The verifier's component and the components. -/
def allTables (ens : Ensemble PublicIO) : List (Component K) := ens.verifierTable :: ens.tables

end Ensemble

/-- A witness of an ensemble: one table per component, in order, all with the witness's data, and the public
input. -/
structure EnsembleWitness (ens : Ensemble PublicIO) where
  tables : List (Table K)
  data : ProverData K
  publicInput : PublicIO K
  same_length : ens.tables.length = tables.length
  same_circuits : ∀ i (hi : i < ens.tables.length), ens.tables[i] = tables[i].component
  same_data : ∀ table ∈ tables, table.data = data

namespace EnsembleWitness

variable {ens : Ensemble PublicIO}

/-- The verifier's table: one row, the public input. -/
def verifierTable (w : EnsembleWitness ens) : Table K where
  component := ens.verifierTable
  width := size PublicIO
  table := [w.publicInput |> toElements |>.toArray]
  data := w.data
  uniform_width := by simp

/-- The verifier's table and the components' tables. -/
def allTables (w : EnsembleWitness ens) : List (Table K) := w.verifierTable :: w.tables

/-- Every table's constraints hold, the verifier's included. -/
def Constraints (w : EnsembleWitness ens) : Prop := ∀ table ∈ w.allTables, table.Constraints

/-- Every table meets its circuit's assumptions, the verifier's included. -/
def Assumptions (w : EnsembleWitness ens) : Prop := ∀ table ∈ w.allTables, table.Assumptions

/-- The interactions of every table, the verifier's first. -/
def interactions (w : EnsembleWitness ens) : List (Interaction K) :=
  w.allTables.flatMap fun table ↦ table.interactions

/-- A table of the witness is among all its tables. -/
theorem mem_allTables_of_mem_tables (w : EnsembleWitness ens) {table : Table K} (h : table ∈ w.tables) :
    table ∈ w.allTables := List.mem_cons_of_mem _ h

/-- The component of a table of the witness is a component of the ensemble. -/
theorem mem_allTables_component_of_mem_allTables {w : EnsembleWitness ens} {table : Table K}
    (h : table ∈ w.allTables) : table.component ∈ ens.allTables := by
  rcases List.mem_cons.mp h with rfl | h
  · exact List.mem_cons_self
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    exact List.mem_cons_of_mem _ (w.same_circuits i (w.same_length ▸ hi) ▸ List.getElem_mem _)

/-- The verifier's table has one row, the public input's elements. -/
@[simp] theorem verifierTable_table (w : EnsembleWitness ens) :
    w.verifierTable.table = [w.publicInput |> toElements |>.toArray] := rfl

@[simp] theorem verifierTable_component (w : EnsembleWitness ens) :
    w.verifierTable.component = ens.verifierTable := rfl

end EnsembleWitness

end Lv42.Flat

end
