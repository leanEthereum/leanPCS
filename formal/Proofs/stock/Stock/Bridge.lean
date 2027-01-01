module

public import Stock.Realization

/-! # The stock extractor and prover for a fixed chain program

The chain's input is the stock public input of its four little-endian lanes, and the chain's
execution is the stock execution with the same memory and step count.
-/

open LeanPCS

@[expose] public noncomputable section

namespace Stock
open Spec Spec.LeanIsa Security Security.Middle
open Image.LeanVM (StraightLineExtractor)
open Image.LeanVM.Semantics (PublicInput)

abbrev Trace := Image.LeanVM.Semantics.Execution

def lanes (i : Input) : PublicInput :=
  PublicInput.mk fun j ↦ Field.K.ofLane (digest i)[j]

def trace (p : LeanIsaProgram) (e : Middle.Execution) : Trace p :=
  Image.LeanVM.Semantics.Execution.mk e.logMemory e.memory e.steps

def execution {p : LeanIsaProgram} (e : Trace p) : Middle.Execution :=
  ⟨e.logMemorySize, e.memory, e.stepCount⟩

/-- The extractor uses the whole adversary log in its original order. -/
def fromExtractor (E : StraightLineExtractor) (p : LeanIsaProgram) : StockExtractor :=
  fun i log u ↦ (E p (lanes i) log u).map execution

/-- The stock prover at the four little-endian lanes of the frame input. -/
def prover : StockProver := fun perm p i e rate ↦
  Image.LeanVM.Prover.prove perm p (lanes i) (trace p e) rate

/-- The pinned extractor for the fixed program, with the log supplied by the chain. -/
def extractor (p : LeanIsaProgram) : StockExtractor :=
  fromExtractor Image.Stock.Reference.extract p

end Stock
end
