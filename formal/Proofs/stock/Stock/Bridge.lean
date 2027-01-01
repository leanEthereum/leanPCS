module

public import Security.Middle.Honest
public import Stock.Reference

/-! # The stock extractor and prover for a fixed chain program

The chain's input is the stock public input of its four little-endian lanes, and the chain's
execution is the stock execution with the same memory and step count.
-/

@[expose] public noncomputable section

namespace Stock
open Spec LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization Security Security.Pi1
open LeanVM (bytecodeWords)
open LeanVM (StraightLineExtractor)
open LeanVM.Semantics (PublicInput)

abbrev Trace := LeanVM.Semantics.Execution

def lanes (i : Input) : PublicInput :=
  PublicInput.mk fun j ↦ LeanVM.Parameters.K.ofLane (digest i)[j]

def trace (p : LeanIsaProgram) (e : Pi1.Execution) : Trace p :=
  LeanVM.Semantics.Execution.mk e.logMemory e.memory e.steps

def execution {p : LeanIsaProgram} (e : Trace p) : Pi1.Execution :=
  ⟨e.logMemorySize, e.memory, e.stepCount⟩

/-- The extractor uses the whole adversary log in its original order. -/
def fromExtractor (E : StraightLineExtractor) (p : LeanIsaProgram) : StockExtractor :=
  fun i log u ↦ (E p (lanes i) log u).map execution

/-- The stock prover at the four little-endian lanes of the frame input. -/
def prover : StockProver := fun perm p i e rate ↦
  LeanVM.Prover.prove perm p (lanes i) (trace p e) rate

/-- The pinned extractor for the fixed program, with the log supplied by the chain. -/
def extractor (p : LeanIsaProgram) : StockExtractor :=
  fromExtractor Stock.Reference.extract p

end Stock
end
