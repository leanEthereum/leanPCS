-- New here: the bus of the honest run, as lists of padded tuples.
module

public import Pi1.Complete.Core.Rel.TraceFacts
public import Pi1.Complete.Core.Trace.Facts

/-!
# The bus along the run

The tuples a run of `traceRun` puts on the bus, each padded to the bus's sixteen entries (`pad16`):

* **a row's tuples** (`rowTuples`): its table's push or pull forms evaluated on the row;
* **the rows' tuples** (`sideOf`): every table's rows, table by table;
* **the boundary** (`boundary`): the current state's tuple, every memory word's tuple with its current count `g^k`
  (`memList`, `k` its reads so far), every instruction's with its current count (`bcList`).

The bus balances along the run as `sideOf s push ++ boundary s₀ ~ sideOf s pull ++ boundary s` (`Inv`): each row
pulls what the boundary holds and pushes what replaces it.
-/

@[expose] public section

namespace Pi1.Complete.Core.Trace.Bus

open LeanVM.Parameters Spec.KeccakVm Spec.Pi1 Spec.Pi1.Prover Pi1.Complete.Core

/-- The state tuple at `(pc, fp)`, padded. -/
def stT (pc fp : K) : List E := pad16 [sepState, ofK pc, ofK fp]

/-- A memory word's tuple: its address, its count, its three limbs, padded. -/
def mtT (a c : K) (v : E) : List E := pad16 [sepMem, ofK a, ofK c, ofK v.c0, ofK v.c1, ofK v.c2]

/-- Instruction `i`'s tuple with count `c`, padded. -/
def btT (program : Program) (i : ℕ) (c : K) : List E := pad16 (bytecodeTuple program i c)

/-- Every memory word's tuple with its current count. -/
def memList (memory : Array E) (reads : Array ℕ) : List (List E) :=
  (List.range reads.size).map fun i ↦ mtT (g ^ i) (g ^ reads.getD i 0) (memory.getD i 0)

/-- Every instruction's tuple with its current count. -/
def bcList (program : Program) (reads : Array ℕ) : List (List E) :=
  (List.range reads.size).map fun i ↦ btT program i (g ^ reads.getD i 0)

/-- **The boundary** of a run's state: its state's tuple, the memory's and the instructions' current tuples. -/
def boundary (env : TraceEnv) (s : TraceState) : List (List E) :=
  stT s.pc s.fp :: (memList env.memory s.memoryReads ++ bcList env.program s.bytecodeReads)

/-- **A row's tuples** of one side, padded. -/
def rowTuples (t : ℕ) (side : Flushes → List (List Form)) (row : Array K) : List (List E) :=
  (side (tables.getD t default).flushes).map fun tup ↦ pad16 (tupleAt tup fun c ↦ ofK (row.getD c 0))

/-- **The rows' tuples** of one side, table by table. -/
def sideOf (s : TraceState) (side : Flushes → List (List Form)) : List (List E) :=
  (List.range nTables).flatMap fun t ↦ (s.rows.getD t #[]).toList.flatMap (rowTuples t side)

/-- **The bus balances so far** from the start `s₀`. -/
def Inv (env : TraceEnv) (s₀ s : TraceState) : Prop :=
  (sideOf s (·.push) ++ boundary env s₀).Perm (sideOf s (·.pull) ++ boundary env s)

/-- What the reads `out` of the addresses `addrs` push: each word with its count times `g`. -/
def memPush (addrs : List K) (out : List (E × K)) : List (List E) :=
  (addrs.zip out).map fun (a, v, c) ↦ mtT a (g * c) v

/-- What the reads `out` of the addresses `addrs` pull: each word with its count. -/
def memPull (addrs : List K) (out : List (E × K)) : List (List E) :=
  (addrs.zip out).map fun (a, v, c) ↦ mtT a c v

end Pi1.Complete.Core.Trace.Bus

end
