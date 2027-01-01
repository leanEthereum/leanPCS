-- New here: the bus draw bound to the honest trace, from the recorded honest calls and the tree's binding.
module

public import Pi1.Complete.Bad.Bus.Draw
public import Pi1.Complete.Core.Trace.Sizes
public import Pi1.Complete.Glue.Stages
public import Pi1.Complete.Core.Trace.Honest

/-!
# The bus draw bound to the honest trace

**What the edges bind a bus message to** at a deployment (`bind`): a trace of well-shaped sizes (`Sized`) whose row
counts are the message's (`busCounts`) and whose `C1` commitment is recorded in the edges with the message's root
(`TreeIn`: every call of the commitment's tree at the edges' function is an edge's input, and its root is the
message's bytes `64 … 104`, `busRoot`): `Bound`; at the deployment's memory and bytecode sizes, `BoundAt`; `bind`
picks one, if any.

The two statements on the edges the binding uses (`Bus.Keyed`'s `busBound_of`, with `Bus.Unique`'s
`treeUniqueKeyed`):

* **`HonestRecorded`**: on every outcome in scope, the honest run's calls at the final edges' function are edges: those
  of `C1`'s tree and the bus draw's (the run's forward calls are recorded);
* **`TreeOrdered`** (deterministic, on the edges): a commitment recorded in the edges up to the bus draw's edge is
  recorded in the edges older than it, unless an edge confuses a digest or a capacity (`BindColl`).
-/

@[expose] public section

namespace Pi1.Complete.Bad

open OracleComp OracleSpec Common Spec.LeanPcs LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanVM.Semantics
  LeanVM.Arithmetization LeanPcs.Protocol LeanPcs.Field LeanVM.Protocol
open LeanPcs hiding ladder
open Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Security.Pi1 LeanPcs.Complete Pi1.Complete.Glue

/-! ## The calls of `C1`'s commitment -/

/-- The permutation at `g`, each input logged. -/
def logPerm (g : KeccakState → KeccakState) (x : KeccakState) : StateM (List KeccakState) KeccakState := do
  modify (x :: ·)
  pure (g x)

/-- **The calls of leanPCS's tree of `words` at `g`**: the inputs of its leaves' and nodes' hashes (`buildTreeM`), in
the commitment. -/
def treeCalls (g : KeccakState → KeccakState) (shape : Spec.LeanPcs.Shape) (words : Vector K (2 ^ shape.n)) :
    List KeccakState :=
  match ladder shape.n shape.logInvRate with
  | some (first :: _) =>
    ((Spec.LeanPcs.Prover.buildTreeM (M := StateM (List KeccakState)) (logPerm g)
      (LeanVM.Protocol.Verifier.levelHeight shape.n first.whir)
      (LeanVM.Prover.stackWordFast shape.n shape.logInvRate shape.lanes words.toArray)).run []).2
  | _ => []

/-- **A trace's `C1` commitment recorded in the edges, with a root**: every call of the commitment's tree at the
edges' function is an edge's input, and the commitment's root has the given bytes. -/
def TreeIn (E : PermutationEdges KeccakState) (T : Trace) (root : Bytes) : Prop :=
  (∀ c ∈ treeCalls (gOf E) (c1Shape T.shape) (c1Words T (qflockOf T)), ∃ y, forwardLookup E c = some y) ∧
    ∃ c, Id.run (Spec.LeanPcs.Prover.commit (M := Id) (gOf E) (c1Shape T.shape) (c1Words T (qflockOf T))) = some c ∧
      Spec.LeanPcs.digestBytes c.commitment.root = root

/-- **A trace of well-shaped sizes**: a valid shape, six tables of their widths, `2^height` rows a column, the memory's
four columns and the bytecode's final counts at their sizes (`Core.TraceFacts`' sizes). -/
def Sized (T : Trace) : Prop :=
  T.shape.validate = true ∧ T.tables.size = nTables ∧
    (∀ t < nTables, (T.tables.getD t #[]).size = (KeccakVm.tables.getD t default).width) ∧
    (∀ t < nTables, ∀ c < (KeccakVm.tables.getD t default).width,
      ((T.tables.getD t #[]).getD c #[]).size = 2 ^ T.shape.heights.getD t 0) ∧
    (T.memory.size = 4 ∧ ∀ k < 4, (T.memory.getD k #[]).size = 2 ^ T.shape.logMemory) ∧
    T.bytecodeFinal.size = 2 ^ T.shape.logBytecode

/-- The bus message's row counts: bytes `40 … 64`. -/
def busCounts (msg : Bytes) : Bytes := (msg.drop 40).take 24

/-- **A trace bound to a bus message by the edges.** -/
def Bound (E : PermutationEdges KeccakState) (msg : Bytes) (T : Trace) : Prop :=
  Sized T ∧ countsBytes T.shape.tableRows = busCounts msg ∧ TreeIn E T (busRoot msg)

/-- **A trace bound to a bus message at a deployment's sizes**: bound (`Bound`), its memory and bytecode sizes the
deployment's (the bus message carries the row counts and `C1`'s root, not these), `C1`'s shape valid, the sizes of at
most `31` variables. -/
def BoundAt (d : Security.Pi1.Deployment) (E : PermutationEdges KeccakState) (msg : Bytes) (T : Trace) : Prop :=
  Bound E msg T ∧ T.shape.logMemory = d.shape.logMemory ∧ T.shape.logBytecode = d.shape.logBytecode ∧
    (c1Shape T.shape).Valid ∧ T.shape.logMemory ≤ 31 ∧ T.shape.logBytecode ≤ 31

open Classical in
/-- **The trace the edges bind a bus message to** at a deployment: one bound to it at its sizes, if any. -/
noncomputable def bind (d : Security.Pi1.Deployment) (E : PermutationEdges KeccakState) (msg : Bytes) : Option Trace :=
  if h : ∃ T, BoundAt d E msg T then some (Classical.choose h) else none

/-! ## The two statements -/

/-- **The honest calls are recorded**: on every outcome in scope, the calls of `C1`'s tree at the final edges' function
and the bus draw's call are edges. -/
def HonestRecorded : Prop :=
  ∀ deployment : Security.Pi1.Deployment, deployment.shape ∈ shapes →
    ∀ (adversary : Security.Pi1.CompletenessAdversary) (Q : Nat),
    Within adversary Q → Q < 2 ^ 200 → ∀ r ∈ support (simI deployment adversary),
      r.1.choice.Valid deployment → ∀ trace c1 f seed, traceAt deployment r.1.choice = some trace →
        startAt (gOf r.2) deployment r.1.choice trace = some (c1, f, seed) →
          (∀ c ∈ treeCalls (gOf r.2) (c1Shape trace.shape) (c1Words trace (qflockOf trace)),
            ∃ y, forwardLookup r.2 c = some y) ∧
          ∃ y, forwardLookup r.2 (blockOf (busMsg seed trace c1.commitment)) = some y

/-- **The tree before the bus draw**: a commitment recorded in the edges up to the bus draw's edge, with the bus
message's root, is recorded in the edges older than it, unless an edge confuses a digest or a capacity. -/
def TreeOrdered : Prop :=
  ∀ (A E' : PermutationEdges KeccakState) (x y : KeccakState) (T : Trace) (msg : Bytes),
    msg.length = 104 → x = blockOf msg → TreeIn (A ++ (x, y) :: E') T (busRoot msg) →
      SomeBad BindColl (A ++ (x, y) :: E') ∨ TreeIn E' T (busRoot msg)

/-! ## The pieces -/

/-- **An edge found forward splits the edges** at it. -/
theorem split_of_forwardLookup : ∀ (F : PermutationEdges KeccakState) (x y : KeccakState),
    forwardLookup F x = some y → ∃ A E', F = A ++ (x, y) :: E'
  | [], _, _, h => by simp [forwardLookup] at h
  | (a, b) :: F, x, y, h => by
    simp only [forwardLookup] at h
    split_ifs at h with hax
    · cases h
      exact ⟨[], F, by rw [hax]; rfl⟩
    · obtain ⟨A, E', hF⟩ := split_of_forwardLookup F x y h
      exact ⟨(a, b) :: A, E', by rw [hF]; rfl⟩

/-- **A bad edge among older edges is a bad edge.** -/
theorem someBad_append_cons {B : EdgeBad} (e : KeccakState × KeccakState) {E' : PermutationEdges KeccakState}
    (h : SomeBad B E') : ∀ A : PermutationEdges KeccakState, SomeBad B (A ++ e :: E')
  | [] => Or.inr h
  | (_, _) :: A => Or.inr (someBad_append_cons e h A)

/-- The first `n` bytes of a padded block are the message's, for a message of `n < 136` bytes. -/
theorem modify_of_length_le {α : Type} {l : List α} {n : ℕ} (f : α → α) (h : l.length ≤ n) : l.modify n f = l :=
  List.ext_getElem (by simp) fun i h1 _ ↦ by
    simp only [List.length_modify] at h1
    rw [List.getElem_modify]
    split_ifs with hn
    · omega
    · rfl

/-- The first `data.length` bytes of a short message's padded block are the message. -/
theorem take_padBlock {data : Bytes} (h : data.length < rate) :
    (Spec.Chain.spongePadBlock Spec.Chain.chainDomain data).take data.length = data := by
  unfold Spec.Chain.spongePadBlock Spec.Chain.chainDomain
  rw [List.take_modify, List.take_modify, List.take_left' rfl, modify_of_length_le _ le_rfl,
    modify_of_length_le _ (by have : rate = 136 := rfl; omega)]

/-- The lanes of a one-block message's input: its padded block's, on the rate. -/
theorem lane_blockOf (data : Bytes) (i : ℕ) (hi : i < 17) :
    LeanVM.Semantics.Keccak.lane (blockOf data) i =
      littleEndianLane (Spec.Chain.spongePadBlock Spec.Chain.chainDomain data) i := by
  unfold blockOf LeanVM.Semantics.Keccak.lane
  generalize Spec.Chain.spongePadBlock Spec.Chain.chainDomain data = pb
  simp [hi, show i < 25 by omega]

/-- **The rate of a one-block chain input** is its message's padded block. -/
theorem rateBytes_blockOf {data : Bytes} (h : data.length < rate) :
    Spec.rateBytes (blockOf data) = Spec.Chain.spongePadBlock Spec.Chain.chainDomain data := by
  have hlen : (Spec.Chain.spongePadBlock Spec.Chain.chainDomain data).length = 8 * 17 := by
    unfold Spec.Chain.spongePadBlock Spec.Chain.chainDomain
    simp only [List.length_modify, List.length_append, List.length_replicate]
    have hr : rate = 136 := rfl
    omega
  have h1 : (List.range 17).map (LeanVM.Semantics.Keccak.lane (blockOf data)) =
      List.ofFn fun i : Fin 17 ↦ littleEndianLane (Spec.Chain.spongePadBlock Spec.Chain.chainDomain data) i := by
    refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact lane_blockOf data i (by simpa using h1)
  have h2 : Spec.rateBytes (blockOf data) =
      LeanVM.RpmVcv.lanesBytes ((List.range 17).map (LeanVM.Semantics.Keccak.lane (blockOf data))) := by
    unfold Spec.rateBytes LeanVM.RpmVcv.lanesBytes
    rw [List.flatMap_map]
  rw [h2, h1, LeanVM.RpmVcv.lanesBytes_ofFn_leLane _ _ hlen]

/-- **The rate of a one-block message's input holds the message**: its first `n` bytes. -/
theorem blockData_blockOf {data : Bytes} (h : data.length < rate) :
    blockData data.length (blockOf data) = data := by
  rw [blockData, rateBytes_blockOf h, take_padBlock h]

/-- **The bus message's root**: bytes `64 … 104` are `C1`'s root. -/
theorem busRoot_busMsg {seed : Bytes} (hs : seed.length = stateBytes) {trace : Trace}
    (hr : trace.shape.tableRows.length = 6) (c1 : Spec.LeanPcs.Commitment) :
    busRoot (busMsg seed trace c1) = Spec.LeanPcs.digestBytes c1.root := by
  have hc : (seed ++ countsBytes trace.shape.tableRows).length = 64 := by
    rw [List.length_append, hs, length_countsBytes, hr]
  have e : busMsg seed trace c1 = (seed ++ countsBytes trace.shape.tableRows) ++
      Spec.LeanPcs.digestBytes c1.root := by simp [busMsg]
  rw [busRoot, e, List.drop_left' hc, List.take_of_length_le (le_of_eq (Pi1.Bytes.length_digestBytes _))]

/-- **The bus message's row counts**: bytes `40 … 64`. -/
theorem busCounts_busMsg {seed : Bytes} (hs : seed.length = stateBytes) {trace : Trace}
    (hr : trace.shape.tableRows.length = 6) (c1 : Spec.LeanPcs.Commitment) :
    busCounts (busMsg seed trace c1) = countsBytes trace.shape.tableRows := by
  have hcl : (countsBytes trace.shape.tableRows).length = 24 := by rw [length_countsBytes, hr]
  have e : busMsg seed trace c1 = seed ++ (countsBytes trace.shape.tableRows ++
      Spec.LeanPcs.digestBytes c1.root) := by simp [busMsg]
  rw [busCounts, e, List.drop_left' hs, List.take_left' hcl]

/-- The first two of four challenges. -/
theorem chalsOfState_two (y : KeccakState) :
    chalsOfState 2 y = [(chalsOfState 4 y).getD 0 0, (chalsOfState 4 y).getD 1 0] := by
  simp [chalsOfState, List.range_succ]

/-- The honest trace's sizes. -/
theorem sized_of_facts {T : Trace} {program : Spec.KeccakVm.Program} {publicInput : Bytes}
    (h : Core.TraceFacts T program publicInput) : Sized T :=
  ⟨h.valid, h.tables_size, h.table_width, h.column_size, h.memory_size, h.bytecodeFinal_size⟩

end Pi1.Complete.Bad

end
