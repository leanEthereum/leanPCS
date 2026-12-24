-- New here: the bus draw bound to the honest trace, from the recorded honest calls and the tree's binding.
module

public import Pi1.Complete.Bad.Bus.Draw
public import Pi1.Complete.Glue.Prefix.Sizes
public import Pi1.Complete.Glue.Stages
public import Pi1.Complete.Core.Trace.Honest

/-!
# The bus draw bound to the honest trace

**What the edges bind a bus message to** (`bind`): a trace of well-shaped sizes (`Sized`) whose row counts are the
message's (`busCounts`) and whose `C1` commitment is recorded in the edges with the message's root (`TreeIn`: every
call of leanPCS's commitment at the edges' function is an edge's input, and its root is the message's bytes `56 … 96`,
`busRoot`): `Bound`; `bind` picks one, if any.

**`busBound_of`**: `BusBound bind (fun _ ↦ BindColl)` from three statements:

* **`HonestRecorded`**: on every outcome in scope, the honest run's calls at the final edges' function are edges: those
  of `C1`'s tree and the bus draw's (the run's forward calls are recorded);
* **`TreeOrdered`** (deterministic, on the edges): a commitment recorded in the edges up to the bus draw's edge is
  recorded in the edges older than it, unless an edge confuses a digest or a capacity (`BindColl`);
* **`TreeUnique`** (deterministic): two traces bound to one message have the same degenerate `β`s (`betaPairs`), unless
  an edge confuses a digest or a capacity.
-/

@[expose] public section

namespace Pi1.Complete.Bad

open OracleComp OracleSpec Common LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
  LeanVM.Protocol.KeccakHash
open Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Security.Pi1 LeanPcs LeanPcs.Complete Pi1.Complete.Glue

/-! ## The calls of `C1`'s commitment -/

/-- The permutation at `g`, each input logged. -/
def logPerm (g : KeccakState → KeccakState) (x : KeccakState) : StateM (List KeccakState) KeccakState := do
  modify (x :: ·)
  pure (g x)

/-- **The calls of leanPCS's tree of `words` at `g`**: the inputs of its leaves' and nodes' hashes (`buildTreeM`), in
the commitment (not those of its out-of-domain point, which follow the root). -/
def treeCalls (g : KeccakState → KeccakState) (shape : LeanPcs.Shape) (words : Vector K (2 ^ shape.n)) :
    List KeccakState :=
  match ladder shape.n shape.logInvRate with
  | some (first :: _) =>
    ((LeanPcs.Prover.buildTreeM (M := StateM (List KeccakState)) (logPerm g)
      (LeanVM.Protocol.Verifier.levelHeight shape.n first.whir)
      (LeanVM.Prover.stackWordFast shape.n shape.logInvRate words.toArray)).run []).2
  | _ => []

/-- **A trace's `C1` commitment recorded in the edges, with a root**: every call of the commitment's tree at the
edges' function is an edge's input, and the commitment's root has the given bytes. -/
def TreeIn (E : PermutationEdges KeccakState) (T : Trace) (root : Bytes) : Prop :=
  (∀ c ∈ treeCalls (gOf E) (c1Shape T.shape) (c1Words T (qflockOf T)), ∃ y, forwardLookup E c = some y) ∧
    ∃ c, Id.run (LeanPcs.Prover.commit (M := Id) (gOf E) (c1Shape T.shape) (c1Words T (qflockOf T))) = some c ∧
      LeanPcs.digestBytes c.commitment.root = root

/-- **A trace of well-shaped sizes**: a valid shape, six tables of their widths, `2^height` rows a column, the memory's
four columns and the bytecode's final counts at their sizes (`Core.TraceFacts`' sizes). -/
def Sized (T : Trace) : Prop :=
  T.shape.validate = true ∧ T.tables.size = nTables ∧
    (∀ t < nTables, (T.tables.getD t #[]).size = (KeccakVm.tables.getD t default).width) ∧
    (∀ t < nTables, ∀ c < (KeccakVm.tables.getD t default).width,
      ((T.tables.getD t #[]).getD c #[]).size = 2 ^ T.shape.heights.getD t 0) ∧
    (T.memory.size = 4 ∧ ∀ k < 4, (T.memory.getD k #[]).size = 2 ^ T.shape.logMemory) ∧
    T.bytecodeFinal.size = 2 ^ T.shape.logBytecode

/-- The bus message's row counts: bytes `32 … 56`. -/
def busCounts (msg : Bytes) : Bytes := (msg.drop 32).take 24

/-- **A trace bound to a bus message by the edges.** -/
def Bound (E : PermutationEdges KeccakState) (msg : Bytes) (T : Trace) : Prop :=
  Sized T ∧ countsBytes T.shape.tableRows = busCounts msg ∧ TreeIn E T (busRoot msg)

open Classical in
/-- **The trace the edges bind a bus message to**: one bound to it, if any. -/
noncomputable def bind (E : PermutationEdges KeccakState) (msg : Bytes) : Option Trace :=
  if h : ∃ T, Bound E msg T then some (Classical.choose h) else none

/-! ## The three statements -/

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
    msg.length = 120 → x = blockOf msg → TreeIn (A ++ (x, y) :: E') T (busRoot msg) →
      SomeBad BindColl (A ++ (x, y) :: E') ∨ TreeIn E' T (busRoot msg)

/-- **One trace a bus message**: two traces bound to one message by the edges have the same degenerate `β`s, unless
an edge confuses a digest or a capacity. -/
def TreeUnique : Prop :=
  ∀ (E : PermutationEdges KeccakState) (msg : Bytes) (T T' : Trace) (program : Spec.KeccakVm.Program),
    Bound E msg T → Bound E msg T' → SomeBad BindColl E ∨ betaPairs T program = betaPairs T' program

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

theorem take_padBlock {data : Bytes} (h : data.length < rate) : (padBlock data).take data.length = data := by
  unfold padBlock
  rw [List.take_modify, List.take_modify, List.take_left' rfl, modify_of_length_le _ le_rfl,
    modify_of_length_le _ (by have : rate = 136 := rfl; omega)]

/-- The lanes of a one-block message's input: its padded block's, on the rate. -/
theorem lane_blockOf (data : Bytes) (i : ℕ) (hi : i < 17) :
    Keccak.lane (blockOf data) i = littleEndianLane (padBlock data) i := by
  unfold blockOf Keccak.lane
  generalize padBlock data = pb
  simp [hi, show i < 25 by omega]

/-- **The rate of a one-block message's input holds the message**: its first `n` bytes. -/
theorem blockData_blockOf {data : Bytes} (h : data.length < rate) :
    blockData data.length (blockOf data) = data := by
  unfold blockData
  have hlen : (padBlock data).length = 8 * 17 := by
    unfold padBlock
    simp only [List.length_modify, List.length_append, List.length_replicate]
    have hr : rate = 136 := rfl
    omega
  have h1 : (List.range 17).map (Keccak.lane (blockOf data)) =
      List.ofFn fun i : Fin 17 ↦ littleEndianLane (padBlock data) i := by
    refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact lane_blockOf data i (by simpa using h1)
  have h2 : Spec.rateBytes (blockOf data) =
      LeanVM.RpmVcv.lanesBytes ((List.range 17).map (Keccak.lane (blockOf data))) := by
    unfold Spec.rateBytes LeanVM.RpmVcv.lanesBytes
    rw [List.flatMap_map]
  rw [h2, h1, LeanVM.RpmVcv.lanesBytes_ofFn_leLane _ _ hlen, take_padBlock h]

/-- **The bus message's root**: bytes `56 … 96` are `C1`'s root. -/
theorem busRoot_busMsg {seed : Bytes} (hs : seed.length = 32) {trace : Trace}
    (hr : trace.shape.tableRows.length = 6) (c1 : LeanPcs.Commitment) :
    busRoot (busMsg seed trace c1) = LeanPcs.digestBytes c1.root := by
  have hc : (seed ++ countsBytes trace.shape.tableRows).length = 56 := by
    rw [List.length_append, hs, length_countsBytes, hr]
  have e : busMsg seed trace c1 = (seed ++ countsBytes trace.shape.tableRows) ++
      (LeanPcs.digestBytes c1.root ++ scalarBytes c1.oodValue) := by simp [busMsg]
  rw [busRoot, e, List.drop_left' hc, List.take_left' (length_digestBytes _)]

/-- **The bus message's row counts**: bytes `32 … 56`. -/
theorem busCounts_busMsg {seed : Bytes} (hs : seed.length = 32) {trace : Trace}
    (hr : trace.shape.tableRows.length = 6) (c1 : LeanPcs.Commitment) :
    busCounts (busMsg seed trace c1) = countsBytes trace.shape.tableRows := by
  have hcl : (countsBytes trace.shape.tableRows).length = 24 := by rw [length_countsBytes, hr]
  have e : busMsg seed trace c1 = seed ++ (countsBytes trace.shape.tableRows ++
      (LeanPcs.digestBytes c1.root ++ scalarBytes c1.oodValue)) := by simp [busMsg]
  rw [busCounts, e, List.drop_left' hs, List.take_left' hcl]

/-- The first two of four challenges. -/
theorem chalsOfState_two (y : KeccakState) :
    chalsOfState 2 y = [(chalsOfState 4 y).getD 0 0, (chalsOfState 4 y).getD 1 0] := by
  simp [chalsOfState, List.range_succ]

/-- The honest trace's sizes. -/
theorem sized_of_facts {T : Trace} {program : Spec.KeccakVm.Program} {publicInput : Bytes}
    (h : Core.TraceFacts T program publicInput) : Sized T :=
  ⟨h.valid, h.tables_size, h.table_width, h.column_size, h.memory_size, h.bytecodeFinal_size⟩

/-! ## The bound -/

/-- **The bus draw is bound to the honest trace**, given the recorded honest calls and the tree's binding. -/
theorem busBound_of (hrec : HonestRecorded) (hord : TreeOrdered) (huniq : TreeUnique) :
    BusBound bind fun _ ↦ BindColl := by
  intro deployment hd adversary Q hQ hQs r hr hv trace bus hb
  have ht := busAt_trace hb
  obtain ⟨hkv, hfit, -⟩ := id hv
  have hval := validate_of hd
  obtain ⟨-, hlen, -⟩ := Core.Trace.traceSizes_of hkv hfit hval ht
  have hr6 : trace.shape.tableRows.length = 6 := hlen
  obtain ⟨c1, f, seed, hs, hseed, hbus⟩ := busAt_eq hb hr6
  obtain ⟨hcalls, y, hy⟩ := hrec deployment hd adversary Q hQ hQs r hr hv trace c1 f seed ht hs
  set msg := busMsg seed trace c1.commitment with hmsg
  have hml : msg.length = 120 := length_busMsg hseed hr6 c1.commitment
  obtain ⟨A, E', hsplit⟩ := split_of_forwardLookup r.2 _ y hy
  -- `C1`'s commitment at the final edges' function is `c1`
  have hc1 : Id.run (LeanPcs.Prover.commit (M := Id) (gOf r.2) (c1Shape trace.shape)
      (c1Words trace (qflockOf trace))) = some c1 := by
    unfold startAt at hs
    split at hs
    · rename_i a b ha hb'
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      rw [ha, hs.1]
    · cases hs
  have hin : TreeIn r.2 trace (busRoot msg) :=
    ⟨hcalls, c1, hc1, (busRoot_busMsg hseed hr6 c1.commitment).symm⟩
  rw [hsplit] at hin
  rcases hord A E' _ y trace msg hml rfl hin with hbad | hin'
  · exact Or.inl (hsplit ▸ hbad)
  have hfacts := Core.Trace.traceFacts_honest _ _ _ _ _ hkv hfit hval ht
  have hbound : Bound E' msg trace :=
    ⟨sized_of_facts hfacts, (busCounts_busMsg hseed hr6 c1.commitment).symm, hin'⟩
  have hex : ∃ T, Bound E' msg T := ⟨trace, hbound⟩
  have hbind : bind E' msg = some (Classical.choose hex) := by
    unfold bind
    exact dite_eq_left_of_eq_true (eq_true hex)
  rcases huniq E' msg trace (Classical.choose hex) deployment.program hbound (Classical.choose_spec hex) with
    hbad | hbeq
  · exact Or.inl (hsplit ▸ someBad_append_cons _ hbad A)
  · refine Or.inr ⟨A, _, y, E', hsplit, ?_, ⟨Classical.choose hex, ?_, hbeq.symm⟩, ?_⟩
    · show blockOf msg = blockOf (blockData 120 (blockOf msg))
      rw [← hml, blockData_blockOf (by rw [hml]; decide)]
    · rw [← hml, blockData_blockOf (by rw [hml]; decide)]
      exact hbind
    · have hg : gOf r.2 (blockOf msg) = y := gOf_agrees r.2 _ y hy
      rw [hbus, hg, chalsOfState_two]

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.busBound_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.busBound_of
