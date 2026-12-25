module

public import Test.Pi1Prover.Dump

/-!
# π1's prover against the Rust: the `C2` phase

From the dump's placed tables, memory, final counts, `q_flock`, `C1`'s and the setup's words and its bus and point
challenges: the heap (`heapOf`), the quotient counts, `C2`'s words (`c2Of`) and its commitment
(`Spec.LeanPcs.Prover.commit`
over Keccak-f[1600]: its root and out-of-domain answer in the stream after Flock), then the values at `t`
(`valuesAt`), the stream's scalars after `C2`'s commitment.
-/

@[expose] public section

namespace Pi1Prover.C2Phase

open Spec Spec.Pi1 Spec.Field Spec.Keccak Spec.LeanIsa Spec.Pi1.Prover

/-- **The placed trace from the dump**: the tables (table by table, column by column, `2^height` words each), the
memory's limbs and final counts, the bytecode's final counts, the public input. -/
def traceOf (d : Dump) : IO Trace := do
  let shape := d.shape
  let words ← d.kWords "tables.bin"
  let (tables, _) := KeccakVm.tables.foldl (fun (acc, at_) table ↦
    let n := 2 ^ shape.heights.getD table.opcode 0
    let columns := (Array.range table.width).map fun c ↦ words.extract (at_ + c * n) (at_ + (c + 1) * n)
    (acc.push columns, at_ + table.width * n)) ((#[] : Array (Array (Array K))), 0)
  let memory ← d.kWords "memory.bin"
  let n := 2 ^ shape.logMemory
  let limbs := (Array.range 3).map fun k ↦ Array.ofFn (n := n) fun i ↦ memory.getD (3 * i.val + k) 0
  let final ← d.kWords "memory_final.bin"
  let bytecodeFinal ← d.kWords "bytecode_final.bin"
  pure ⟨shape, tables, limbs.push final, bytecodeFinal, d.publicInput⟩

/-- Keccak-f[1600] as a permutation in `Id`. -/
def perm (s : KeccakState) : Id KeccakState := pure (keccakF1600 s)

/-- The `c2` phase's checks. -/
def check (d : Dump) : IO Bool := do
  let started ← IO.monoMsNow
  let trace ← traceOf d
  let (program, decoded) ← d.program
  let z ← d.kWords "qflock.bin"
  let bus := d.challenges "bus"
  let alphas := busSquares (bus.getD 0 0) 4
  let (beta, gamma) := (bus.getD 1 0, bus.getD 2 0)
  let stream ← d.bytes "stream.bin"
  IO.println s!"     c2: inputs read in {(← IO.monoMsNow) - started} ms (program decoded: {decoded})"
  -- The heap.
  let t0 ← IO.monoMsNow
  let weights := eqTableE alphas
  let heap := heapOf trace program weights beta
  let rustHeap ← d.kWords "heap.bin"
  let rustHeapE := (List.range (rustHeap.size / 3)).map fun i ↦
    E.ofLimbs (rustHeap.getD (3 * i) 0) (rustHeap.getD (3 * i + 1) 0) (rustHeap.getD (3 * i + 2) 0)
  let okHeap ← report "c2: heap" ((heap.getD #[]).toList.map showE) (rustHeapE.map showE)
  let okRoot := (heap.getD #[]).getD 1 0 == expectedRoot weights beta trace.shape.logBytecode
  IO.println s!"{if okRoot then "ok
      " else "FAIL"} c2: the heap's root is the boundary's ratio ({(← IO.monoMsNow) - t0} ms)"
  -- `C2`.
  let t1 ← IO.monoMsNow
  match c2Of trace program z alphas beta gamma with
  | none =>
    IO.println "FAIL c2: c2Of gave none"
    pure false
  | some c2 =>
    let counts := (d.fields "quotient").filterMap fun ws ↦ match ws with
      | [name, count] => if name == "constraint" then some (name, count.toNat!) else none
      | _ => none
    let okCounts ← report "c2: Q_W's chunks" [c2.constraintChunks] (counts.map fun c ↦ chunks c.2)
    let leafCounts := (d.fields "quotient").filterMap fun ws ↦ match ws with
      | [name, count] => if name.startsWith "leaf_" then some count.toNat! else none
      | _ => none
    let okLeaves ← report "c2: the leaves' chunks" (c2.leafChunks.map (·.2)) (leafCounts.map chunks)
    let rustC2 ← d.kWords "c2.bin"
    let mine := c2.words.toList
    let okWords ← report "c2: C2's words" (mine.take rustC2.size |>.map (·.lane)) (rustC2.toList.map (·.lane))
    let okTail := (mine.drop rustC2.size).all (· == 0)
    IO.println s!"{if okTail then "ok  " else "FAIL"} c2: C2's words past the Rust's lanes are zero; \
      C2 made in {(← IO.monoMsNow) - t1} ms"
    let t2 ← IO.monoMsNow
    let shape := c2Shape trace.shape c2
    let committed := Id.run (Spec.LeanPcs.Prover.commit perm shape (Vector.ofFn fun i ↦ c2.words.getD i.val 0))
    let ms := (← IO.monoMsNow) - t2
    let mineCommit := match committed with
      | none => []
      | some c => Spec.LeanPcs.digestBytes c.commitment.root ++ scalarBytes c.commitment.oodValue
    let okCommit ← report s!"c2: C2's root and out-of-domain answer ({ms} ms)" mineCommit
      ((stream.drop (d.offset "flock")).take 64)
    let t3 ← IO.monoMsNow
    let pad := fun (n : Nat) (a : Array K) ↦ Array.ofFn (n := 2 ^ n) fun i ↦ a.getD i.val 0
    let c1 := pad (c1Shape trace.shape).n (← d.kWords "c1.bin")
    let setup := pad (setupShape trace.shape).n (← d.kWords "setup.bin")
    let t := (d.challenges "point").getD 0 0
    let values := valuesAt trace c1 setup c2 alphas beta t
    let okValues ← report s!"c2: the values at t ({(← IO.monoMsNow) - t3} ms)" (values.flatMap scalarBytes)
      ((stream.drop (d.offset "c2")).take (d.offset "values" - d.offset "c2"))
    pure (okHeap && okRoot && okCounts && okLeaves && okWords && okTail && okCommit && okValues)

end Pi1Prover.C2Phase

end
