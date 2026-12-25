module

public import Test.Pi1Prover.Dump

/-!
# π1's prover against the Rust: the trace and `C1`

From the dump's witness: the program decoded from the stacked bytecode (`Dump.program`), the placed trace
(`Spec.Pi1.Prover.traceOf`) against `tables.bin`, `memory_final.bin` and `bytecode_final.bin`; `C1`'s words
(`c1Words`, with the dump's `q_flock`) against `c1.bin`; the setup's words (`setupWords`) against `setup.bin`;
then leanPCS's commitments over Keccak-f[1600]: `C1`'s root and out-of-domain answer against the stream's (bytes
`24 … 88`), the setup's against the dump's.
-/

@[expose] public section

namespace Pi1Prover.TracePhase

open Spec Spec.Pi1 Spec.Field Spec.Keccak Spec.LeanIsa Spec.Pi1.Prover

/-- Keccak-f[1600] in `Id`. -/
def perm (s : KeccakState) : Id KeccakState := pure (keccakF1600 s)

/-- Milliseconds since `start`, the output flushed. -/
def since (start : Nat) : IO Nat := do
  (← IO.getStdout).flush
  pure ((← IO.monoMsNow) - start)

/-- Compare words, reporting the first difference. -/
def compareWords (label : String) (lean rust : Array K) : IO Bool :=
  report label (lean.toList.map (·.lane)) (rust.toList.map (·.lane))

/-- A stack's words as the Rust holds them, its leading whole lanes, then zeros to `size` words. -/
def padded (words : Array K) (size : Nat) : Array K := words ++ Array.replicate (size - words.size) 0

/-- The trace phase's checks. -/
def check (d : Dump) : IO Bool := do
  let shape := d.shape
  let (program, decoded) ← d.program
  IO.println s!"{if decoded then "ok  " else "FAIL"} trace: the program decoded ({program.code.size} instructions)"
  let witness ← d.witness
  IO.println s!"     trace: the witness read ({witness.memory.size} words, {witness.steps} steps)"
  let t0 ← IO.monoMsNow
  let some trace := traceOf shape program d.publicInput witness | do
    IO.println "FAIL trace: traceOf gives none"
    pure false
  -- force the trace
  let size := trace.tables.foldl (fun n t ↦ t.foldl (fun n c ↦ n + c.size) n) 0
  IO.println s!"     trace: traceOf in {← since t0} ms ({size} table words), rows {trace.shape.tableRows}"
  let mut ok := decoded && trace.shape == shape
  if trace.shape != shape then IO.println s!"FAIL trace: the shape's rows {trace.shape.tableRows}"
  -- the placed tables, column by column
  let words ← d.kWords "tables.bin"
  let mut at_ := 0
  let mut bad := 0
  for t in [0:KeccakVm.nTables] do
    let h := shape.heights.getD t 0
    let table := KeccakVm.tables.getD t default
    for c in [0:table.width] do
      let rust := words.extract at_ (at_ + 2 ^ h)
      at_ := at_ + 2 ^ h
      let lean := (trace.tables.getD t #[]).getD c #[]
      if lean.toList.map (·.lane) != rust.toList.map (·.lane) then
        bad := bad + 1
        if bad ≤ 12 then
          let _ ← compareWords s!"trace: table {t} column {c} ({table.columns.getD c ""})" lean rust
  ok := ok && bad == 0
  IO.println s!"{if bad == 0 then "ok  " else "FAIL"} trace: the placed tables ({bad} columns differ)"
  ok := (← compareWords "trace: memory's final counts" (trace.memory.getD 3 #[]) (← d.kWords "memory_final.bin")) && ok
  ok := (← compareWords "trace: bytecode's final counts" trace.bytecodeFinal (← d.kWords "bytecode_final.bin")) && ok
  -- C1 and the setup
  let z ← d.kWords "qflock.bin"
  let t1 ← IO.monoMsNow
  let c1 := c1Words trace z
  ok := (← compareWords s!"trace: C1's words" c1.toArray (padded (← d.kWords "c1.bin") c1.size)) && ok
  IO.println s!"     trace: c1Words in {← since t1} ms"
  let t2 ← IO.monoMsNow
  let setup := setupWords program shape
  ok := (← compareWords s!"trace: the setup's words" setup.toArray
    (padded (← d.kWords "setup.bin") setup.size)) && ok
  IO.println s!"     trace: setupWords in {← since t2} ms"
  let stream ← d.bytes "stream.bin"
  let t3 ← IO.monoMsNow
  match Id.run (Spec.LeanPcs.Prover.commit perm (c1Shape trace.shape) c1) with
  | none => IO.println "FAIL trace: no C1 commitment"; ok := false
  | some committed =>
    IO.println s!"     trace: C1 committed in {← since t3} ms"
    ok := (← report "trace: C1's root" (Spec.LeanPcs.digestBytes committed.commitment.root)
      ((stream.drop 24).take 40)) && ok
    ok := (← report "trace: C1's out-of-domain answer" (Spec.Pi1.scalarBytes committed.commitment.oodValue)
      ((stream.drop 64).take 24)) && ok
  let t4 ← IO.monoMsNow
  match Id.run (Spec.LeanPcs.Prover.commit perm (setupShape shape) setup) with
  | none => IO.println "FAIL trace: no setup commitment"; ok := false
  | some committed =>
    IO.println s!"     trace: the setup committed in {← since t4} ms"
    ok := (← report "trace: the setup's commitment" committed.commitment.bytes d.setup.bytes) && ok
  pure ok

end Pi1Prover.TracePhase

end
