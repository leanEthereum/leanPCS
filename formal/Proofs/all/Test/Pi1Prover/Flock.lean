module

public import Test.Pi1Prover.Dump

/-!
# π1's prover against the Rust: Flock

* `q_flock`'s words: `Spec.Pi1.Prover.qflockOf` of the dump's placed tables (`tables.bin`) against `qflock.bin`;
* Flock's prover: the writer at the seed with the stream's first bytes (the row counts and `C1`'s root)
  written, the bus's wide draw (against `challenges bus`), then `Spec.Pi1.Prover.flockProve` on `qflock.bin`
  from the draw's fourth challenge: its bytes against the stream's from `offset c1` to `offset flock`, its point and
  slices against `challenges flock_point` and `flock_slices`.
-/

@[expose] public section

namespace Pi1Prover.FlockPhase

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Semantics LeanVM.Arithmetization Spec.Pi1.Prover

/-- Keccak-f[1600] in `Id`. -/
def perm (s : KeccakState) : Id KeccakState := pure (keccakF1600 s)

/-- **The placed trace's tables** from `tables.bin`: table by table, column by column, `2^height` words each. -/
def Dump.trace (d : Dump) : IO Trace := do
  let words ← d.kWords "tables.bin"
  let shape := d.shape
  let (tables, _) := KeccakVm.tables.foldl (fun (acc, at_) t ↦
    let n := 2 ^ shape.heights.getD t.opcode 0
    let columns := Array.ofFn (n := t.width) fun c ↦ words.extract (at_ + n * c.val) (at_ + n * (c.val + 1))
    (acc.push columns, at_ + n * t.width)) ((#[] : Array (Array (Array K))), 0)
  pure ⟨shape, tables, #[], #[], d.publicInput⟩

/-- The checks. -/
def check (d : Dump) : IO Bool := do
  let trace ← Pi1Prover.FlockPhase.Dump.trace d
  let rust ← d.kWords "qflock.bin"
  let started ← IO.monoMsNow
  let mine ← IO.lazyPure fun _ ↦ qflockOf trace
  IO.println s!"     flock: q_flock in {(← IO.monoMsNow) - started} ms"
  let okZ ← report "flock: q_flock" (mine.toList.map (·.lane)) (rust.toList.map (·.lane))
  let stream ← d.bytes "stream.bin"
  let (start, stop) := (d.offset "c1", d.offset "flock")
  let seed := Test.unhex ((d.field "seed").headD "")
  let channel := (KeccakChannel.writer seed).write (stream.take start)
  let (bus, channel) := Id.run ((sampleWideW perm 4 : WriterM Id (List E)).run channel)
  let okBus ← report "flock: the bus's draw" (bus.map showE) ((d.challenges "bus").map showE)
  let logN := keccakR1csLogSize + d.shape.heights.getD KeccakVm.opSha3 0
  let started ← IO.monoMsNow
  let (out, channel) ← IO.lazyPure fun _ ↦
    Id.run ((flockProve perm logN (bus.getD 3 0) rust : WriterM Id _).run channel)
  IO.println s!"     flock: proved in {(← IO.monoMsNow) - started} ms"
  let okStream ← report "flock: the stream" (channel.stream.toList.drop start) ((stream.drop start).take (stop - start))
  match out with
  | none =>
    IO.println "FAIL flock: no proof"
    pure false
  | some (point, slices) =>
    let okPoint ← report "flock: the slices' point" (point.map showE) ((d.challenges "flock_point").map showE)
    let okSlices ← report "flock: the slices" (slices.map showE) ((d.challenges "flock_slices").map showE)
    pure (okZ && okBus && okStream && okPoint && okSlices)

end Pi1Prover.FlockPhase

end
