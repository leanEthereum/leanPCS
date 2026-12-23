-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import RecCircuit.D8Sponge
import RecCircuitTest.Parse

/-!
# D8t's Keccak-f: the transcribed builder run, the layout finished, the checker evaluated

`lake env lean --run RecCircuitTest/D8Run.lean` (from `formal/EndToEnd`, path `../RecCircuit/RecCircuitTest/D8Run.lean`):
for a whole permutation (25 lanes) and a digest's (4), runs `initD8` and `permute8` on 1600 constant-zero input bits (the Θ rows' spare slots), `finish`es
the layout (the builder's invariant: every placed cell read, every produced value ended), evaluates the view's and
`keccakOk8`'s checks, counts the rows (positions a permutation: 122,880 and 121,344), and checks that a wrong trace is
rejected.
-/

open RecCircuit Primitives RecCircuit.Builder

def runOne (lanes : ℕ) : IO Bool := do
  let prog : BM (Array Val × Circuit × View) := do
    initD8
    let mut ins : Array Bit := #[]
    for _ in [0:1600] do ins := ins.push .zero
    let out ← permute8 ins lanes
    closeOnes
    let (c, v) ← finish
    return (out, c, v)
  match prog.run { logWidth := 3 } with
  | .error e => IO.eprintln s!"lanes {lanes}: builder error: {e}"; return false
  | .ok ((_, c, v), s) =>
    let X : Ctx := ⟨c, v, denseKappa c⟩
    let t := s.keccaks8.getD 0 default
    let rows := s.rowRegion.size
    let ok := X.keccakOk8 t
    let bad := { t with a := t.a.set! 5 ((t.a.getD 5 #[]).set! 7 ((t.a.getD 5 #[]).getD 8 0)) }
    let okBad := X.keccakOk8 bad
    IO.println s!"lanes {lanes}: rows {rows} ({s.oneRows} of the `one` region; positions of the permutation {8 * (rows - s.oneRows)}), n = 2^{c.logN}, view {X.viewOk}, keccakOk8 {ok}, \
      tampered trace accepted: {okBad}, blocks {c.blocks.size}"
    return X.viewOk && ok && !okBad && (8 * (rows - s.oneRows) == if lanes == 25 then 122880 else 121344)

/-- Keccak-256's sponge over D8t: `n` message bits (constants and bit values), `lanes` lanes read. -/
def runSponge (n lanes : ℕ) : IO Bool := do
  let prog : BM (Circuit × View) := do
    initD8
    initXors
    let mut msg : Array Bit := #[]
    for i in [0:n] do
      if i % 3 == 0 then msg := msg.push (.v (← fresh (if i % 2 == 0 then 1 else 0)))
      else msg := msg.push (if i % 3 == 1 then .one else .zero)
    let _ ← keccak256Lanes8 msg lanes
    closeOnes
    finish
  match prog.run { logWidth := 3 } with
  | .error e => IO.eprintln s!"sponge {n}: builder error: {e}"; return false
  | .ok ((c, v), s) =>
    let X : Ctx := ⟨c, v, denseKappa c⟩
    let sp := s.sponges.getD 0 default
    let ok := X.spongeOk8 s.keccaks8 sp && s.keccaks8.all X.keccakOk8
    IO.println s!"sponge of {n} bits, {lanes} lanes: {s.keccaks8.size} permutations, rows {s.rowRegion.size}, view {X.viewOk}, \
      spongeOk8 and keccakOk8 {ok}"
    return X.viewOk && ok

/-- The circuit of `runSponge`'s program, in the differential runner's format (`crates/leanvm/rec/tests/lean_d8_circuit.rs`). -/
def dumpSponge (n lanes : ℕ) : IO Unit := do
  let prog : BM (Circuit × View) := do
    initD8
    initXors
    let mut msg : Array Bit := #[]
    for i in [0:n] do
      if i % 3 == 0 then msg := msg.push (.v (← fresh (if i % 2 == 0 then 1 else 0)))
      else msg := msg.push (if i % 3 == 1 then .one else .zero)
    let _ ← keccak256Lanes8 msg lanes
    closeOnes
    finish
  match prog.run { logWidth := 3 } with
  | .error e => IO.eprintln s!"builder error: {e}"
  | .ok ((c, _), _) => IO.print (RecCircuitTest.circuitText c)

def main (args : List String) : IO UInt32 := do
  match args with
  | ["dump", n, lanes] => dumpSponge n.toNat! lanes.toNat!; return 0
  | _ => pure ()
  let a ← runOne 25
  let b ← runOne 4
  let c ← runSponge 256 4
  let d ← runSponge 1096 4
  let e ← runSponge 2304 17
  return if a && b && c && d && e then 0 else 1
