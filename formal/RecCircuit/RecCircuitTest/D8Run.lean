-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import RecCircuit.D8Check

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
    IO.println s!"lanes {lanes}: rows {rows} (positions {8 * rows}), n = 2^{c.logN}, view {X.viewOk}, keccakOk8 {ok}, \
      tampered trace accepted: {okBad}, blocks {c.blocks.size}"
    return X.viewOk && ok && !okBad && (8 * rows == if lanes == 25 then 122880 else 121344)

def main : IO UInt32 := do
  let a ← runOne 25
  let b ← runOne 4
  return if a && b then 0 else 1
