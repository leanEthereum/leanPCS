-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import RecCircuitTest.Parse
import RecCircuit.Sound
import RecGraphKeccak.Emitted

/-!
# The compiler in rows of 8 on `RecGraphKeccak.Emitted.graph`

`rec-circuit-d8 [LOGWIDTH]`: runs `RecCircuit.compile (ofRG Emitted.graph Emitted.rootsAt iv [0, 1, 2] LOGWIDTH)` (compiled
code; the checker included: the view, D8t's Keccak-f and sponges, the packings in windows of 7, the `E` units with
copied limbs, the nodes, ports, calls, claims) and prints the circuit's shape. LOGWIDTH 4 (default) is D16v, 3 is D8t.
-/

open RecCircuit Primitives RecCircuitTest

def main (args : List String) : IO UInt32 := do
  let lw := match args with | [a] => a.toNat! | _ => 4
  let e := ofRG RecGraphKeccak.Emitted.graph RecGraphKeccak.Emitted.rootsAt (List.replicate 32 7) [0, 1, 2] lw
  let t0 ← IO.monoMsNow
  match compile e with
  | .error m => IO.eprintln s!"the compiler rejects the graph in rows of 2^{lw}: {m}"; return 1
  | .ok c =>
    let t1 ← IO.monoMsNow
    IO.println s!"rows of 2^{lw}: compiled and checked in {t1 - t0} ms: {c.nodes.size} expanded nodes, \
      {c.view.producerF.size} values, {c.st.permutations} permutations ({c.st.planesUnmade} planes unmade), \
      log_n {c.circuit.logN}, {c.circuit.regions.size} regions, {c.circuit.blocks.size} blocks, {c.circuit.ports.size} ports"
    return 0
