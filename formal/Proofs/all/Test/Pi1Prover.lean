module

public import Test.Pi1Prover.Trace
public import Test.Pi1Prover.Flock
public import Test.Pi1Prover.C2
public import Test.Pi1Prover.Batch

/-!
# π1's honest prover against the Rust's, byte for byte

`lake exe pi1-prover-diff DUMP [PHASE …]`, `DUMP` the directory `crates/leanvm/univariate/tests/lean_pi1_prover.rs`
writes from a real trace (`LEANVM_TRACE=<trace> LEAN_PI1_OUT=DUMP cargo test --release -p leanvm_univariate --test
lean_pi1_prover -- --ignored`). The phases (all by default):

* `trace`: the program decoded from the stacked bytecode, the placed tables, the final counts, `q_flock`, `C1`'s words
  and commitment, the setup's words and commitment against the dump's;
* `flock`: Flock's prover from the dump's `q_flock` and stream prefix: its messages, point and slices;
* `c2`: the heap, `C2`'s words and commitment, the values at `t`, from the dump's stacks and challenges;
* `batch`: the combined claims, the batching sumcheck's messages and point, the three openings, from the dump's stacks;
* `full`: `Spec.Pi1.proveWith` over Keccak-f[1600] on the witness: the stream and the three claims and openings.

It fails if any check fails.
-/

open Spec.Pi1 LeanVM.Protocol.KeccakHash
open LeanVM.Semantics (KeccakState keccakF1600)

namespace Pi1Prover

/-- Keccak-f[1600] as a permutation in `Id`. -/
def perm (s : KeccakState) : Id KeccakState := pure (keccakF1600 s)

/-- **The whole proof**: `proveWith` on the dump's witness against the dump's stream and openings. -/
def checkFull (d : Dump) : IO Bool := do
  let (program, decoded) ← d.program
  let witness ← d.witness
  let started ← IO.monoMsNow
  let proof := Id.run (proveWith perm perm d.shape d.programIv program d.publicInput witness)
  match proof with
  | none =>
    IO.println s!"FAIL full: no proof (program decoded: {decoded})"
    pure false
  | some proof =>
    IO.println s!"     full: proved in {(← IO.monoMsNow) - started} ms"
    let stream ← d.bytes "stream.bin"
    let s ← report "full: stream" proof.stream stream
    let claims := (d.fields "claim").map fun w ↦ Test.unhex (w.headD "")
    let proofs := (d.fields "proof").map fun w ↦ Test.unhex (w.headD "")
    let c ← report "full: claims" (proof.openings.map (·.1)) claims
    let o ← report "full: openings" (proof.openings.map (·.2)) proofs
    pure (s && c && o)

end Pi1Prover

open Pi1Prover in
public def main (args : List String) : IO UInt32 := do
  let dir :: phases := args | do
    IO.eprintln "usage: pi1-prover-diff DUMP [trace|flock|c2|batch|full …]"
    pure 2
  let d ← Dump.load dir
  let phases := if phases.isEmpty then ["trace", "flock", "c2", "batch", "full"] else phases
  let mut ok := true
  for phase in phases do
    let r ← match phase with
      | "trace" => TracePhase.check d
      | "flock" => FlockPhase.check d
      | "c2" => C2Phase.check d
      | "batch" => BatchPhase.check d
      | "full" => checkFull d
      | other => do IO.eprintln s!"unknown phase {other}"; pure false
    ok := ok && r
  IO.println (if ok then "pi1-prover-diff: every check holds" else "pi1-prover-diff: FAILED")
  pure (if ok then 0 else 1)
