module

public import Test.Pi1Prover.Dump

/-!
# π1's prover against the Rust: the combined claims, the batch and the openings

From the dump's stream up to the values at `t` (`offset values`): the verifier's prefix `reduceCombined` on it (its
late draw, the combined claims' relation counts and values), then `batchProve` on the dump's three stacks (its
messages, `stream.bin` past `offset values`, and its point), then each stack committed and opened at the point by
leanPCS's prover (`openingWith`): the claims and the proofs, byte for byte.
-/

@[expose] public section

namespace Pi1Prover.BatchPhase

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Semantics LeanVM.Arithmetization Spec.Pi1.Prover

/-- Keccak-f[1600] in `Id`. -/
def perm (s : KeccakState) : Id KeccakState := pure (keccakF1600 s)

/-- A commitment's name as the dump writes it. -/
def commitmentName : Commitment → String
  | .c1 => "C1"
  | .c2 => "C2"
  | .setup => "Setup"

/-- The milliseconds since `start`. -/
def since (start : Nat) : IO Nat := do pure ((← IO.monoMsNow) - start)

/-- Print a line now. -/
def say (line : String) : IO Unit := do
  IO.println line
  (← IO.getStdout).flush

/-- The phase's checks. -/
def check (d : Dump) : IO Bool := do
  let seed := Test.unhex ((d.field "seed").headD "")
  let stream ← d.bytes "stream.bin"
  let cut := d.offset "values"
  let mut ok := true
  -- The verifier's prefix on the stream so far: the channel it leaves is the prover's after the late draw.
  let start ← IO.monoMsNow
  let run : ChannelM Id (CombinedOut E) := reduceCombined d.shape (publicWords d.publicInput)
  let (result, channel) := Id.run ((run.run perm).run.run (KeccakChannel.start seed (stream.take cut)))
  let .ok out := result | do
    say "FAIL batch: reduceCombined rejects the stream so far"
    pure false
  say s!"     batch: reduceCombined in {← since start} ms"
  let late := d.challenges "late"
  ok := (← report "batch: λ, f_4, f_5" ([out.lambda, out.ringMap.getD 4 0, out.ringMap.getD 5 0].map showE)
    ((late.drop 1).map showE)) && ok
  ok := (← report "batch: channel consumed" [channel.cursor] [cut]) && ok
  (← IO.getStdout).flush
  let combinedLean := out.combined.map fun (c, claim) ↦ s!"{commitmentName c} {claim.relations} {showE claim.value}"
  let combinedRust := (d.fields "combined").map fun w ↦ " ".intercalate w
  ok := (← report "batch: combined claims" combinedLean combinedRust) && ok
  (← IO.getStdout).flush
  -- The batch.
  let c1 ← d.kWords "c1.bin"
  let c2 ← d.kWords "c2.bin"
  let setup ← d.kWords "setup.bin"
  let stackOf : Commitment → Array K
    | .c1 => c1
    | .c2 => c2
    | .setup => setup
  for (c, claim) in out.combined do
    let layout := ((out.layouts.find? (·.1 == c)).map (·.2)).getD default
    let start ← IO.monoMsNow
    let table := weightTable claim layout out.ringMap
    let total := table.foldl (· + ·) 0
    say s!"     batch: {commitmentName c}'s weight table, {table.size} words (sum {showE total}), in {← since start} ms"
  let start ← IO.monoMsNow
  let (batched, after) := Id.run ((batchProve perm out.combined out.layouts out.ringMap out.lambda stackOf).run
    channel)
  let some (point, _) := batched | do
    say "FAIL batch: batchProve gives none"
    pure false
  say s!"     batch: batchProve in {← since start} ms"
  ok := (← report "batch: messages" (after.stream.toList.drop cut) (stream.drop cut)) && ok
  (← IO.getStdout).flush
  ok := (← report "batch: point" (point.map showE) ((d.challenges "batch").map showE)) && ok
  (← IO.getStdout).flush
  -- The openings.
  let claims := (d.fields "claim").map fun w ↦ Test.unhex (w.headD "")
  let proofs := (d.fields "proof").map fun w ↦ Test.unhex (w.headD "")
  let mut leanClaims : List Bytes := []
  let mut leanProofs : List Bytes := []
  for (c, _) in out.combined do
    let words := stackOf c
    let layout := ((out.layouts.find? (·.1 == c)).map (·.2)).getD default
    let shape : Spec.LeanPcs.Shape := ⟨layout.vars, Frame.logInvRate⟩
    let start ← IO.monoMsNow
    let some committed := Id.run (Spec.LeanPcs.Prover.commit perm shape (Vector.ofFn fun i ↦ words.getD i.val 0)) | do
      say s!"FAIL batch: {commitmentName c} not committed"
      return false
    let committedMs ← since start
    let start ← IO.monoMsNow
    let some (claim, proof) := Id.run (openingWith perm committed point) | do
      say s!"FAIL batch: {commitmentName c} not opened"
      return false
    say s!"     batch: {commitmentName c} committed in {committedMs} ms, opened in {← since start} ms"
    leanClaims := leanClaims ++ [claim]
    leanProofs := leanProofs ++ [proof]
  for (label, lean, rust) in [("claim", leanClaims, claims), ("opening", leanProofs, proofs)] do
    ok := (← report s!"batch: {label}s' count" [lean.length] [rust.length]) && ok
    (← IO.getStdout).flush
    for ((a, b), k) in (lean.zip rust).zipIdx do
      ok := (← report s!"batch: {label} {k} bytes" a b) && ok
      (← IO.getStdout).flush
  pure ok

end Pi1Prover.BatchPhase

end
