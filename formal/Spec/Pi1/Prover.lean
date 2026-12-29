module

public import Spec.Pi1.Prover.Setup
public import Spec.Pi1.Prover.Flock
public import Spec.Pi1.Prover.Values
public import Spec.Pi1.Prover.Batch
public import Spec.LeanPcs.Prover

/-!
# π1-rec4: the honest prover

`crates/leanvm/univariate/src/prover/prove.rs` (`prove_streaming_with` at `KECCAK_REC4`, `F` committed by the prover,
no garbage), phase by phase:

1. the placed trace of the execution (`traceOf`), `q_flock`'s words (`qflockOf`), `C1`'s and the setup's commitments
   by leanPCS's prover (`Spec.LeanPcs.Prover.commit`);
2. the seed of the contract's IV (`contractIvWith`) and the public input; the six row counts, `C1`'s root and
   out-of-domain answer; one wide draw: `α`'s `c`, `β`, `γ`, Flock's first eq coordinate;
3. Flock on the Keccak-f block (`flockProve`);
4. `C2` (`c2Of`: the heap, the quotients), its root and out-of-domain answer; one wide draw: `t` and the ring map's
   `f_0 … f_3`;
5. the values at `t` (`valuesAt`); one wide draw: `ρ`, `λ`, `f_4`, `f_5`;
6. the combined claims, as the verifier makes them on the stream so far (`combinedOn`), and the batching sumcheck
   (`batchProve`);
7. one opening a combined claim (`C1`, `C2`, the setup), by leanPCS's prover (`Spec.LeanPcs.Prover.prove`) at the
batch's
   point cut to the stack's variables.

Every hash of the Fiat–Shamir chain goes through `fs`, every hash of a commitment or an opening through `pcs`. π1's
prover draws no coins.
-/

@[expose] public section

namespace Spec.Pi1

open Spec.Field Spec.Keccak Spec.LeanIsa Spec.KeccakVm Spec.Pi1.Prover

/-- `squares(first, count)` on `E`: `first, first², first⁴, …`, `count` terms. -/
def busSquares (first : E) (count : Nat) : List E :=
  (List.range count).map fun k ↦ (List.range k).foldl (fun x _ ↦ x * x) first

/-- The point's first `n` coordinates as a vector (zero past its end). -/
def pointVector (point : List E) (n : Nat) : Vector E n := Vector.ofFn fun i ↦ point.getD i.val 0

/-- **One opening**: the claim of the committed words at the point cut to their variables, its bytes and leanPCS's
proof, over `pcs`; `none` if the opening fails (a proof of work with no nonce). -/
def openingWith {m : Type → Type} [Monad m] (pcs : KeccakState → m KeccakState) {shape : Spec.LeanPcs.Shape}
    (committed : Spec.LeanPcs.Prover.Committed shape) (point : List E) : m (Option (Bytes × Bytes)) := do
  let p := pointVector point shape.n
  let some proof ← Spec.LeanPcs.Prover.prove pcs committed p | pure none
  pure (some (Spec.LeanPcs.claimBytes shape committed.commitment (committed.claimAt p), proof))

/-- **π1-rec4's honest prover**, its Fiat–Shamir over `fs`, its commitments and openings (the setup's included) over
`pcs`, at a shape and the program's IV: the stream and the three claims with their openings, or `none`
(`prover::prove` at `KECCAK_REC4`). -/
def proveWith {m : Type → Type} [Monad m] (fs pcs : KeccakState → m KeccakState) (shape : Shape)
    (programIv : Bytes) (program : KeccakVm.Program) (publicInput : Bytes) (witness : KeccakVm.Witness) :
    m (Option Proof) := do
  let some trace := traceOf shape program publicInput witness | pure none
  let z := qflockOf trace
  let some c1 ← Spec.LeanPcs.Prover.commit pcs (c1Shape trace.shape) (c1Words trace z) | pure none
  let some f ← Spec.LeanPcs.Prover.commit pcs (setupShape shape) (setupWords program shape) | pure none
  let iv ← contractIvWith fs shape programIv f.commitment
  let seed ← seedWith fs name iv publicInput
  let run : WriterM m (Option (Σ c2 : C2Data, Spec.LeanPcs.Prover.Committed (c2Shape shape c2) ×
      List Commitment × List E)) := do
    for rows in trace.shape.tableRows do sendInteger rows 4
    sendRoot (Spec.LeanPcs.digestBytes c1.commitment.root)
    send c1.commitment.oodValue
    let bus ← sampleWideW fs 4
    let alphas := busSquares (bus.getD 0 0) 4
    let (beta, gamma, eqFirst) := (bus.getD 1 0, bus.getD 2 0, bus.getD 3 0)
    let some _ ← flockProve fs (keccakR1csLogSize + shape.heights.getD opSha3 0) eqFirst z | pure none
    let some c2 := c2Of trace program z alphas beta gamma | pure none
    let some committed2 ← StateT.lift (Spec.LeanPcs.Prover.commit pcs (c2Shape shape c2) (Vector.ofFn fun i ↦
        c2.words.getD i.val 0)) | pure none
    sendRoot (Spec.LeanPcs.digestBytes committed2.commitment.root)
    send committed2.commitment.oodValue
    let pointDraw ← sampleWideW fs 5
    sendAll (valuesAt trace c1.words.toArray f.words.toArray c2 alphas beta (pointDraw.getD 0 0))
    let _ ← sampleWideW fs 4
    let some out ← StateT.lift (combinedOn fs shape seed publicInput (← get).stream.toList) | pure none
    let stacks : Commitment → Array K
      | .c1 => c1.words.toArray
      | .c2 => c2.words
      | .setup => f.words.toArray
    let some (point, _) ← batchProve fs out.combined out.layouts out.ringMap out.lambda stacks | pure none
    pure (some ⟨c2, committed2, out.combined.map (·.1), point⟩)
  let (result, channel) ← run.run (KeccakChannel.writer seed)
  let some ⟨_, committed2, order, point⟩ := result | pure none
  let openings ← order.mapM fun commitment ↦ match commitment with
    | .c1 => openingWith pcs c1 point
    | .c2 => openingWith pcs committed2 point
    | .setup => openingWith pcs f point
  if openings.all Option.isSome then
    pure (some ⟨channel.stream.toList, openings.filterMap id⟩)
  else pure none

end Spec.Pi1

end
