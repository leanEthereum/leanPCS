module

public import Pi1.Proof.HonestPi1
public import Pi1.Proof.Honest
public import Pi1.Proof.HonestSync
public import Pi1.Proof.KnowledgeProg
public import Pi1.Proof.Parts.Deployment
public import VerifierCircuit.Statement

/-!
# π1's honest prover

`crates/leanvm/rec_1/src/prover.rs` (`prove`) at the level that completeness needs. The prover commits `C1`
(`c1Words`), writes `C1`'s root and the bytecode's point and value and draws `α, ζ, γ, u, v`, commits `C2`
(`c2Words`), writes its root and draws `t, η`, then writes the tail round by round with the honest messages
(`Tail.honest`, `writeRounds`) and the stacks' values at the point. A round is written as `ChainWriter` does. Its bytes
are read at once and a draw hashes them (`writeRound`). The claims are those that the verifier reads on the stream
(`claimsOf`), each opened once by leanPCS's prover (`openingWith`).

The witness is a function of the input and the stock proof (`wit`). The Rust takes it from the verifier circuit's
generator, which replays the stock proof.
-/

@[expose] public section

namespace Pi1.Proof.Honest

open Spec LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1 Pi1.Statement Pi1.Proof.FiatShamir
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.Transcript (KeccakChannel ChannelM)
open Spec.VerifierCircuit (Circuit)
open Security.Pi1 (Input Root)
open Pi1.Proof.Knowledge (chainLayout tailChalsOf)

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

variable (fs : KeccakState → m KeccakState) (s : Setup) (c : Circuit) (w : Array UInt64)

/-- `C2` after the first five challenges. -/
def c2At (x : List E) : ℕ → K := c2Words s (baseStacks s (c1Words s c w)) (x.getD 0 0) (x.getD 1 0) (x.getD 2 0)

/-- A stack's words as leanPCS's vector. -/
def stackVector (shape : Spec.LeanPcs.Shape) (W : ℕ → K) : Vector K (2 ^ shape.n) := Vector.ofFn fun x ↦ W x

/-- **The front** (`prove` up to the first draw) gives the commitment of `C1`, the challenges `α, ζ, γ, u, v` and
the channel after them. The chain runs over `fs`, the commitment over `π`. -/
def frontWith (iv publicInput : Bytes) :
    m (Option (Spec.LeanPcs.Prover.Committed (stackShape s.layout c1) × List E × KeccakChannel)) := do
  let some first ← Spec.LeanPcs.Prover.commit π (stackShape s.layout c1) (stackVector _ (c1Words s c w)) | pure none
  let seed ← seedWith fs iv publicInput
  let (front, ch) ← writeRound fs (Spec.LeanPcs.digestBytes first.commitment.root) ((portsOf c w).drop inputPorts)
    (.wide 5) (KeccakChannel.start seed [])
  pure (some (first, front, ch))

/-- **The stream** of the witness `w` (`prove` up to `on_stream`), its chain over `fs` and its commitments over `π`,
with the commitments of `C1` and `C2`. -/
noncomputable def streamWith (iv publicInput : Bytes) :
    m (Option (Bytes × Spec.LeanPcs.Prover.Committed (stackShape s.layout c1) ×
      Spec.LeanPcs.Prover.Committed (stackShape s.layout c2))) := do
  let L := s.layout
  let W1 := c1Words s c w
  let ports := portsOf c w
  let some (first, front, ch) ← frontWith π fs s c w iv publicInput | pure none
  let some second ← Spec.LeanPcs.Prover.commit π (stackShape L c2) (stackVector _ (c2At s c w front)) | pure none
  let (tw, ch) ← writeRound fs (Spec.LeanPcs.digestBytes second.commitment.root) [] (.wide 2) ch
  let t := tailAt s ports W1 (c2At s c w) (front ++ tw)
  let start : Done := [((some (rootHalves (Spec.LeanPcs.digestBytes first.commitment.root)), ports.drop inputPorts),
    front), ((some (rootHalves (Spec.LeanPcs.digestBytes second.commitment.root)), []), tw)]
  let (done, ch) ← writeRounds fs chainLayout (fun d ↦ Tail.honest t (tailChalsOf d))
    (7 + L.rows + L.packs.tables.length + L.slots) start ch
  let values := (List.range 3).map fun g ↦ rowValue (t.stack g) ((t.point (tailChalsOf done)).take (t.vars g))
  pure (some ((writeBytes ch (values.flatMap Spec.Chain.scalarBytes)).stream.toList, first, second))

/-- **The verifier's claims** on a stream (`claims` before `pcs`), as `claimsWith` reads them. -/
def claimsOf (layout : Layout) (iv publicInput stream : Bytes) : m (Option (List (Claim E))) := do
  let seed ← seedWith fs iv publicInput
  let run := (verify layout (Spec.Record.publicWords publicInput) : ChannelM m (List (Claim E))).run fs
  let (result, c) ← run.run.run (KeccakChannel.start seed stream)
  pure <| match result with
    | .ok claims => if c.cursor = c.stream.size ∧ c.zeros.all (· == 0) then some claims else none
    | .error _ => none

/-- **An opening of a claim** (`open_once`) is the claim's bytes and leanPCS's proof at the point. -/
def openingWith {shape : Spec.LeanPcs.Shape} (com : Spec.LeanPcs.Prover.Committed shape) (point : List E) :
    m (Option (Bytes × Bytes)) := do
  let p : Vector E shape.n := Vector.ofFn fun i ↦ point.getD i 0
  let some proof ← Spec.LeanPcs.Prover.prove π com p | pure none
  pure (some (Spec.LeanPcs.claimBytes shape com.commitment (com.claimAt p), proof))

end With

/-- **π1's honest prover** (`prove`) with the circuit `c`, the bytecode and the shape's bytes of its setup, and the
witness `wit i u` of the input `i` and the stock proof `u`. It makes the setup at the root of `F`, the stream, the
claims that the verifier reads on it, and one opening of each. Its chain runs over `fs`, its commitments and openings
over `π`. -/
noncomputable def proveWith {m : Type → Type} [Monad m] (c : Circuit) (bytecode : List UInt64) (shape : Bytes)
    (wit : Input → Bytes → Option (Array UInt64)) (fs π : KeccakState → m KeccakState) (iv : Bytes) (root : Root)
    (i : Input) (u : Bytes) : m (Option Security.Pi1.Proof) := do
  let some s := Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) | pure none
  let some w := wit i u | pure none
  let some (stream, first, second) ← streamWith π fs s c w iv i.toList | pure none
  let some fixed ← Spec.LeanPcs.Prover.commit π (stackShape s.layout f) (stackVector _ (s.fixed.getD · 0))
    | pure none
  match ← claimsOf fs s.layout iv i.toList stream with
  | some [k1, k2, k3] =>
    let some o1 ← openingWith π first k1.point | pure none
    let some o2 ← openingWith π second k2.point | pure none
    let some o3 ← openingWith π fixed k3.point | pure none
    pure (some ⟨stream, #v[o1, o2, o3]⟩)
  | _ => pure none

/-- **The deployment's prover is the honest prover** with the witness function `wit`. -/
def ProvesWith (m : Security.Pi1.Protocol) (c : Circuit) (bytecode : List UInt64) (shape : Bytes)
    (wit : Input → Bytes → Option (Array UInt64)) : Prop :=
  ∀ fs π iv root i u, m.prove fs π iv root i u = proveWith c bytecode shape wit fs π iv root i u

/-- **The witness function replays** each input in scope with a witness of the circuit. -/
def WitnessReplays (m : Security.Pi1.Protocol) (c : Circuit) (wit : Input → Bytes → Option (Array UInt64)) :
    Prop :=
  ∀ i u, Security.Pi1.InScope m (i, u) → ∃ w, wit i u = some w ∧ VerifierCircuit.Statement.satisfied m.program c i w

end Pi1.Proof.Honest

end
