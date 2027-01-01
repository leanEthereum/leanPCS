module

public import LeanPCS.Spec.Middle.Verifier
public import LeanPCS.Spec.Middle.Setup
public import LeanPCS.Security.Middle
public import LeanPCS.Spec.Inner

/-!
# M's verifier reading

M's verifier reading is `claimsWith` (`crates/leanvm/middle/src/verifier.rs`, `claims`). It is the chain from the seed
of the IV and the public input, `Spec.Middle.verify` at the public input's words, the stream consumed, the last value
zero, and the three claims in leanPCS's encoding. M's IV at a root of `F` is the chain's state of `ivInput`
(`Setup::new`), and `stackShape` is the shape of a stack's commitment.
-/

open LeanPCS

@[expose] public section

namespace Middle.Statement

open Spec Spec.Field Spec.Middle Security Security.Middle
open LeanPCS.Spec.Pi1 (ChannelM KeccakChannel rootBytes)
open LeanPCS.Spec.VerifierCircuit (Circuit)

/-- A claim's bytes (`Claim::pcs`), leanPCS's encoding of its root, point and value. -/
def claimBytes (claim : Claim E) : Bytes :=
  Spec.LeanPcs.claimBytes ⟨claim.point.length, Spec.Frame.logInvRate⟩
    ⟨Spec.LeanPcs.digestOfBytes (rootBytes claim.root.1 claim.root.2)⟩ ⟨⟨claim.point.toArray, rfl⟩, claim.value⟩

section With

variable {m : Type → Type} [Monad m] (π : Spec.Keccak.KeccakState → m Spec.Keccak.KeccakState)

/-- **M's verifier reading** (`claims`) over `π`, the claims' bytes if the verifier accepts. -/
def claimsWith (layout : Layout) (iv publicInput stream : Bytes) : m (Option (List Bytes)) := do
  let seed ← seedWith π iv publicInput
  let run := (verify layout (Spec.Record.publicWords publicInput) : ChannelM m (List (Claim E))).run π
  let (result, c) ← run.run.run (KeccakChannel.start seed stream)
  pure <| match result with
    | .ok claims => if c.cursor = c.stream.size ∧ c.zeros.all (· == 0) then some (claims.map claimBytes) else none
    | .error _ => none

end With

/-- The shape of the commitment of stack `g`. -/
def stackShape (layout : Layout) (g : Nat) : Spec.LeanPcs.Shape :=
  ⟨layout.stacks.getD g 0, Spec.Frame.logInvRate⟩

/-- The input of M's IV at a root of `F` (`Setup::new`). -/
def ivInput (c : Circuit) (shape : Bytes) (root : Root) : Bytes :=
  ascii "leanVM-middle-iv" ++ Spec.LeanPcs.digestBytes root.root ++ shape ++ Spec.keccak256 (serialized c)

end Middle.Statement

end
