-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. The relation is legacy
-- `UniKeccakSound/PiopK.lean`'s `RelK` (`KDeployment.Relation` at `kvStack`), on `Spec.Pi1`'s shapes.
module

public import Pi1.Stack.Mapping
public import Pi1.Sound.Statement
public import Pi1.Sound.Chain.Defs

/-!
# The Keccak VM's relation on `C1`'s words

Round `0` of π1-rec4 sends the six row counts (4-byte integers, each read into limb `0` of a scalar: `readInteger`),
then `C1`'s root and out-of-domain answer. Its state before its challenges is **`RelK`**: the counts fit the shape
(each at most `2^h` of its table's height `h`: what the verifier's range checks enforce), the program is a program, and
`C1`'s words, read as the Keccak VM's stack at the shape's memory and the row counts (`Pi1.Stack.kvStack`), satisfy the
Keccak VM's relation `KeccakVm.KvHolds` with the Keccak-f block `KeccakVmProofs.flock` on the public input.

* `countsOf values`: the row counts round `0`'s first six values carry;
* `CountsFit`, `KvRel`, `RelK`.
-/

@[expose] public section

namespace Pi1.Sound

open Spec LeanVM.Parameters Security.Pi1

/-- **The row counts** round `0`'s first six values carry (`readInteger`: a 4-byte count in limb `0`). -/
def countsOf (values : List E) : List ℕ := (values.take 6).map fun x ↦ x.c0.lane.toNat

/-- **The row counts fit the shape**: six of them, each at most `2^h` of its table's height (`reduce`'s range checks:
`bits(count, r + 1, 32) = 0` and `bits(count, r, 1) · bits(count, 0, r) = 0`). -/
def CountsFit (shape : Spec.Pi1.Shape) (counts : List ℕ) : Prop :=
  counts.length = 6 ∧ ∀ j < 6, counts.getD j 0 ≤ 2 ^ shape.heights.getD j 0

/-- The Keccak VM's sizes of a proof at a shape and row counts. -/
abbrev sizesAt (deployment : Deployment) (counts : List ℕ) : Lv42.Protocol.LeanIsa.Sizes :=
  Pi1.Stack.sizesOf deployment.shape counts

/-- **The Keccak VM's relation on `C1`'s words** (legacy `RelK`): the program is a program, the words are `C1`'s
(`c1Shape`'s size), and read as the Keccak VM's stack at the row counts they satisfy `KeccakVm.KvHolds` with the
Keccak-f block on the public input. -/
def KvRel (deployment : Deployment) (publicInput : Bytes) (counts : List ℕ) (w : Chain.Words) : Prop :=
  ∃ hp : deployment.program.Valid, w.1 = (c1Shape deployment.shape).n ∧
    KeccakVm.KvHolds KeccakVmProofs.flock (KeccakVmProofs.progOf deployment.program hp) (sizesAt deployment counts)
      (KeccakVmProofs.inputOf publicInput)
      (Pi1.Stack.kvStack (KeccakVmProofs.progOf deployment.program hp) (sizesAt deployment counts) deployment.shape
        (Pi1.Stack.stackOf w.2))

/-- **Round `0`'s relation**: the counts fit the shape and the Keccak VM's relation holds of `C1`'s words. -/
def RelK (deployment : Deployment) (publicInput : Bytes) (counts : List ℕ) (w : Chain.Words) : Prop :=
  CountsFit deployment.shape counts ∧ KvRel deployment publicInput counts w

end Pi1.Sound

end
