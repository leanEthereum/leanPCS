module

public import Pi1.Proof.Parts.Decode
public import Pi1.Statement.Complete
public import VerifierCircuit.Statement

/-!
# What the proofs take of a deployment of π1

* **`IsPi1`** is what the proof takes of a deployment of π1. These are the circuit's setup at each root of `F`, the
  fixed table, the two readings, the IV's calls and the bytecode in `F`.
* **`SizesFit`** bounds the setup's sizes that the error bound takes.
* **`RecordRefines`** says that the recorded graph of π1's verifier accepts only with the verifier's claims, and
  **`RecordComplete`** says the converse.
* For each input in scope the generator's witness satisfies the circuit (**`Replays`**).
* Each stack has at most leanPCS's `32` variables (**`GameSizes`**), so the honest run makes at most `2^33` calls
  before each opening.
-/

@[expose] public section

namespace Pi1.Statement

open Spec LeanVM.Parameters Spec.Pi1 Security Security.Pi1
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit (Circuit)

/-- **π1's recording refines its verifier.** At every permutation, the recorded graph of π1's verifier at the layout
accepts only with the claims of the verifier. -/
def RecordRefines (layout : Layout) : Prop :=
  ∀ (σ : LeanVM.Semantics.KeccakState → LeanVM.Semantics.KeccakState) (iv publicInput stream : Bytes) (claims : List
                                                                                                        Bytes),
    Id.run ((Spec.Inner.record layout).runWith (fun x ↦ pure (σ x)) iv publicInput stream) = some claims →
      Id.run (claimsWith (fun x ↦ pure (σ x)) layout iv publicInput stream) = some claims

/-- **What the proof takes of a deployment of π1** with the circuit `c`, the bytecode and the shape's bytes that its
setup reads. The bytecode is the program's. At each root of `F` the setup exists and fits π1's argument, the fixed table
is its words, the verifier reading is `claimsWith` at its layout, and the recorded reading is the run of the recorded
graph at its layout. The IV is the setup's (`Setup::new`) over the permutation. -/
structure IsPi1 (m : Protocol) (c : Circuit) (bytecode : List UInt64) (shape : Bytes) : Prop where
  wellFormed : WellFormed c
  program : bytecode.map K.ofLane = LeanVM.bytecodeWords m.program
  setup : ∀ root : Root, ∃ s, Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s ∧
    SetupFits s ∧ m.fixedShape = stackShape s.layout f ∧
    (∀ x (h : x < 2 ^ m.fixedShape), m.fixedWords[x] = s.fixed.getD x 0) ∧
    (∀ iv i stream, (·.map Vector.toList) <$> m.reduce .verifier Rpm.queryPermutation iv root i stream =
      claimsWith Rpm.queryPermutation s.layout iv i.toList stream) ∧
    ∀ iv i stream, (·.map Vector.toList) <$> m.reduce .recorded Rpm.queryPermutation iv root i stream =
      (Spec.Inner.record s.layout).runWith Rpm.queryPermutation iv i.toList stream
  iv : ∀ root, m.ivWith Rpm.queryPermutation m.programIv m.capacity root =
    Spec.Chain.chainStateWith Rpm.queryPermutation (ivInput c shape root)

/-- **The sizes that the error bound takes.** π1 has at most `65` rounds, the bytecode's point at most `36`
coordinates, the soundness error's numerator is at most `2^31`, each stack is a valid shape for leanPCS, and the
shape's bytes are at most `2^16`. -/
structure SizesFit (s : Setup) (shape : Bytes) : Prop where
  rounds : 10 + s.layout.rows + s.layout.slots ≤ 64
  bytecode : s.layout.bytecode.vars ≤ 36
  numerator : pi1Error s ≤ 2 ^ 31
  valid : ∀ g < 3, Spec.LeanPcs.ValidSize (stackShape s.layout g)
  shape : shape.length ≤ 2 ^ 16

/-- **The generator replays** each input in scope. Its witness satisfies the circuit. -/
def Replays (m : Protocol) (cap : Capacity) (c : Circuit) : Prop :=
  ∀ i u, InScope m (i, u) → ∃ c' w, buildAt (LeanVM.bytecodeWords m.program) cap i u = some (c', w) ∧
    VerifierCircuit.Statement.satisfied m.program c i w

/-- **π1's recording is complete.** At every permutation, the recorded graph of π1's verifier at the layout accepts
with the claims of the verifier. -/
def RecordComplete (layout : Layout) : Prop :=
  ∀ (σ : LeanVM.Semantics.KeccakState → LeanVM.Semantics.KeccakState) (iv publicInput stream : Bytes) (claims : List
                                                                                                        Bytes),
    Id.run (claimsWith (fun x ↦ pure (σ x)) layout iv publicInput stream) = some claims →
      Id.run ((Spec.Inner.record layout).runWith (fun x ↦ pure (σ x)) iv publicInput stream) = some claims

/-- **The sizes of the setup that the calls before an opening take.** Each stack has at most leanPCS's `32`
variables. A commitment then makes at most `5 · 2^27` calls and an opening at most `19 · 2^27`, so the honest run
makes at most `2^33` calls before each opening. -/
structure GameSizes (s : Setup) : Prop where
  stackVars : ∀ g < 3, s.layout.stacks.getD g 0 ≤ Spec.LeanPcs.maxVariables

end Pi1.Statement

end
