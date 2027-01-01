module

public import Spec.Field

/-! # The verifier circuit

A circuit has cells that hold 64-bit words. Its constraints are gates over `E`, Keccak-f[1600] calls, shuffles,
constant pins and public ports. `Circuit.Satisfied` is the relation that π1 proves.
-/

@[expose] public section

namespace Spec.VerifierCircuit

open LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM LeanVM.Protocol LeanVM.Semantics

/-- The index of a cell. -/
abbrev Word := Nat
/-- The three cells of an element of `E`, low limb first. -/
abbrev Ext := Vector Word 3
/-- The 25 cells of a Keccak-f[1600] state. -/
abbrev Lanes := Vector Word 25
/-- The four cells of a 256-bit digest. -/
abbrev Digest := Vector Word 4
/-- A record of a shuffle, two elements of `E`. -/
abbrev Record := Ext × Ext

/-- The gate `d = a * b + c` over `E`. -/
structure Gate where
  a : Ext
  b : Ext
  c : Ext
  d : Ext
  deriving Inhabited, DecidableEq

/-- The call `output = keccakF1600 input`. -/
structure Permutation where
  input : Lanes
  output : Lanes
  deriving DecidableEq

/-- The multiset of the source records equals the multiset of the destination records. -/
structure Shuffle where
  src : List Record
  dst : List Record
  deriving DecidableEq

/-- The cells and the constraints. `constants` pins a cell to a word. `ports` lists the public cells in order. -/
structure Circuit where
  cells : Nat := 0
  gates : Array Gate := #[]
  permutations : Array Permutation := #[]
  shuffles : Array Shuffle := #[]
  constants : Array (Word × UInt64) := #[]
  ports : Array Word := #[]
  deriving DecidableEq

/-- The element of `E` that the three cells hold. -/
def readExt (w : Word → UInt64) (x : Ext) : E :=
  E.ofLimbs ⟨w x[0]⟩ ⟨w x[1]⟩ ⟨w x[2]⟩

def Gate.Holds (g : Gate) (w : Word → UInt64) : Prop :=
  readExt w g.d = readExt w g.a * readExt w g.b + readExt w g.c

def Permutation.Holds (p : Permutation) (w : Word → UInt64) : Prop :=
  p.output.map w = keccakF1600 (p.input.map w)

def Shuffle.Holds (s : Shuffle) (w : Word → UInt64) : Prop :=
  let read := Prod.map (readExt w) (readExt w)
  (s.src.map read).Perm (s.dst.map read)

/-- Every cell that a constraint or a port reads. -/
def Circuit.slots (c : Circuit) : List Word :=
  (c.gates.toList.flatMap fun g => g.a.toList ++ g.b.toList ++ g.c.toList ++ g.d.toList) ++
  (c.permutations.toList.flatMap fun p => p.input.toList ++ p.output.toList) ++
  (c.shuffles.toList.flatMap fun s => (s.src ++ s.dst).flatMap fun r => r.1.toList ++ r.2.toList) ++
  c.ports.toList

/-- The witness `w` has one word per cell, every cell that the circuit reads is in range, each constraint holds, each
pin holds and the ports hold the public words `pub` in order. -/
def Circuit.Satisfied (c : Circuit) (w pub : Array UInt64) : Prop :=
  let read := fun i => w.getD i 0
  w.size = c.cells ∧ (∀ i ∈ c.slots ++ c.constants.toList.map Prod.fst, i < w.size) ∧
  (∀ g ∈ c.gates, g.Holds read) ∧ (∀ p ∈ c.permutations, p.Holds read) ∧
  (∀ s ∈ c.shuffles, s.Holds read) ∧ (∀ pin ∈ c.constants, read pin.1 = pin.2) ∧
  c.ports.map read = pub

instance (c : Circuit) (w pub : Array UInt64) : Decidable (c.Satisfied w pub) := by
  unfold Circuit.Satisfied Gate.Holds Permutation.Holds Shuffle.Holds
  infer_instance

end Spec.VerifierCircuit
