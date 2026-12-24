-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Split from `b928045d:formal/legacy/KeccakVm/KeccakVm/Instance.lean`
-- (WP-K): the Keccak-f block's interface, which reads a column and no table of the instance.
module

public import KeccakVmProofs.KeccakVm.Isa
public import KeccakVmProofs.Lv42.Protocol.Spine.Instance

/-!
# The Keccak-f block

`KeccakFlockSpec`, what the Keccak VM's relation asks of the Flock column's blocks (`KeccakVmProofs.KeccakVm.Instance`):
an R1CS on blocks of `2^17` bits, its constant position, the input and output port words of each lane, soundness
(`step_of_holds`: every block of a column satisfying the predicate holds Keccak-f[1600] of its input port at its output
port) and completeness (`gen`, `holds_gen`, `in_gen`). Its inhabitant is `KeccakFlock.keccakFlockSpec`.
-/

@[expose] public section

namespace KeccakVm

open LeanVM.Parameters hiding Opcode minLogMem maxLogMem maxLogBytecode
open LeanVM.Protocol LeanVM.Semantics Lv42.Protocol CompPoly CPoly
open Lv42.Parameters (Flock.kSkip)

/-! ## The Keccak-f block -/

/-- Log-size of a Keccak-f block's words: `2^11` words of `64` bits, `2^17` positions (`keccakR1csLogSize`). -/
abbrev kWords : ℕ := 11

/-- Cell `w` of block `t` of a column of `2^κ` blocks of `2^11` cells: cell `w + 2^11 t`. -/
def kBlockCell {κ : ℕ} (c : Column (kWords + κ)) (t : Fin (2 ^ κ)) (w : Fin (2 ^ kWords)) : K :=
  c.values[cubeIndex (k := kWords) w t]

/-- The state a block carries at the words `slot l`. -/
def kBlockState {κ : ℕ} (c : Column (kWords + κ)) (t : Fin (2 ^ κ)) (slot : Fin 25 → Fin (2 ^ kWords)) :
    KeccakState :=
  Vector.ofFn fun l ↦ (kBlockCell c t (slot l)).lane

/-- **What the Keccak-f region means**: the block R1CS, its constant position, the port words of each lane, and the
two directions between the region predicate and Keccak-f[1600]. -/
structure KeccakFlockSpec where
  /-- The R1CS of one block of `2^17` positions (`C = I`). -/
  r1cs : BlockR1CS E (Flock.kSkip + kWords)
  /-- The constant wire. -/
  constPos : Fin (2 ^ (Flock.kSkip + kWords))
  /-- The input port word of lane `l`. -/
  inSlot : Fin 25 → Fin (2 ^ kWords)
  /-- The output port word of lane `l`. -/
  outSlot : Fin 25 → Fin (2 ^ kWords)
  /-- Soundness: every block of a column satisfying the predicate holds Keccak-f of its input port at its output
  port. -/
  step_of_holds : ∀ {κ : ℕ} (c : Column (kWords + κ)), BlockR1CS.BatchHolds r1cs constPos (bitTable c) →
    ∀ t, kBlockState c t outSlot = keccakF1600 (kBlockState c t inSlot)
  /-- The honest column of a batch of input states. -/
  gen : {κ : ℕ} → Vector KeccakState (2 ^ κ) → Column (kWords + κ)
  /-- Completeness: the honest column satisfies the predicate. -/
  holds_gen : ∀ {κ : ℕ} (states : Vector KeccakState (2 ^ κ)),
    BlockR1CS.BatchHolds r1cs constPos (bitTable (gen states))
  /-- The honest column's block `t` holds state `t` at its input port. -/
  in_gen : ∀ {κ : ℕ} (states : Vector KeccakState (2 ^ κ)) (t : Fin (2 ^ κ)),
    kBlockState (gen states) t inSlot = states[t]

/-- The constant a `SHA3` input lane differs from its port word by: `END_BIT` for lane 16 (`keccak_slot_offset`). -/
def laneOffset (l : Fin 25) : K := if l.val = endLane then K.ofLane endBit else 0

end KeccakVm

end
