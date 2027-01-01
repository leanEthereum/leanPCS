module

public import LeanPCS.Spec.LeanIsa

/-!
# The program of a bytecode

The decoder of `Spec.LeanIsa.bytecodeWords` gives the program whose bytecode is a list of words. It reads only the slots
that an instruction uses, and `middle-setup-diff capacity` checks at the deployment that the bytecode of the decoded
program is the words that the Rust writes.
-/

@[expose] public section

namespace LeanPCS.Spec.Inner

open Spec.Field Spec.LeanIsa

/-- The flags of a `KECCAK` flag word (`keccakFlagWord`), or `none` for a combination that is not valid. -/
def keccakFlagsOf (w : K) : Option KeccakFlags :=
  let bit (j : Nat) : Bool := w.lane.toNat.testBit j
  let f : KeccakFlagBits := ⟨bit 0, bit 1, bit 2, bit 3, bit 4, (List.finRange 8).find? (bit <| 5 + ·.val)⟩
  if h : f.valid then some ⟨f, h⟩ else none

/-- The instruction of sixteen slots (`instructionSlots`), with the opcode at slot 3 and the operands after it. -/
def instructionOf (v : Vector K 16) : Option LeanIsaInstruction := do
  match ← [Opcode.xor, .mulNative, .setConstant, .deref, .jump, .keccak].find? (·.busCode = v[3]) with
  | .xor => some (.xor v[4] v[5] v[6])
  | .mulNative => some (.mulNative v[4] v[5] v[6])
  | .setConstant => some (.setConstant v[4] (E.ofLimbs v[5] v[6] v[7]))
  | .deref => (.deref v[4] v[5] v[6]) <$> [DerefMode.cell, .pc, .fp].find? (derefFlags · = (v[7], v[8]))
  | .jump => some (.jump v[4] v[5] v[6])
  | .keccak => (.keccak (fun j ↦ v[4 + j.val]) v[8] v[9] v[10] v[11] (fun j ↦ v[12 + j.val])) <$> keccakFlagsOf v[14]

/-- The program of a bytecode (`bytecodeWords`), with slot `s` of instruction `i` at word `i + 2^logSize · s`. -/
def programOf (words : List K) : Option LeanIsaProgram := do
  let logSize := (words.length / 16).log2
  let words := words.toArray
  if h : logSize ≤ maxLogBytecode then
    let instructions ← Vector.ofFnM fun (i : Fin (2 ^ logSize)) ↦
      instructionOf (Vector.ofFn fun s ↦ words.getD (i + 2 ^ logSize * s) 0)
    return ⟨logSize, h, (instructions[·])⟩
  else none

end LeanPCS.Spec.Inner

end
