-- Ported from `formal/legacy/UniKeccakSound/UniKeccakSound/FlockInterfaceK.lean` (its definition `KFlockHolds`
-- only; the interface `KFlockSound` there rests on the legacy chain programs and is not ported): leanVM module style.
-- Its origin, as the legacy header gave it:
-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import KeccakVmProofs.KeccakVm.Block
public import KeccakVmProofs.Lv42.Protocol.Spine.Instance
public import KeccakVmProofs.Lv42.Protocol.ToArkLib.Flock.BlockR1CS

@[expose] public section

/-!
# What Flock establishes of the Keccak-f block's column

`KFlockHolds F κ qf`: every block of `2^17` bits of `q_flock` (`2^(11 + κ)` cells, `64` bits a cell) satisfies the
Keccak-f block's R1CS and holds `1` at its constant position (`KeccakAux`'s first conjunct on `QFLOCK`).
-/

namespace UniKeccakSound

open LeanVM.Parameters LeanVM.Protocol

/-- **What the Flock phase establishes** of a column of `2^(11 + κ)` cells: every block of `2^17` bits, packed `64`
to a cell, satisfies the Keccak-f block's R1CS and holds `1` at its constant position (`KeccakAux`'s first conjunct
on `QFLOCK`). -/
def KFlockHolds (F : KeccakVm.KeccakFlockSpec) (κ : ℕ) (qf : Column (KeccakVm.kWords + κ)) : Prop :=
  Lv42.Protocol.BlockR1CS.BatchHolds F.r1cs F.constPos (Lv42.Protocol.bitTable qf)

end UniKeccakSound

end
