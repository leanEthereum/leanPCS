-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Ported (WP-K) from `formal/KeccakArith/KeccakArith/AComplete.lean` (the leanerVM-`mumbai`-based tree) onto leanVM
-- `3f48028f`'s pins and Clean `b41c196b`.
-- `KeccakVmProofs.Lv42`'s `Protocol/LeanIsa/Read.lean` (leanerVM `mumbai` f0393df4, MIT OR Apache-2.0), for the Keccak
-- VM's instance, all of whose columns are committed.
module

public import KeccakVmProofs.KeccakVm.Instance

/-!
# Reading a committed column

`column_committed`: cell `x` of a column of the Keccak VM's instance is the stack's cell `x` past its block's offset.
-/

@[expose] public section

namespace KeccakArith

open LeanVM.Parameters hiding Opcode minLogMem maxLogMem maxLogBytecode
open KeccakVm KeccakVm.KeccakIsa
open LeanVM.Protocol (Column boolVec boolIndex boolVec_cast)
open Lv42.Protocol (M3Instance)
open Lv42.Protocol.LeanIsa (Sizes)

/-- Cell `x` of a column is the stack's cell `x` past its block's offset. -/
theorem column_committed (prog : KeccakVm.Program) (s : Sizes) (q : Column (keccakIsaμ prog s)) (c : Col)
    (x : Fin (2 ^ kappa prog s c)) :
    ((keccakIsaInstance prog s).column q c).values.get x =
      q.values[x.val + (blocks prog s).offset (blockOf c)]'(by
        have := (blocks prog s).offset_add_pow_le_total (blockOf (prog := prog) (s := s) c)
        have := blocks_fits prog s
        have h1 := x.isLt
        have h2 : 2 ^ kappa prog s c = 2 ^ (blocks prog s).size (blockOf c) := by rw [size_blockOf]
        omega) := by
  have h0 : ((keccakIsaInstance prog s).column q c).values.get x =
      q.values.get (boolIndex ((layout prog s).extend c (boolVec x))) := by
    simp only [M3Instance.column, Lv42.Protocol.Layout.read, Lv42.Protocol.Layout.readWith]
    exact Vector.get_ofFn _ _
  refine h0.trans ?_
  show q.values.get (boolIndex ((blocks prog s).extendPoint (blocks_fits prog s) (blockOf c)
    (Vector.cast (size_blockOf prog s c).symm (boolVec x)))) = _
  rw [boolVec_cast]
  exact (blocks prog s).get_extendPoint (blocks_fits prog s) q (blockOf c) (Fin.cast (by rw [size_blockOf]) x)

end KeccakArith

end
