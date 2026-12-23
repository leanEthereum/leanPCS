module

public import Membership.Zk.T.Conds

/-!
# `T`'s deployed table, by cells

`Spec.Membership.tTable` at the deployed size (`m = 24`: `2^20` in-lane positions, chunks of
`2^14`, `T`'s short run `4096`), its words read from the uniform table at the positions
`tMaskWords` gives them. `tWord`: the word at in-lane position `X`, slot `F`, lane `L`
(`tTable_getD`).
-/

@[expose] public section

namespace Membership.Zk.T

open LeanVM.Parameters LeanVM.Protocol.Whir LeanPcs LeanPcs.Zk LeanPcs.ZkAlg Membership.Zk.W
open Spec.Membership LeanPcs.Zk.Masked

theorem kernelBits_t : kernelBits tKernel = 20 := rfl

theorem maskChunk_t : maskChunk tKernel = 16384 := rfl

theorem maskRun_t : maskRun tKernel = 4096 := by decide

/-- The masked positions of a chunk: the whole chunk in the groups `0 … 3`, the first `4096`
positions of chunk `0` elsewhere. -/
theorem maskedInChunk_t (g c : ℕ) :
    maskedInChunk tKernel g c = if g < 4 then 16384 else if c = 0 then 4096 else 0 := by
  unfold maskedInChunk
  rw [maskChunk_t, maskRun_t, kernelBits_t]
  simp only [maskGroups]
  norm_num only
  split_ifs <;> omega

/-- **The word of `T`'s table** at in-lane position `X`, slot `F`, lane `L`, from the data and the
uniform table. -/
def tWord (dt : TData) (masks : Array K) (X F L : ℕ) : K :=
  let c := X / 16384
  let j := X % 16384
  let count := maskedInChunk tKernel (L / 2) c
  let on := tLaneMasked (L % 2) (L / 2) && decide (j < count)
  if L % 2 = 1 then (if on then masks.getD (L * 4194304 + c * 65536 + (F * count + j)) 0 else 0)
  else
    let mu := if on then masks.getD (L * 4194304 + c * 65536 + j) 0 else 0
    if F = 3 then mu else dt.word tKernel F (L / 2) X + (if F = 1 then 0 else mu)

/-- A word of the masks of a chunk, read from the uniform table. -/
theorem tMaskWords_getD (masks : Array K) (L c k : ℕ) (hk : k < 65536) :
    (tMaskWords tKernel masks L c).getD k 0 = masks.getD (L * 4194304 + c * 65536 + k) 0 := by
  have hk' : k < 4 * maskChunk tKernel := by rw [maskChunk_t]; omega
  unfold tMaskWords
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hk', Option.getD_some]
  simp only [kernelBits_t, maskChunk_t]
  norm_num

/-- **`tTable`'s words** at `X + 2^20 F + 2^22 L`. -/
theorem tTable_getD (dt : TData) (masks : Array K) (X F L : ℕ) (hX : X < 1048576) (hF : F < 4)
    (hL : L < 64) :
    (tTable tKernel dt (tMaskWords tKernel masks)).getD (X + 1048576 * F + 4194304 * L) 0 =
      tWord dt masks X F L := by
  have hi : X + 1048576 * F + 4194304 * L < 2 ^ (tKernel + 4) := by
    rw [show tKernel + 4 = 28 from rfl]; norm_num; omega
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa [tTable] using hi),
    Option.getD_some]
  simp only [tTable, Array.getElem_ofFn, kernelBits_t, maskChunk_t]
  norm_num only
  have e1 : (X + 1048576 * F + 4194304 * L) / 4194304 = L := by omega
  have e2 : (X + 1048576 * F + 4194304 * L) % 1048576 = X := by omega
  have e3 : (X + 1048576 * F + 4194304 * L) / 1048576 % 4 = F := by omega
  have hcount : maskedInChunk tKernel (L / 2) (X / 16384) ≤ 16384 := by
    rw [maskedInChunk_t]; split_ifs <;> omega
  simp only [e1, e2, e3]
  unfold tWord
  by_cases ha : L % 2 = 1
  · simp only [ha, ↓reduceIte]
    split_ifs with hon
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hon
      have hj := hon.2
      generalize maskedInChunk tKernel (L / 2) (X / 16384) = cnt at hj hcount ⊢
      have hF : F * cnt ≤ 3 * 16384 := Nat.mul_le_mul (by omega) hcount
      rw [tMaskWords_getD _ _ _ _ (by omega)]
    · rfl
  · simp only [ha, ↓reduceIte]
    rw [tMaskWords_getD _ _ _ _ (by omega)]

end Membership.Zk.T

end
