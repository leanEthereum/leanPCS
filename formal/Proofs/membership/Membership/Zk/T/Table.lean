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

/-! ## The table by cells -/

/-- **`T`'s table** of data of `tDataLen` words and a uniform table of `2^(n+2)` words: `tTable` of
the data (`tDataOf`) and of the masks read at their positions (`tMaskWords`). -/
def tTab {n : ℕ} (data : Vector K tDataLen) (masks : Vector K (2 ^ (n + 2))) :
    Vector K (2 ^ (n + 2)) :=
  Vector.ofFn fun i ↦
    (tTable tKernel (tDataOf data.toArray) (tMaskWords tKernel masks.toArray)).getD i.val 0

/-- The bits of a number as a cube point. -/
def natBits (m k : ℕ) : Fin m → Bool := fun b ↦ k.testBit b

theorem natBits_bitsToNat {m : ℕ} (v : Fin m → Bool) : natBits m (bitsToNat v) = v :=
  funext fun b ↦ testBit_bitsToNat v b

/-- **The index of `T`'s cell** `(x, h, u)`: in-lane position `⟨pos x⟩`, slot `f₀ + 2h`, lane
`⟨u⟩`. -/
theorem idx_t (x : Fin (20 + 1) → Bool) (h : Bool) (u : Fin 6 → Bool) :
    idx x h u = bitsToNat (pos x) + 1048576 * ((f0 x).toNat + 2 * h.toNat) +
      4194304 * bitsToNat u := by
  have hx : bitsToNat x = bitsToNat (pos x) + 2 ^ 20 * (f0 x).toNat := by
    conv_lhs => rw [← append_pos_f0 x]
    exact nat_append_one _ _
  unfold idx
  rw [hx]
  norm_num
  ring

/-- **`T`'s table by cells**: the word at in-lane position `⟨pos x⟩`, slot `f₀ + 2h`, lane `⟨u⟩`. -/
theorem cell_tTab (data : Vector K tDataLen) (masks : Vector K (2 ^ (20 + 1 + 5 + 2)))
    (x : Fin (20 + 1) → Bool) (h : Bool) (u : Fin 6 → Bool) :
    cell (tTab (n := 20 + 1 + 5) data masks) x h u =
      tWord (tDataOf data.toArray) masks.toArray (bitsToNat (pos x))
        ((f0 x).toNat + 2 * h.toNat) (bitsToNat u) := by
  have hX := bitsToNat_lt (pos x)
  have hL := bitsToNat_lt u
  have hF : (f0 x).toNat + 2 * h.toNat < 4 := by
    cases f0 x <;> cases h <;> simp
  unfold cell tTab
  rw [Vector.getElem_ofFn]
  simp only
  rw [idx_t, tTable_getD _ _ _ _ _ (by simpa using hX) hF (by simpa using hL)]

/-! ## The parts of the words -/

/-- Whether the uniform table masks in-lane position `X` of lane `L`. -/
def tOn (L X : ℕ) : Bool :=
  tLaneMasked (L % 2) (L / 2) && decide (X % 16384 < maskedInChunk tKernel (L / 2) (X / 16384))

/-- The `κ`-mask of in-lane position `X` of a lane `a = 0`. -/
def tMu (masks : Array K) (L X : ℕ) : K :=
  if tOn L X then masks.getD (L * 4194304 + X / 16384 * 65536 + X % 16384) 0 else 0

/-- The free word of slot `F` at in-lane position `X` of a lane `a = 1`. -/
def tFree (masks : Array K) (L X F : ℕ) : K :=
  if tOn L X then
    masks.getD (L * 4194304 + X / 16384 * 65536 +
      (F * maskedInChunk tKernel (L / 2) (X / 16384) + X % 16384)) 0
  else 0

/-- `T`'s data in the cells: the data words of the slots `0, 1, 2`, nothing at slot `3`. -/
def tD (dt : TData) : (Fin 5 → Bool) → (Fin 20 → Bool) → Bool → Bool → K := fun v x'' f₀ f₁ ↦
  if f₀ = true ∧ f₁ = true then 0
  else dt.word tKernel (f₀.toNat + 2 * f₁.toNat) (bitsToNat v) (bitsToNat x'')

/-- `T`'s `κ`-masks in the cells: on the lanes `a = 0`. -/
def tA (masks : Array K) : (Fin 6 → Bool) → (Fin 20 → Bool) → K := fun u x'' ↦
  if u 0 = false then tMu masks (bitsToNat u) (bitsToNat x'') else 0

/-- `T`'s free words in the cells: on the lanes `a = 1`. -/
def tS (masks : Array K) : (Fin 5 → Bool) → (Fin 20 → Bool) → Bool → Bool → K :=
  fun v x'' f₀ f₁ ↦ tFree masks (2 * bitsToNat v + 1) (bitsToNat x'') (f₀.toNat + 2 * f₁.toNat)

/-- **`T`'s words are `tCells`** of its data, free words and `κ`-masks. -/
theorem tWord_eq (dt : TData) (masks : Array K) (x : Fin (20 + 1) → Bool) (h : Bool)
    (u : Fin 6 → Bool) :
    tWord dt masks (bitsToNat (pos x)) ((f0 x).toNat + 2 * h.toNat) (bitsToNat u) =
      tCells (tD dt) (tS masks) (tA masks) x h u := by
  have hu := bitsToNat_eq_cons u
  have hmod : bitsToNat u % 2 = (u 0).toNat := bitsToNat_mod_two u
  have hdiv : bitsToNat u / 2 = bitsToNat (Fin.tail u) := bitsToNat_div_two u
  unfold tWord tCells dsPart tA tS tD tFree tMu tOn
  cases hu0 : u 0
  · have h1 : ¬ bitsToNat u % 2 = 1 := by rw [hmod, hu0]; simp
    simp only [↓reduceIte, hmod, hu0, hdiv]
    cases f0 x <;> cases h <;> simp [kap]
  · have h1 : bitsToNat u % 2 = 1 := by rw [hmod, hu0]; simp
    have hL : 2 * bitsToNat (Fin.tail u) + 1 = bitsToNat u := by rw [hu, hu0]; simp; ring
    simp only [h1, ↓reduceIte, hdiv, hL, Bool.true_eq_false]
    simp

end Membership.Zk.T

end
