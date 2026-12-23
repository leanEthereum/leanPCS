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

/-! ## Masks with any words where `T` masks -/

/-- The masked positions of a chunk are `16384` or `4096` or none. -/
theorem maskedInChunk_cases (g c : ℕ) :
    maskedInChunk tKernel g c = 16384 ∨ maskedInChunk tKernel g c = 4096 ∨
      maskedInChunk tKernel g c = 0 := by
  rw [maskedInChunk_t]; split_ifs <;> simp

/-- **The uniform table's word at position `i`** for the free words `W1` and the `κ`-masks `μ`:
position `i` decoded into a lane, a chunk, and a slot and position in the chunk. -/
def tDecode (W1 : (Fin 5 → Bool) → (Fin 20 → Bool) → Bool → Bool → K)
    (μ : (Fin 5 → Bool) → (Fin 20 → Bool) → K) (i : ℕ) : K :=
  let L := i / 4194304
  let c := i % 4194304 / 65536
  let k := i % 65536
  let cnt := maskedInChunk tKernel (L / 2) c
  if L % 2 = 1 then
    (if cnt = 0 then 0 else W1 (natBits 5 (L / 2)) (natBits 20 (c * 16384 + k % cnt))
      (k / cnt % 2 == 1) (k / cnt / 2 == 1))
  else μ (natBits 5 (L / 2)) (natBits 20 (c * 16384 + k))

/-- Decoding a free word's position. -/
theorem tDecode_free (W1 μ) (g X F : ℕ) (_hg : g < 32) (hX : X < 1048576) (hF : F < 4)
    (hon : X % 16384 < maskedInChunk tKernel g (X / 16384)) :
    tDecode W1 μ ((2 * g + 1) * 4194304 + X / 16384 * 65536 +
        (F * maskedInChunk tKernel ((2 * g + 1) / 2) (X / 16384) + X % 16384)) =
      W1 (natBits 5 g) (natBits 20 X) (F % 2 == 1) (F / 2 == 1) := by
  have hg' : (2 * g + 1) / 2 = g := by omega
  have hc : X / 16384 < 64 := by omega
  rw [hg']
  rcases maskedInChunk_cases g (X / 16384) with hcnt | hcnt | hcnt <;> rw [hcnt] at hon ⊢
  · have e1 : ((2 * g + 1) * 4194304 + X / 16384 * 65536 + (F * 16384 + X % 16384)) / 4194304 =
        2 * g + 1 := by omega
    have e2 : ((2 * g + 1) * 4194304 + X / 16384 * 65536 + (F * 16384 + X % 16384)) % 4194304 /
        65536 = X / 16384 := by omega
    have e3 : ((2 * g + 1) * 4194304 + X / 16384 * 65536 + (F * 16384 + X % 16384)) % 65536 =
        F * 16384 + X % 16384 := by omega
    have hr : X % 16384 < 16384 := hon
    have e4 : (F * 16384 + X % 16384) % 16384 = X % 16384 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    have e5 : (F * 16384 + X % 16384) / 16384 = F := by
      rw [Nat.mul_comm, Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt hr, add_zero]
    have e6 : X / 16384 * 16384 + X % 16384 = X := Nat.div_add_mod' X 16384
    unfold tDecode
    simp only [e1, e2, e3]
    simp only [hg', hcnt, show (2 * g + 1) % 2 = 1 by omega, ↓reduceIte,
      show (16384 : ℕ) ≠ 0 by norm_num, e4, e5, e6]
  · have e1 : ((2 * g + 1) * 4194304 + X / 16384 * 65536 + (F * 4096 + X % 16384)) / 4194304 =
        2 * g + 1 := by omega
    have e2 : ((2 * g + 1) * 4194304 + X / 16384 * 65536 + (F * 4096 + X % 16384)) % 4194304 /
        65536 = X / 16384 := by omega
    have e3 : ((2 * g + 1) * 4194304 + X / 16384 * 65536 + (F * 4096 + X % 16384)) % 65536 =
        F * 4096 + X % 16384 := by omega
    have hr : X % 16384 < 4096 := hon
    have e4 : (F * 4096 + X % 16384) % 4096 = X % 16384 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    have e5 : (F * 4096 + X % 16384) / 4096 = F := by
      rw [Nat.mul_comm, Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt hr, add_zero]
    have e6 : X / 16384 * 16384 + X % 16384 = X := Nat.div_add_mod' X 16384
    unfold tDecode
    simp only [e1, e2, e3]
    simp only [hg', hcnt, show (2 * g + 1) % 2 = 1 by omega, ↓reduceIte,
      show (4096 : ℕ) ≠ 0 by norm_num, e4, e5, e6]
  · omega

/-- Decoding a `κ`-mask's position. -/
theorem tDecode_mu (W1 μ) (g X : ℕ) (_hg : g < 32) (hX : X < 1048576) :
    tDecode W1 μ (2 * g * 4194304 + X / 16384 * 65536 + X % 16384) =
      μ (natBits 5 g) (natBits 20 X) := by
  have e1 : (2 * g * 4194304 + X / 16384 * 65536 + X % 16384) / 4194304 = 2 * g := by omega
  have e2 : (2 * g * 4194304 + X / 16384 * 65536 + X % 16384) % 4194304 / 65536 = X / 16384 := by
    omega
  have e3 : (2 * g * 4194304 + X / 16384 * 65536 + X % 16384) % 65536 = X % 16384 := by omega
  unfold tDecode
  simp only [e1, e2, e3, show 2 * g % 2 = 0 by omega, show 2 * g / 2 = g by omega,
    show ¬ (0 = 1) by omega, ↓reduceIte]
  rw [show X / 16384 * 16384 + X % 16384 = X by omega]

/-- **Masks with any words where `T` masks**: free words `W1` on the lanes `a = 1` and `κ`-masks
`μ` on the lanes `a = 0`, zero where the uniform table does not mask, are `tS` and `tA` of some
uniform table. -/
theorem exists_masks_T (W1 : (Fin 5 → Bool) → (Fin 20 → Bool) → Bool → Bool → K)
    (μ : (Fin 5 → Bool) → (Fin 20 → Bool) → K)
    (hW1 : ∀ v x'' f₀ f₁, W1 v x'' f₀ f₁ ≠ 0 → tOn (2 * bitsToNat v + 1) (bitsToNat x'') = true)
    (hμ : ∀ v x'', μ v x'' ≠ 0 → tOn (2 * bitsToNat v) (bitsToNat x'') = true) :
    ∃ masks : Vector K (2 ^ (20 + 1 + 5 + 2)), tS masks.toArray = W1 ∧
      ∀ v, tA masks.toArray (Fin.cons false v) = μ v := by
  refine ⟨Vector.ofFn fun i ↦ tDecode W1 μ i.val, ?_, fun v ↦ ?_⟩
  · funext v x'' f₀ f₁
    have hg := bitsToNat_lt v
    have hX := bitsToNat_lt x''
    unfold tS tFree
    by_cases hon : tOn (2 * bitsToNat v + 1) (bitsToNat x'') = true
    · have hon' := hon
      simp only [tOn, Bool.and_eq_true, decide_eq_true_eq] at hon'
      simp only [hon, ↓reduceIte]
      have hcnt := maskedInChunk_cases ((2 * bitsToNat v + 1) / 2) (bitsToNat x'' / 16384)
      have hF : f₀.toNat + 2 * f₁.toNat < 4 := by cases f₀ <;> cases f₁ <;> simp
      have hlt : (2 * bitsToNat v + 1) * 4194304 + bitsToNat x'' / 16384 * 65536 +
          ((f₀.toNat + 2 * f₁.toNat) *
            maskedInChunk tKernel ((2 * bitsToNat v + 1) / 2) (bitsToNat x'' / 16384) +
            bitsToNat x'' % 16384) < 2 ^ (20 + 1 + 5 + 2) := by
        have : (f₀.toNat + 2 * f₁.toNat) *
            maskedInChunk tKernel ((2 * bitsToNat v + 1) / 2) (bitsToNat x'' / 16384) ≤
            3 * 16384 := Nat.mul_le_mul (by omega) (by rcases hcnt with h | h | h <;> omega)
        norm_num at hg hX ⊢; omega
      rw [Array.getD_eq_getD_getElem?, Vector.getElem?_toArray, Vector.getElem?_eq_getElem hlt,
        Option.getD_some, Vector.getElem_ofFn]
      rw [tDecode_free W1 μ _ _ _ (by norm_num at hg; omega) (by norm_num at hX; omega) hF
        (by have := hon'.2; rwa [show (2 * bitsToNat v + 1) / 2 = bitsToNat v by omega] at this),
        natBits_bitsToNat, natBits_bitsToNat]
      cases f₀ <;> cases f₁ <;> rfl
    · simp only [hon, Bool.false_eq_true, ↓reduceIte]
      by_contra hne
      exact hon (hW1 v x'' f₀ f₁ (Ne.symm hne))
  · funext x''
    have hg := bitsToNat_lt v
    have hX := bitsToNat_lt x''
    have hL : bitsToNat (Fin.cons false v : Fin 6 → Bool) = 2 * bitsToNat v := by
      rw [bitsToNat_cons]; simp
    unfold tA tMu
    simp only [Fin.cons_zero, ↓reduceIte, hL]
    by_cases hon : tOn (2 * bitsToNat v) (bitsToNat x'') = true
    · simp only [hon, ↓reduceIte]
      have hlt : 2 * bitsToNat v * 4194304 + bitsToNat x'' / 16384 * 65536 +
          bitsToNat x'' % 16384 < 2 ^ (20 + 1 + 5 + 2) := by
        norm_num at hg hX ⊢; omega
      rw [Array.getD_eq_getD_getElem?, Vector.getElem?_toArray, Vector.getElem?_eq_getElem hlt,
        Option.getD_some, Vector.getElem_ofFn]
      rw [tDecode_mu W1 μ _ _ (by norm_num at hg; omega) (by norm_num at hX; omega),
        natBits_bitsToNat, natBits_bitsToNat]
    · simp only [hon, Bool.false_eq_true, ↓reduceIte]
      by_contra hne
      exact hon (hμ v x'' (Ne.symm hne))

/-! ## Additivity -/

/-- A word of an array of `ofFn`, any default. -/
theorem getD_ofFn' {α : Type} {n : ℕ} (f : Fin n → α) (i : ℕ) (d : α) :
    (Array.ofFn f).getD i d = if h : i < n then f ⟨i, h⟩ else d := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  split_ifs <;> rfl

/-- A word of a sum of tables. -/
theorem getD_addWords' {m : ℕ} (a b : Vector K m) (j : ℕ) :
    (LeanPcs.Zk.addWords a b).toArray.getD j 0 = a.toArray.getD j 0 + b.toArray.getD j 0 :=
  LeanPcs.Zk.getD_addWords a b j

/-- `T`'s data words are additive in the data. -/
theorem word_tDataOf_add (a b : Vector K tDataLen) (f g x : ℕ) :
    (tDataOf (LeanPcs.Zk.addWords a b).toArray).word tKernel f g x =
      (tDataOf a.toArray).word tKernel f g x + (tDataOf b.toArray).word tKernel f g x := by
  unfold TData.word tDataOf
  simp only [getD_ofFn']
  split_ifs <;> (try simp only [getD_ofFn']) <;> (try split_ifs) <;> (try simp only [getD_ofFn'])
    <;> (try split_ifs) <;> first | simp only [getD_addWords'] | simp

/-- **`T`'s words are additive** in the data and the masks together. -/
theorem tWord_add {M : ℕ} (a b : Vector K tDataLen) (m m' : Vector K M) (X F L : ℕ) :
    tWord (tDataOf (LeanPcs.Zk.addWords a b).toArray) (LeanPcs.Zk.addWords m m').toArray X F L =
      tWord (tDataOf a.toArray) m.toArray X F L + tWord (tDataOf b.toArray) m'.toArray X F L := by
  unfold tWord
  simp only [LeanPcs.Zk.getD_addWords, word_tDataOf_add]
  split_ifs <;> ring

/-- Two tables with the same cells are equal. -/
theorem eq_of_cells {e : ℕ} (a b : Vector K (2 ^ (e + 7))) (h : ∀ x hb u, cell a x hb u = cell b x hb u) :
    a = b := by
  refine Vector.ext fun i hi ↦ ?_
  obtain ⟨⟨x, hb, u⟩, hp⟩ := (idx_bijective (e := e)).2 ⟨i, hi⟩
  have hi' : idx x hb u = i := congrArg Fin.val hp
  have := h x hb u
  unfold cell at this
  simp only [hi'] at this
  exact this

/-- **`T`'s table is additive** in the data and the masks together. -/
theorem tTab_add {n : ℕ} (a b : Vector K tDataLen) (m m' : Vector K (2 ^ (n + 2))) :
    tTab (LeanPcs.Zk.addWords a b) (LeanPcs.Zk.addWords m m') =
      LeanPcs.Zk.addWords (tTab a m) (tTab b m') := by
  refine Vector.ext fun i hi ↦ ?_
  rw [LeanPcs.Zk.addWords_getElem _ _ i hi]
  simp only [tTab, Vector.getElem_ofFn]
  by_cases hlt : i < 268435456
  · obtain ⟨L, F, X, hX, hF, hL, rfl⟩ : ∃ L F X, X < 1048576 ∧ F < 4 ∧ L < 64 ∧
        i = X + 1048576 * F + 4194304 * L :=
      ⟨i / 4194304, i / 1048576 % 4, i % 1048576, Nat.mod_lt _ (by norm_num),
        Nat.mod_lt _ (by norm_num), by omega, by omega⟩
    rw [tTable_getD _ _ _ _ _ hX hF hL, tTable_getD _ _ _ _ _ hX hF hL,
      tTable_getD _ _ _ _ _ hX hF hL, tWord_add]
  · have hsz : ∀ dt (ms : Array K), (tTable tKernel dt (tMaskWords tKernel ms)).size ≤ i :=
      fun dt ms ↦ by simp [tTable, show tKernel + 4 = 28 from rfl]; omega
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (hsz _ _),
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (hsz _ _),
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (hsz _ _)]
    simp

end Membership.Zk.T

end
