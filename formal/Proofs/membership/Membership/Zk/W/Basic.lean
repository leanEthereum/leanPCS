module

public import PcsUse

/-!
# Tables on the low bits, and the groups of `W`'s pruned layout

`W`'s pruned layout (`Spec.Membership.wTable`, `docs/night/mmask.md` §2) keeps masks only at the
first `2^12` cells of a half lane (`shortRun = 4096`), and at the first `2^6` cells of the half
`h = 1` of the short partner lanes (`hRun = 64`). The constructions of the cancelling masks build
such half lanes as tables of `r` bits extended by zeros to `e` bits (`lowExt`), whose lanes and
extensions are those of the `r`-bit tables (`laneEval_lowExt`, `mleK_lowExt`).

The groups of lanes (`docs/night/mmask.md` §2): `D = {0, 1, 2, 3}` (`partnerDense`),
`S = {4, 8, 16, 17, 18, 19}` (`partnerShort`), `G = D ∪ S`; the lanes `L` that are not zero: every
data lane (`a = 0`) and the partner lanes of `G`.
-/

@[expose] public section

namespace Membership.Zk.W

open LeanVM.Parameters LeanVM.Protocol.Whir LeanPcs.Zk LeanPcs.ZkAlg

/-! ## Tables on the low bits -/

/-- The table of `s` bits that is `1` at the all-zero point and `0` elsewhere. -/
def δ0 {s : ℕ} : (Fin s → Bool) → K := fun y ↦ if y = (fun _ ↦ false) then 1 else 0

/-- `δ0`'s extension at `q` is `Π_b (1 − q_b)`. -/
theorem mleK_δ0 {s : ℕ} (q : Fin s → E) :
    mleK (δ0 : (Fin s → Bool) → K) q = ∏ b, (1 - q b) := by
  unfold mleK mle
  rw [Finset.sum_eq_single (fun _ ↦ false) (fun y _ hy ↦ by simp [δ0, hy]) (by simp)]
  simp [δ0, cubeEq]

/-- `δ0`'s lane at any point is `1`. -/
theorem novel_δ0 {s : ℕ} (Wd : Fin s → K) : LeanPcs.ZkAlg.novel Wd (δ0 : (Fin s → Bool) → K) = 1 := by
  unfold LeanPcs.ZkAlg.novel
  rw [Finset.sum_eq_single (fun _ ↦ false) (fun y _ hy ↦ by simp [δ0, hy]) (by simp)]
  simp [δ0, prodW]

/-- The normalized subspace polynomials of `r + s` bits are those of `r` bits and `s` more. -/
theorem hatW_append (r s : ℕ) :
    Fin.append (hatW r) (fun (i : Fin s) (y : K) ↦ normVanishingAt (r + i) y) = hatW (r + s) := by
  funext b y
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) b <;> simp [hatW]

/-- **A table of `r` bits on the low bits of `e`**, zero where a bit `≥ r` is set. -/
def lowExt (r : ℕ) {e : ℕ} (h : r ≤ e) (A : (Fin r → Bool) → K) : (Fin e → Bool) → K := fun x ↦
  if ∀ b : Fin e, r ≤ b.val → x b = false then A (fun b ↦ x (Fin.castLE h b)) else 0

/-- On `r + s` bits, `lowExt` is the tensor with `δ0`. -/
theorem lowExt_eq_tensor {r s : ℕ} (A : (Fin r → Bool) → K) :
    lowExt r (Nat.le_add_right r s) A = tensor A δ0 := by
  funext z
  simp only [lowExt, tensor, δ0]
  have key : (∀ b : Fin (r + s), r ≤ b.val → z b = false) ↔
      (fun b : Fin s ↦ z (Fin.natAdd r b)) = fun _ ↦ false := by
    constructor
    · intro hz; funext b; exact hz _ (by simp)
    · intro h b hb
      have := congrFun h ⟨b.val - r, by omega⟩
      rwa [show Fin.natAdd r ⟨b.val - r, by omega⟩ = b from Fin.ext (by simp; omega)] at this
  split_ifs with h1 h2 h2
  · rw [mul_one]; rfl
  · exact absurd (key.1 h1) h2
  · exact absurd (key.2 h2) h1
  · rw [mul_zero]

/-- `lowExt` is additive. -/
theorem lowExt_add (r : ℕ) {e : ℕ} (h : r ≤ e) (A A' : (Fin r → Bool) → K) :
    lowExt r h (A + A') = lowExt r h A + lowExt r h A' := by
  funext x
  simp only [lowExt, Pi.add_apply]
  split_ifs <;> simp

/-- `lowExt` commutes with scalars. -/
theorem lowExt_smul (r : ℕ) {e : ℕ} (h : r ≤ e) (c : K) (A : (Fin r → Bool) → K) :
    lowExt r h (c • A) = c • lowExt r h A := by
  funext x
  simp only [lowExt, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- `lowExt` of zero is zero. -/
theorem lowExt_zero (r : ℕ) {e : ℕ} (h : r ≤ e) :
    lowExt r h (0 : (Fin r → Bool) → K) = 0 := by
  funext x
  simp only [lowExt, Pi.zero_apply]
  split_ifs <;> rfl

/-- `lowExt` as a `K`-linear map. -/
def lowExtLin (r : ℕ) {e : ℕ} (h : r ≤ e) : ((Fin r → Bool) → K) →ₗ[K] ((Fin e → Bool) → K) where
  toFun := lowExt r h
  map_add' := lowExt_add r h
  map_smul' := lowExt_smul r h

/-- A point of `K`'s cube with no bit set at or above `r` is below `2^r`. -/
theorem bitsToNat_lt_of_high {r e : ℕ} (x : Fin e → Bool)
    (hx : ∀ b : Fin e, r ≤ b.val → x b = false) : bitsToNat x < 2 ^ r := by
  refine Nat.lt_pow_two_of_testBit _ fun i hi ↦ ?_
  by_cases hie : i < e
  · rw [show i = (⟨i, hie⟩ : Fin e).val from rfl, testBit_bitsToNat]
    exact hx _ hi
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitsToNat_lt x)
      (Nat.pow_le_pow_right (by norm_num) (by omega)))

/-- **A cell where `lowExt` is not zero is below `2^r`.** -/
theorem lt_of_lowExt_ne_zero {r e : ℕ} {h : r ≤ e} {A : (Fin r → Bool) → K} {x : Fin e → Bool}
    (hx : lowExt r h A x ≠ 0) : bitsToNat x < 2 ^ r := by
  refine bitsToNat_lt_of_high x fun b hb ↦ ?_
  by_contra hc
  apply hx
  have hn : ¬ ∀ b : Fin e, r ≤ b.val → x b = false := fun hall ↦ hc (hall b hb)
  simp only [lowExt, hn, ↓reduceIte]

/-- **The lane of `lowExt`** at a point of `K` is the lane of the table of `r` bits. -/
theorem laneEval_lowExt {r e : ℕ} (h : r ≤ e) (A : (Fin r → Bool) → K) (y : K) :
    laneEval (hatW e) (lowExt r h A) y = laneEval (hatW r) A y := by
  obtain ⟨s, rfl⟩ : ∃ s, e = r + s := ⟨e - r, by omega⟩
  rw [lowExt_eq_tensor, ← hatW_append r s, laneEval, append_apply_fun, novel_tensor, novel_δ0,
    mul_one]
  rfl

/-- **The extension of `lowExt`** at a point is the extension of the table of `r` bits at the
point's low coordinates times `Π_{b ≥ r} (1 − p_b)`. -/
theorem mleK_lowExt {r e : ℕ} (h : r ≤ e) (A : (Fin r → Bool) → K) (p : Fin e → E) :
    mleK (lowExt r h A) p = mleK A (fun b ↦ p (Fin.castLE h b)) *
      ∏ b : Fin (e - r), (1 - p ⟨r + b.val, by omega⟩) := by
  obtain ⟨s, rfl⟩ : ∃ s, e = r + s := ⟨e - r, by omega⟩
  have hp : p = Fin.append (fun b : Fin r ↦ p (Fin.castAdd s b)) (fun b : Fin s ↦ p (Fin.natAdd r b)) :=
    (Fin.append_castAdd_natAdd (f := p)).symm
  conv_lhs => rw [hp]
  rw [lowExt_eq_tensor, mleK_tensor, mleK_δ0]
  congr 1
  refine Fintype.prod_equiv (finCongr (by omega)) _ _ fun b ↦ ?_
  congr 2

/-- `Π_{b ≥ r} (1 − p_b)` is not zero when no coordinate of `p` is `1`. -/
theorem prod_one_sub_ne_zero {r e : ℕ} (p : Fin e → E) (hp : ∀ b, p b ≠ 1) :
    ∏ b : Fin (e - r), (1 - p ⟨r + b.val, by omega⟩) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ ↦ sub_ne_zero.2 (Ne.symm (hp _))

/-- A coordinate outside `K` is not `1`. -/
theorem ne_one_of_notMem {x : E} (hx : x ∉ Set.range (algebraMap K E)) : x ≠ 1 :=
  fun h ↦ hx ⟨1, by rw [h, map_one]⟩

/-- **Tables on `r` low bits reach `E` at a point** whose coordinates `b₁ ≠ b₂ < r` are outside
`K` and whose coordinates at or above `r` are not `1`. -/
theorem lowExt_surjective {r e : ℕ} (h : r ≤ e) (p : Fin e → E) {b₁ b₂ : Fin r} (hb : b₁ ≠ b₂)
    (h₁ : p (Fin.castLE h b₁) ∉ Set.range (algebraMap K E))
    (h₂ : p (Fin.castLE h b₂) ∉ Set.range (algebraMap K E))
    (hhigh : ∀ b : Fin e, r ≤ b.val → p b ≠ 1) (v : E) :
    ∃ A : (Fin r → Bool) → K, mleK (lowExt r h A) p = v := by
  have hc : ∏ b : Fin (e - r), (1 - p ⟨r + b.val, by omega⟩) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun b _ ↦ sub_ne_zero.2 (Ne.symm (hhigh _ (by simp)))
  obtain ⟨A, hA⟩ := mleK_surjective_of_two (fun b ↦ p (Fin.castLE h b)) hb h₁ h₂
    (v / ∏ b : Fin (e - r), (1 - p ⟨r + b.val, by omega⟩))
  exact ⟨A, by rw [mleK_lowExt, show mleK A _ = _ from hA, div_mul_cancel₀ _ hc]⟩

/-! ## The groups and lanes of `W`'s pruned layout -/

/-- `D` (`partnerDense`), by the group's number. -/
def gD (g : ℕ) : Bool := decide (g < 4)

/-- `S` (`partnerShort`), by the group's number. -/
def gS (g : ℕ) : Bool := [4, 8, 16, 17, 18, 19].contains g

/-- `G = D ∪ S`, by the group's number: the groups whose partner lanes are masked. -/
def gG (g : ℕ) : Bool := gD g || gS g

/-- `D`: the groups whose partner lanes are dense. -/
def inD (v : Fin 5 → Bool) : Bool := gD (bitsToNat v)

/-- `S`: the groups whose partner lanes are short. -/
def inS (v : Fin 5 → Bool) : Bool := gS (bitsToNat v)

/-- `G`: the groups whose partner lanes are masked. -/
def inG (v : Fin 5 → Bool) : Bool := gG (bitsToNat v)

/-- `L`: the lanes that are not zero: the data lanes (`u_0 = 0`) and the partner lanes of `G`. -/
def inL (u : Fin 6 → Bool) : Bool := !u 0 || inG (Fin.tail u)

/-- The run of every half lane's masks, `shortRun = 2^12` cells: `lowBits + 3`. -/
abbrev runBits : ℕ := lowBits + 3

/-- The run of the short partner lanes' masks at `h = 1`, `hRun = 2^6` cells. -/
abbrev hRunBits : ℕ := 6

/-- **Where `W`'s pruned layout has masks, by cells** (`Spec.Membership.wTable`): the half `h = 0`
of the lanes of `L` at the cells below `2^12`; the half `h = 1` of the partner lanes of `D`, and of
those of `S` at the cells below `2^6`. (The half `h = 1` of a data lane holds the data.) -/
def wSupp {e : ℕ} (x : Fin e → Bool) (h : Bool) (u : Fin 6 → Bool) : Bool :=
  if h = false then inL u && decide (bitsToNat x < 2 ^ runBits)
  else u 0 && (inD (Fin.tail u) || (inS (Fin.tail u) && decide (bitsToNat x < 2 ^ hRunBits)))

/-- `wSupp` by the index `i` of a word of a table of `e + 7` variables: cell `i mod 2^e`, half
`⌊i / 2^e⌋ mod 2`, lane `⌊i / 2^(e+1)⌋`. -/
def wOn (e i : ℕ) : Bool :=
  let x := i % 2 ^ e
  let h := i / 2 ^ e % 2
  let lane := i / 2 ^ (e + 1)
  if h = 0 then (lane % 2 == 0 || gG (lane / 2)) && decide (x < 2 ^ runBits)
  else lane % 2 == 1 && (gD (lane / 2) || (gS (lane / 2) && decide (x < 2 ^ hRunBits)))

/-- **`W`'s pruned masks**: the words of `ρ` where `W`'s layout has masks (`wOn`, the data of `2^n`
words, `e = n − 5`), zero elsewhere. -/
def pruneW {n : ℕ} (ρ : Vector K (2 ^ (n + 2))) : Vector K (2 ^ (n + 2)) :=
  Vector.ofFn fun i ↦ if wOn (n - 5) i.val then ρ[i] else 0

/-- `wOn` at the index of a cell is `wSupp`. -/
theorem wOn_idx {e : ℕ} (x : Fin e → Bool) (h : Bool) (u : Fin 6 → Bool) :
    wOn e (idx x h u) = wSupp x h u := by
  have hx := bitsToNat_lt x
  have hmod : idx x h u % 2 ^ e = bitsToNat x := by
    unfold idx; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have hdiv : idx x h u / 2 ^ e = h.toNat + 2 * bitsToNat u := by
    unfold idx
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx, zero_add]
  have hh : idx x h u / 2 ^ e % 2 = h.toNat := by
    rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by cases h <;> simp)]
  have hlane : idx x h u / 2 ^ (e + 1) = bitsToNat u := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul, hdiv, Nat.add_mul_div_left _ _ (by norm_num),
      Nat.div_eq_of_lt (by cases h <;> simp), zero_add]
  have hu0 : bitsToNat u % 2 = (u 0).toNat := bitsToNat_mod_two u
  have hg : bitsToNat u / 2 = bitsToNat (Fin.tail u) := bitsToNat_div_two u
  simp only [wOn, hmod, hh, hlane, hu0, hg]
  unfold wSupp inL inG inD inS
  cases h <;> cases hu : u 0 <;> simp

/-- **The cells of `pruneW`**: `ρ`'s where `W`'s layout has masks (`wSupp`), zero elsewhere. -/
theorem cell_pruneW {e : ℕ} (ρ : Vector K (2 ^ (e + 5 + 2))) (x : Fin e → Bool) (h : Bool)
    (u : Fin 6 → Bool) :
    cell (pruneW ρ) x h u = if wSupp x h u then cell ρ x h u else 0 := by
  unfold pruneW
  rw [← wOn_idx x h u]
  unfold cell
  rw [Vector.getElem_ofFn, Nat.add_sub_cancel]
  rfl

/-- `pruneW` is additive. -/
theorem pruneW_add {n : ℕ} (ρ ρ' : Vector K (2 ^ (n + 2))) :
    pruneW (Vector.zipWith (· + ·) ρ ρ') = Vector.zipWith (· + ·) (pruneW ρ) (pruneW ρ') := by
  ext i hi
  simp only [pruneW, Vector.getElem_ofFn, Vector.getElem_zipWith]
  split_ifs <;> simp

/-- **Masks of `W`'s pruned layout with any cells where it has masks**: for words `M` by cells,
zero where `W`'s layout has no masks, some `ρ` has `pruneW ρ`'s cells outside the data `M`. -/
theorem exists_masks_W {e : ℕ} (M : (Fin e → Bool) → Bool → (Fin 6 → Bool) → K)
    (hM : ∀ x h u, ¬ (h = true ∧ u 0 = false) → wSupp x h u = false → M x h u = 0) :
    ∃ ρ : Vector K (2 ^ (e + 5 + 2)),
      ∀ x h u, ¬ (h = true ∧ u 0 = false) → cell (pruneW ρ) x h u = M x h u := by
  obtain ⟨ρ, -, hρ⟩ := exists_masks (e := e) M
  refine ⟨ρ, fun x h u hc ↦ ?_⟩
  rw [cell_pruneW]
  cases hs : wSupp x h u
  · exact (hM x h u hc hs).symm
  · exact hρ x h u hc

end Membership.Zk.W

end
