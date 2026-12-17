-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-C; `docs/ZK_PLAIN_WHIR.md` §1–§2). Built on leanerVM `mumbai`'s
-- (6175f1a0, MIT OR Apache-2.0) encoding (`encKAt`, `blockK`, `bitsToNat`, `novelAt_bitsToNat`).
import MaskHA.Steer
import ZkAlg.Bridge
import PlainView.Lines
import PlainView.Linear
import V5zCore.Hiding

/-!
# A table of `e + 7` variables by its cells `(x, h, u)`

The `h, a` layout's table (`ZK_PLAIN_WHIR.md` §2) has `e = n − 7` low in-lane bits `x`, the top in-lane bit `h`
(coordinate `e`) and six lane bits `u` (coordinates `e + 1 … e + 6`; `u 0` is `a`, the first bit WHIR folds). Cell
`(x, h, u)` is word `⟨x⟩ + 2^e (h + 2 ⟨u⟩)` (`idx`). Everything the view reads is a function of the cells:

* `eval_cells`: the table's polynomial at `w`, `Σ_h eq(w_h, h) Σ_u eq(w_lane, u) · L_{h,u}(w_lo)` with
  `L_{h,u} = mleK (cell · h u)`;
* `leaf_cells`: word `j` of leaf `π` is lane `u = 63 − j` at `y = y_π`, `A_u(y) + Ŵ_e(y) B_u(y)` with `A_u`, `B_u`
  the lane's `h = 0`, `h = 1` halves in the novel basis (`laneEval`);
* `fold₁_eq_zero`: `f₁ = 0` when `Σ_u eq(α, u) cell(x, h, u) = 0` for every `x, h`;
* `cell_dataOf`, `cell_maskOf`, `cell_mkMask`: the layout's two maps by cells, and a mask with any cells off the
  data's.
-/

set_option linter.unusedSectionVars false

namespace MaskHA

open V5zCore ZkAlg LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.Whir.Complete

noncomputable section

variable {e : ℕ}

/-! ## Cells and their indices -/

/-- `⟨x⟩`, mumbai's `bitsToNat`. -/
abbrev nat {κ : ℕ} (x : Fin κ → Bool) : ℕ := LeanVM.Protocol.Whir.bitsToNat x

theorem nat_lt {κ : ℕ} (x : Fin κ → Bool) : nat x < 2 ^ κ := LeanVM.Protocol.Whir.bitsToNat_lt x

theorem testBit_nat {κ : ℕ} (x : Fin κ → Bool) (i : Fin κ) : (nat x).testBit i = x i :=
  LeanVM.Protocol.Whir.testBit_bitsToNat x i

/-- The word of cell `(x, h, u)`: `⟨x⟩ + 2^e (h + 2 ⟨u⟩)`. -/
def idx (x : Fin e → Bool) (h : Bool) (u : Fin 6 → Bool) : ℕ := nat x + 2 ^ e * (h.toNat + 2 * nat u)

theorem idx_lt (x : Fin e → Bool) (h : Bool) (u : Fin 6 → Bool) : idx x h u < 2 ^ (e + 7) := by
  have h1 := nat_lt x
  have h2 : h.toNat + 2 * nat u ≤ 127 := by
    have := nat_lt u
    have : h.toNat ≤ 1 := Bool.toNat_le h
    norm_num at *; omega
  calc idx x h u < 2 ^ e + 2 ^ e * (h.toNat + 2 * nat u) := by unfold idx; omega
    _ ≤ 2 ^ e + 2 ^ e * 127 := by gcongr
    _ = 2 ^ (e + 7) := by rw [pow_add]; ring

/-- **Cell `(x, h, u)`** of a table of `e + 7` variables. -/
def cell (t : Table (e + 7)) (x : Fin e → Bool) (h : Bool) (u : Fin 6 → Bool) : K := t ⟨idx x h u, idx_lt x h u⟩

theorem cell_add (t t' : Table (e + 7)) (x h u) : cell (t + t') x h u = cell t x h u + cell t' x h u := rfl

theorem testBit_idx (x : Fin e → Bool) (h : Bool) (u : Fin 6 → Bool) (k : ℕ) :
    (idx x h u).testBit k =
      if hk : k < e then x ⟨k, hk⟩ else if k = e then h
      else if hk' : k - e - 1 < 6 then u ⟨k - e - 1, hk'⟩ else false := by
  have : idx x h u = 2 ^ e * (2 ^ 1 * nat u + h.toNat) + nat x := by unfold idx; ring
  rw [this, Nat.testBit_two_pow_mul_add _ (nat_lt x)]
  have hb : h.toNat < 2 ^ 1 := by have := Bool.toNat_le h; omega
  by_cases hk : k < e
  · simp only [hk, ↓reduceIte, ↓reduceDIte]
    exact testBit_nat x ⟨k, hk⟩
  · simp only [hk, ↓reduceIte, ↓reduceDIte]
    rw [Nat.testBit_two_pow_mul_add _ hb]
    by_cases hke : k = e
    · simp only [hke, Nat.sub_self, show (0 : ℕ) < 1 by norm_num, ↓reduceIte]
      cases h <;> decide
    · have h1 : ¬ k - e < 1 := by omega
      simp only [h1, hke, ↓reduceIte]
      by_cases h6 : k - e - 1 < 6
      · simp only [h6, ↓reduceDIte]
        exact testBit_nat u ⟨k - e - 1, h6⟩
      · simp only [h6, ↓reduceDIte]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (nat_lt u) (Nat.pow_le_pow_right (by norm_num) (by omega)))

theorem idx_injective : Function.Injective (fun p : (Fin e → Bool) × Bool × (Fin 6 → Bool) ↦
    (⟨idx p.1 p.2.1 p.2.2, idx_lt _ _ _⟩ : Fin (2 ^ (e + 7)))) := by
  rintro ⟨x, h, u⟩ ⟨x', h', u'⟩ hxy
  have hb : ∀ k, (idx x h u).testBit k = (idx x' h' u').testBit k := fun k ↦ by
    rw [show idx x h u = idx x' h' u' from congrArg Fin.val hxy]
  refine Prod.ext (funext fun b ↦ ?_) (Prod.ext ?_ (funext fun b ↦ ?_))
  · have := hb b; simpa [testBit_idx, b.isLt] using this
  · have := hb e; simpa [testBit_idx] using this
  · have := hb (e + 1 + b)
    simp only [testBit_idx, show ¬ (e + 1 + b < e) by omega, show e + 1 + b ≠ e by omega, ↓reduceDIte,
      ↓reduceIte, show e + 1 + b - e - 1 = b.val by omega, b.isLt] at this
    exact this

theorem idx_bijective : Function.Bijective (fun p : (Fin e → Bool) × Bool × (Fin 6 → Bool) ↦
    (⟨idx p.1 p.2.1 p.2.2, idx_lt _ _ _⟩ : Fin (2 ^ (e + 7)))) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨idx_injective, ?_⟩
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [pow_add]; ring

/-- **A sum over the words is a sum over the cells.** -/
theorem sum_words {M : Type*} [AddCommMonoid M] (F : Fin (2 ^ (e + 7)) → M) :
    ∑ i, F i = ∑ x, ∑ h, ∑ u, F ⟨idx x h u, idx_lt x h u⟩ := by
  rw [← Function.Bijective.sum_comp idx_bijective]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ ↦ Fintype.sum_prod_type _

/-! ## The coordinates -/

/-- The low in-lane coordinates `0 … e − 1`. -/
def lo (b : Fin e) : Fin (e + 7) := ⟨b, by omega⟩

/-- The top in-lane coordinate `e` (`h`). -/
def hC : Fin (e + 7) := ⟨e, by omega⟩

/-- Lane coordinate `b` (`e + 1 + b`; `b = 0` is `a`). -/
def laneC (b : Fin 6) : Fin (e + 7) := ⟨e + 1 + b, by omega⟩

/-- `eq(w, h)` on one coordinate. -/
def eqb (w : E) (h : Bool) : E := if h then w else 1 - w

theorem prod_split {M : Type*} [CommMonoid M] (g : Fin (e + 7) → M) :
    ∏ k, g k = (∏ b : Fin e, g (lo b)) * g hC * ∏ b : Fin 6, g (laneC b) := by
  rw [Fin.prod_univ_add (a := e) (b := 7), Fin.prod_univ_succ, ← mul_assoc]
  congr 1

theorem one_add_add_bit (w : E) (h : Bool) : (1 + w + if h then 1 else 0) = eqb w h := by
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  cases h
  · simp only [eqb, Bool.false_eq_true, ↓reduceIte, add_zero]
    linear_combination w * h2
  · simp only [eqb, ↓reduceIte]
    linear_combination h2

/-- `eq(w, ·)` at cell `(x, h, u)`. -/
theorem eqEval_idx (w : Fin (e + 7) → E) (x : Fin e → Bool) (h : Bool) (u : Fin 6 → Bool) :
    eqEval (List.ofFn w) (boolPoint (e + 7) (idx x h u)) =
      cubeEq (fun b ↦ w (lo b)) x * eqb (w hC) h * cubeEq (fun b ↦ w (laneC b)) u := by
  rw [eqEval_ofFn_boolPoint, prod_split (M := E)]
  have h1 : ∏ b : Fin e, (1 + w (lo b) + if (idx x h u).testBit (lo b : Fin (e + 7)) then 1 else 0) =
      cubeEq (fun b ↦ w (lo b)) x := by
    unfold cubeEq
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [one_add_add_bit, testBit_idx]
    simp [lo, b.isLt, eqb]
  have h2 : (1 + w hC + if (idx x h u).testBit (hC : Fin (e + 7)) then 1 else 0) = eqb (w hC) h := by
    rw [one_add_add_bit, testBit_idx]
    simp [hC]
  have h3 : ∏ b : Fin 6, (1 + w (laneC b) + if (idx x h u).testBit (laneC b : Fin (e + 7)) then 1 else 0) =
      cubeEq (fun b ↦ w (laneC b)) u := by
    unfold cubeEq
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [one_add_add_bit, testBit_idx]
    have hb1 : ¬ ((laneC (e := e) b : ℕ) < e) := by simp [laneC]; omega
    have hb2 : (laneC (e := e) b : ℕ) ≠ e := by simp [laneC]; omega
    have hb3 : (laneC (e := e) b : ℕ) - e - 1 = b.val := by simp [laneC]; omega
    simp only [hb1, hb2, ↓reduceDIte, ↓reduceIte, hb3, b.isLt, eqb]
  rw [h1, h2, h3]

/-- **The table's polynomial by cells.** -/
theorem eval_cells (t : Table (e + 7)) (w : Fin (e + 7) → E) :
    t.eval w = ∑ x, ∑ h, ∑ u,
      cubeEq (fun b ↦ w (lo b)) x * eqb (w hC) h * cubeEq (fun b ↦ w (laneC b)) u * algebraMap K E (cell t x h u) := by
  rw [Table.eval, sum_words]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rw [eqEval_idx]; rfl

/-- The `E`-lane `(h, u)` at a point of the low coordinates: `L_{h,u}(w_lo) = mleK (cell · h u) w_lo`. -/
theorem eval_cells' (t : Table (e + 7)) (w : Fin (e + 7) → E) :
    t.eval w = ∑ h, eqb (w hC) h * ∑ u, cubeEq (fun b ↦ w (laneC b)) u *
      mleK (fun x ↦ cell t x h u) (fun b ↦ w (lo b)) := by
  rw [eval_cells, Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [mleK, mle, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-! ## The leaves -/

/-- The digits `Ŵ_b(y)` of the low in-lane bits. -/
def Wlo (e : ℕ) : Fin e → K → K := fun b y ↦ LeanVM.Protocol.Whir.normVanishingAt b y

/-- The lane of `u` read at `(x, h)`: lane `u`'s bits as a natural number. -/
theorem nat_bits_lt64 (s : ℕ) (hs : s < 64) : nat (fun b : Fin 6 ↦ s.testBit b) = s :=
  LeanVM.Protocol.Whir.bitsToNat_testBit (κ := 6) (by simpa using hs)

theorem nat_append_one {r : ℕ} (x : Fin r → Bool) (h : Bool) :
    nat (Fin.append x (fun _ : Fin 1 ↦ h)) = nat x + 2 ^ r * h.toNat := by
  simp only [nat, LeanVM.Protocol.Whir.bitsToNat, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Fin.val_castAdd, Fin.val_natAdd, Finset.univ_unique, Fin.default_eq_zero, Fin.val_zero, add_zero,
    Finset.sum_singleton]
  ring

theorem novel_eq_encKAt (κ : ℕ) (hκ : κ ≤ 64) (g : (Fin κ → Bool) → K) (p : ℕ) :
    encKAt κ g p = ZkAlg.novel (fun b : Fin κ ↦ LeanVM.Protocol.Whir.normVanishingAt b (K.ofBits p)) g := by
  unfold encKAt ZkAlg.novel
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [LeanVM.Protocol.Whir.novelAt_bitsToNat hκ]
  rfl

/-- **Word `j` of leaf `π` by cells**: lane `u = 63 − j` at `y = y_π`, `A_u(y) + Ŵ_e(y) B_u(y)`. -/
theorem leaf_cells (he : e + 1 ≤ 64) (t : Table (e + 7)) (π : ℕ) (j : Fin 64) :
    leaf t π j =
      laneEval (Wlo e) (fun x ↦ cell t x false (fun b ↦ (63 - j.val).testBit b)) (K.ofBits π) +
        LeanVM.Protocol.Whir.normVanishingAt e (K.ofBits π) *
          laneEval (Wlo e) (fun x ↦ cell t x true (fun b ↦ (63 - j.val).testBit b)) (K.ofBits π) := by
  rw [PlainView.leaf_apply]
  show encKAt (e + 1) _ π = _
  rw [novel_eq_encKAt (e + 1) he]
  have hW : (fun b : Fin (e + 1) ↦ LeanVM.Protocol.Whir.normVanishingAt b (K.ofBits π)) =
      Fin.append (fun b : Fin e ↦ Wlo e b (K.ofBits π))
        (fun _ : Fin 1 ↦ LeanVM.Protocol.Whir.normVanishingAt e (K.ofBits π)) := by
    funext b
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) b
    · rw [Fin.append_left]; rfl
    · rw [Fin.append_right, Subsingleton.elim i 0]; rfl
  rw [hW, ZkAlg.novel_top]
  have hcell : ∀ (x : Fin e → Bool) (h : Bool),
      blockK (e + 7) t.toColumn (63 - j.val) (Fin.append x (fun _ ↦ h)) =
        cell t x h (fun b ↦ (63 - j.val).testBit b) := fun x h ↦ by
    have hidx : nat (Fin.append x (fun _ : Fin 1 ↦ h)) + 2 ^ (e + 7 - LeanVM.Protocol.EndToEnd.laneBits) * (63 - j.val) =
        idx x h (fun b ↦ (63 - j.val).testBit b) := by
      rw [nat_append_one, idx, nat_bits_lt64 _ (by omega)]
      show _ + 2 ^ (e + 1) * _ = _
      rw [pow_succ]; ring
    unfold blockK
    rw [show LeanVM.Protocol.Whir.bitsToNat (Fin.append x (fun _ : Fin 1 ↦ h)) =
      nat (Fin.append x (fun _ : Fin 1 ↦ h)) from rfl, hidx, PlainView.toColumn_getD_lt _ _ (idx_lt _ _ _)]
    rfl
  simp only [hcell]
  rfl

/-! ## `f₁` -/

/-- The table point whose evaluation is entry `i` of `f₁`: the in-lane coordinates the bits of `i`, the lanes
`α`. -/
def f₁Point {m nq : ℕ} (c : OpenCoins (e + 7) m nq) (i : ℕ) : Fin (e + 7) → E := fun k ↦
  if h : k.val < e + 1 then (if i.testBit k then 1 else 0) else c.α ⟨k.val - (e + 1), by omega⟩

theorem whirPt_f₁Point {m nq : ℕ} (c : OpenCoins (e + 7) m nq) (i : ℕ) :
    PlainView.whirPt (f₁Point c i) = List.ofFn c.α ++ boolPoint (e + 1) i := by
  unfold PlainView.whirPt
  show (List.ofFn (f₁Point c i)).drop (e + 1) ++ (List.ofFn (f₁Point c i)).take (e + 1) = _
  congr 1
  · apply List.ext_getElem (by simp; omega)
    intro k h₁ h₂
    simp only [List.getElem_drop, List.getElem_ofFn, f₁Point]
    have : ¬ (e + 1 + k < e + 1) := by omega
    simp only [this, ↓reduceDIte]
    congr 1
    apply Fin.ext; simp
  · apply List.ext_getElem (by simp [boolPoint]; omega)
    intro k h₁ h₂
    have hk : k < e + 1 := by simp at h₁; omega
    simp only [List.getElem_take, List.getElem_ofFn, f₁Point, boolPoint, List.getElem_map, List.getElem_range, hk,
      ↓reduceDIte]

theorem fold₁_eq_eval {m nq : ℕ} (c : OpenCoins (e + 7) m nq) (t : Table (e + 7)) (i : Fin (2 ^ (e + 7 - 6))) :
    fold₁ c t i = t.eval (f₁Point c i) := by
  rw [PlainView.eval_eq_multilinearEval_stack (by omega), whirPt_f₁Point, fold₁]
  have hl : (stack₀ t).length = 2 ^ ((List.ofFn c.α).length + (e + 1)) := by
    rw [PlainView.length_stack₀, List.length_ofFn]; congr 1; omega
  exact PlainView.getD_foldAll_eq _ _ (e + 1) i hl i.isLt

/-- **`f₁ = 0`** when every in-lane cell's lanes, weighed by `eq(α, ·)`, sum to zero. -/
theorem fold₁_eq_zero {m nq : ℕ} (c : OpenCoins (e + 7) m nq) (t : Table (e + 7))
    (h : ∀ x hb, ∑ u, cubeEq c.α u * algebraMap K E (cell t x hb u) = 0) : fold₁ c t = 0 := by
  funext i
  rw [fold₁_eq_eval, eval_cells]
  have hα : (fun b : Fin 6 ↦ f₁Point c i (laneC b)) = c.α := funext fun b ↦ by
    have : ¬ ((laneC (e := e) b).val < e + 1) := by simp [laneC]; omega
    simp only [f₁Point, this, ↓reduceDIte]
    congr 1; apply Fin.ext; simp [laneC]
  simp only [hα]
  refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun hb _ ↦ ?_
  calc _ = cubeEq (fun b ↦ f₁Point c i (lo b)) x * eqb (f₁Point c i hC) hb *
        ∑ u, cubeEq c.α u * algebraMap K E (cell t x hb u) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
    _ = 0 := by rw [h x hb, mul_zero]

/-! ## The `h, a` layout by cells -/

/-- The layout's data table, as a table of `e + 7` variables. -/
def dOf (δ : Fin (haLayout (e + 7)).dataDim → K) : Table (e + 7) := (haLayout (e + 7)).dataOf δ

/-- The layout's mask table, as a table of `e + 7` variables. -/
def mOf (r : Fin (haLayout (e + 7)).maskDim → K) : Table (e + 7) := (haLayout (e + 7)).maskOf r

/-- The data's cell `(x, v)`: word `⟨x⟩ + 2^e ⟨v⟩`. -/
def dcell (δ : Fin (haLayout (e + 7)).dataDim → K) (x : Fin e → Bool) (v : Fin 5 → Bool) : K :=
  δ ⟨nat x + 2 ^ e * nat v, by
    have h1 := nat_lt x; have h2 := nat_lt v
    show _ < 2 ^ (e + 5)
    calc nat x + 2 ^ e * nat v < 2 ^ e + 2 ^ e * nat v := by omega
      _ ≤ 2 ^ e + 2 ^ e * (2 ^ 5 - 1) := by gcongr; omega
      _ = 2 ^ (e + 5) := by rw [pow_add]; norm_num; ring⟩

theorem nat_cons {κ : ℕ} (b : Bool) (v : Fin κ → Bool) :
    nat (Fin.cons b v : Fin (κ + 1) → Bool) = b.toNat + 2 * nat v := by
  simp only [nat, LeanVM.Protocol.Whir.bitsToNat, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero,
    pow_zero, mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem nat_eq_cons (u : Fin 6 → Bool) : nat u = (u 0).toNat + 2 * nat (Fin.tail u) := by
  rw [← nat_cons, Fin.cons_self_tail]

theorem idx_split (x : Fin e → Bool) (h : Bool) (u : Fin 6 → Bool) :
    idx x h u = (nat x + 2 ^ e * h.toNat) + 2 ^ (e + 1) * nat u := by
  unfold idx; rw [pow_succ]; ring

theorem low_lt (x : Fin e → Bool) (h : Bool) : nat x + 2 ^ e * h.toNat < 2 ^ (e + 1) := by
  have := nat_lt x
  have : h.toNat ≤ 1 := Bool.toNat_le h
  calc nat x + 2 ^ e * h.toNat < 2 ^ e + 2 ^ e * h.toNat := by omega
    _ ≤ 2 ^ e + 2 ^ e * 1 := by gcongr
    _ = 2 ^ (e + 1) := by rw [pow_succ]; ring

theorem idx_mod (x : Fin e → Bool) (h : Bool) (u : Fin 6 → Bool) :
    idx x h u % 2 ^ (e + 1) = nat x + 2 ^ e * h.toNat := by
  rw [idx_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (low_lt x h)]

theorem idx_div (x : Fin e → Bool) (h : Bool) (u : Fin 6 → Bool) :
    idx x h u / 2 ^ (e + 1) = nat u := by
  rw [idx_split, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (low_lt x h), zero_add]

theorem low_div (x : Fin e → Bool) (h : Bool) : (nat x + 2 ^ e * h.toNat) / 2 ^ e % 2 = h.toNat := by
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (nat_lt x), zero_add]
  have := Bool.toNat_le h; omega

theorem low_mod (x : Fin e → Bool) (h : Bool) : (nat x + 2 ^ e * h.toNat) % 2 ^ e = nat x := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (nat_lt x)]

theorem nat_mod_two (u : Fin 6 → Bool) : nat u % 2 = (u 0).toNat := by
  rw [nat_eq_cons]; have := Bool.toNat_le (u 0); omega

theorem nat_div_two (u : Fin 6 → Bool) : nat u / 2 = nat (Fin.tail u) := by
  rw [nat_eq_cons]; have := Bool.toNat_le (u 0); omega

theorem toNat_eq_one (b : Bool) : b.toNat = 1 ↔ b = true := by cases b <;> simp

theorem toNat_eq_zero (b : Bool) : b.toNat = 0 ↔ b = false := by cases b <;> simp

/-- **The data's map by cells**: the data at `h = 1`, `a = 0`, zero elsewhere. -/
theorem cell_dataOf (δ : Fin (haLayout (e + 7)).dataDim → K) (x : Fin e → Bool) (h : Bool) (u : Fin 6 → Bool) :
    cell (dOf δ) x h u = if h = true ∧ u 0 = false then dcell δ x (Fin.tail u) else 0 := by
  show (haDataSel (e + 7) ⟨idx x h u, _⟩).elim 0 δ = _
  unfold haDataSel
  simp only [show e + 7 - 6 = e + 1 from rfl, show e + 1 - 1 = e from rfl, idx_mod, idx_div, low_div, low_mod,
    nat_mod_two, nat_div_two, toNat_eq_one, toNat_eq_zero]
  split_ifs with hc
  · rw [finOpt, dite_eq_left]; rfl
  · rfl

/-- The class of a mask cell: `(h, a) = (0,0), (0,1), (1,1)` → `0, 1, 2`. -/
def cls (h a : Bool) : ℕ := if a = false then 0 else if h = false then 1 else 2

theorem mask_lt (x : Fin e → Bool) (h : Bool) (u : Fin 6 → Bool) :
    nat x + 2 ^ e * nat (Fin.tail u) + 2 ^ (e + 5) * cls h (u 0) < 3 * 2 ^ (e + 7 - 2) := by
  have h1 := nat_lt x; have h2 := nat_lt (Fin.tail u)
  have hc : cls h (u 0) ≤ 2 := by unfold cls; split_ifs <;> omega
  show _ < 3 * 2 ^ (e + 5)
  have hp : nat x + 2 ^ e * nat (Fin.tail u) < 2 ^ (e + 5) := by
    calc nat x + 2 ^ e * nat (Fin.tail u) < 2 ^ e + 2 ^ e * nat (Fin.tail u) := by omega
      _ ≤ 2 ^ e + 2 ^ e * (2 ^ 5 - 1) := by gcongr; omega
      _ = 2 ^ (e + 5) := by rw [pow_add]; norm_num; ring
  calc nat x + 2 ^ e * nat (Fin.tail u) + 2 ^ (e + 5) * cls h (u 0) < 2 ^ (e + 5) + 2 ^ (e + 5) * cls h (u 0) := by
        omega
    _ ≤ 2 ^ (e + 5) + 2 ^ (e + 5) * 2 := by gcongr
    _ = 3 * 2 ^ (e + 5) := by ring

theorem finOpt_elim {k N : ℕ} (hN : N < k) (r : Fin k → K) : (finOpt k N).elim 0 r = r ⟨N, hN⟩ := by
  simp [finOpt, hN]

/-- **The mask's map by cells**: zero at the data's cells, mask coordinate `⟨x⟩ + 2^e ⟨v⟩ + 2^(e+5) · class`
elsewhere. -/
theorem cell_maskOf (r : Fin (haLayout (e + 7)).maskDim → K) (x : Fin e → Bool) (h : Bool) (u : Fin 6 → Bool) :
    cell (mOf r) x h u =
      if h = true ∧ u 0 = false then 0 else r ⟨_, mask_lt x h u⟩ := by
  show (haMaskSel (e + 7) ⟨idx x h u, _⟩).elim 0 r = _
  unfold haMaskSel
  simp only [show e + 7 - 6 = e + 1 from rfl, show e + 1 - 1 = e from rfl, idx_mod, idx_div, low_div, low_mod,
    nat_mod_two, nat_div_two, toNat_eq_one, toNat_eq_zero]
  rw [show (if u 0 = false then 0 else if h = false then 1 else 2) = cls h (u 0) from rfl]
  split_ifs with hc
  · rfl
  · exact finOpt_elim _ r

/-- **A mask with given cells**: coordinate `j` (class `j / 2^(e+5)`, place `j % 2^(e+5)`) is the cell `M` at the
place's bits and the class's `(h, a)`. -/
def mkMask (M : (Fin e → Bool) → Bool → (Fin 6 → Bool) → K) : Fin (haLayout (e + 7)).maskDim → K := fun j ↦
  let c := j.val / 2 ^ (e + 5)
  let w := j.val % 2 ^ (e + 5)
  M (fun b ↦ w.testBit b) (decide (c = 2)) (Fin.cons (decide (c ≠ 0)) (fun b : Fin 5 ↦ w.testBit (e + b)))

theorem mkMask_apply (M : (Fin e → Bool) → Bool → (Fin 6 → Bool) → K) (x : Fin e → Bool) (h : Bool)
    (u : Fin 6 → Bool) (hc : ¬ (h = true ∧ u 0 = false)) : mkMask M ⟨_, mask_lt x h u⟩ = M x h u := by
  have hp : nat x + 2 ^ e * nat (Fin.tail u) < 2 ^ (e + 5) := by
    have h1 := nat_lt x; have h2 := nat_lt (Fin.tail u)
    calc nat x + 2 ^ e * nat (Fin.tail u) < 2 ^ e + 2 ^ e * nat (Fin.tail u) := by omega
      _ ≤ 2 ^ e + 2 ^ e * (2 ^ 5 - 1) := by gcongr; omega
      _ = 2 ^ (e + 5) := by rw [pow_add]; norm_num; ring
  have hdiv : (nat x + 2 ^ e * nat (Fin.tail u) + 2 ^ (e + 5) * cls h (u 0)) / 2 ^ (e + 5) = cls h (u 0) := by
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hp, zero_add]
  have hmod : (nat x + 2 ^ e * nat (Fin.tail u) + 2 ^ (e + 5) * cls h (u 0)) % 2 ^ (e + 5) =
      nat x + 2 ^ e * nat (Fin.tail u) := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]
  have hbit : ∀ k, (nat x + 2 ^ e * nat (Fin.tail u)).testBit k =
      if hk : k < e then x ⟨k, hk⟩ else (nat (Fin.tail u)).testBit (k - e) := fun k ↦ by
    rw [show nat x + 2 ^ e * nat (Fin.tail u) = 2 ^ e * nat (Fin.tail u) + nat x by ring,
      Nat.testBit_two_pow_mul_add _ (nat_lt x)]
    split_ifs with hk
    · exact testBit_nat x ⟨k, hk⟩
    · rfl
  simp only [mkMask, hdiv, hmod]
  have hx : (fun b : Fin e ↦ (nat x + 2 ^ e * nat (Fin.tail u)).testBit b) = x := funext fun b ↦ by
    rw [hbit, dite_eq_left b.isLt]
  have hv : (fun b : Fin 5 ↦ (nat x + 2 ^ e * nat (Fin.tail u)).testBit (e + b)) = Fin.tail u :=
    funext fun b ↦ by
      rw [hbit, dite_eq_right (by omega), show e + b.val - e = b.val by omega]
      exact testBit_nat (Fin.tail u) b
  rw [hx, hv]
  congr 1
  · unfold cls; cases h <;> cases hu : u 0 <;> simp_all
  · rw [← Fin.cons_self_tail u]
    congr 1
    unfold cls; cases h <;> cases hu : u 0 <;> simp_all

/-- **The layout's table of data `δ` and the mask `mkMask M`, by cells**: the data's cells and `M` elsewhere. -/
theorem cell_table_mkMask (δ : Fin (haLayout (e + 7)).dataDim → K) (M : (Fin e → Bool) → Bool → (Fin 6 → Bool) → K)
    (x : Fin e → Bool) (h : Bool) (u : Fin 6 → Bool) :
    cell (dOf δ + mOf (mkMask M)) x h u =
      if h = true ∧ u 0 = false then dcell δ x (Fin.tail u) else M x h u := by
  rw [cell_add, cell_dataOf δ, cell_maskOf]
  split_ifs with hc
  · rw [add_zero]
  · rw [zero_add, mkMask_apply M x h u hc]

end

end MaskHA
