-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` WP-Q): `T` read at the copy claim's point (`ReadTIface`).
import Completeness5.Iface
import MaskKer
import E2ECompleteness.PcsHValues
import E2ECompleteness.PcsHTable
import LeanVM.Prover.Mle
import LeanVM.Protocol.Whir.Complete.Tables

/-!
# `T` at the copy claim's point

The prover's `T` (`honestT coins dt`, `MaskKer.embed 24 dt`) is `V5zCore.kerLayout.table dt.vec` of `T`'s mask
coordinates (`MaskKer.embed_eq_table`); at `kerPoint` the masks vanish (`V5zCore.MaskKer.masksInvisible`), so the
claim reads the data alone. On the grid (`V5zCore.MaskKer.eval_eq`): the partner coordinate `a = 0` keeps the lanes
`a = 0`; the limb coordinates `ε₀ = Y²/(1 + Y²)`, `ε₁ = Y/(1 + Y)` weigh the slots holding limbs `0, 2, 1` by
`ε · (1, Y², Y)`, which rebuilds each coefficient from its limbs (`slot_sum`); the coefficient coordinates
`p_k = w_k(s)/(1 + w_k(s))` read the coefficients as `N` times the novel-basis polynomial at `s`
(`sum_cube_coords`); the digit and kind coordinates `ζ/(1 + ζ)`, `D/(ζ + D)` weigh `A₀, A₁, B₀, B₁` by
`ζ, ζ², D, ζ D` over `(1 + ζ)(ζ + D)`.

* **`readTIface : ReadTIface`**.
-/

open Finset Polynomial
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Whir
open PcsQuotient PcsQuotient.Domain
open ZkAlg (cubeEq)

set_option autoImplicit false

attribute [local irreducible] PcsQuotient.membershipBuilder Kc3Circuit.membershipBuild PcsQuotient.membership
  PcsQuotient5.membership5 PcsQuotient5.circuitV5c

namespace PcsQuotient5.C5

namespace ReadT

/-! ## Arrays as tables -/

/-- **A claim on an array of `2^n` words** is `V5zCore`'s table evaluation. -/
theorem tableEval_ofFn {n : ℕ} (A : Array K) (hA : A.size = 2 ^ n) (q : Fin n → E) :
    tableEval A (List.ofFn q) = V5zCore.Table.eval (fun i : Fin (2 ^ n) ↦ A.getD i.val 0) q := by
  unfold PcsQuotient.tableEval V5zCore.Table.eval
  rw [LeanVM.Prover.mleK_eq,
    LeanVM.Protocol.Whir.Complete.multilinearEval_eq_sum n _ _ (by simp [hA]) (by simp), Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LeanVM.Protocol.Whir.Complete.eqEval_comm, mul_comm]
  congr 1
  simp [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, hA]

theorem table_eval_add {n : ℕ} (t t' : V5zCore.Table n) (q : Fin n → E) :
    V5zCore.Table.eval (t + t') q = V5zCore.Table.eval t q + V5zCore.Table.eval t' q := by
  unfold V5zCore.Table.eval
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.add_apply, ofK_add, mul_add]

/-! ## The prover's `T` -/

theorem honestT_size (coins : V5zCore.Coins5) (dt : MaskKer.TData) : (honestT coins dt).size = 2 ^ 28 := by
  unfold honestT MaskKer.embed
  exact Array.size_ofFn

theorem embed_coins (dt : MaskKer.TData) (c c' : RunCoins) (h1 : c.muT = c'.muT) (h2 : c.freeT = c'.freeT) :
    MaskKer.embed 24 dt c = MaskKer.embed 24 dt c' := by
  simp only [MaskKer.embed, h1, h2]

theorem honestT_getD (coins : V5zCore.Coins5) (dt : MaskKer.TData) (i : Fin (2 ^ 28)) :
    (honestT coins dt).getD i.val 0 = V5zCore.kerLayout.table dt.vec coins.maskT i := by
  rw [honestT, honestRun, embed_coins dt (RunCoins.ofCoins5 coins) (RunCoins.ofMaskT coins.maskT) rfl rfl]
  exact MaskKer.embed_eq_table dt coins.maskT i

/-- **`T` at a `kerPoint`** reads its data alone. -/
theorem honestT_eval (coins : V5zCore.Coins5) (dt : MaskKer.TData) (p : Fin 25 → E) :
    tableEval (honestT coins dt) (List.ofFn (V5zCore.kerPoint p)) =
      V5zCore.Table.eval (n := 28) (V5zCore.kerLayout.dataOf dt.vec) (V5zCore.kerPoint p) := by
  rw [tableEval_ofFn _ (honestT_size coins dt)]
  have e : V5zCore.Table.eval (fun i : Fin (2 ^ 28) ↦ (honestT coins dt).getD i.val 0) (V5zCore.kerPoint p) =
      V5zCore.Table.eval (n := 28) (V5zCore.kerLayout.table dt.vec coins.maskT) (V5zCore.kerPoint p) := by
    unfold V5zCore.Table.eval
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    beta_reduce
    rw [honestT_getD]
  rw [e]
  show V5zCore.Table.eval (n := 28) (V5zCore.kerLayout.dataOf dt.vec + V5zCore.kerLayout.maskOf coins.maskT) _ = _
  refine (table_eval_add (n := 28) _ _ _).trans ?_
  have h0 : V5zCore.Table.eval (n := 28) (V5zCore.kerLayout.maskOf coins.maskT) (V5zCore.kerPoint p) = 0 :=
    V5zCore.MaskKer.masksInvisible coins.maskT p
  linear_combination h0


/-! ## The data on the grid -/

/-- `T`'s data table (`kerLayout.dataOf`), at `28` variables. -/
noncomputable def dataT (dt : MaskKer.TData) : V5zCore.Table 28 := V5zCore.kerLayout.dataOf dt.vec

theorem bitsToNat_cons' {m : ℕ} (b : Bool) (u : Fin m → Bool) :
    bitsToNat (Fin.cons b u : Fin (m + 1) → Bool) = b.toNat + 2 * bitsToNat u := by
  simp only [bitsToNat, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero,
    mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem bitsToNat_two (u : Fin 2 → Bool) : bitsToNat u = (u 0).toNat + 2 * (u 1).toNat := by
  simp [bitsToNat, Fin.sum_univ_two]
  ring

theorem vec_word (dt : MaskKer.TData) {l X T : ℕ} (hl : l < 3) (hX : X < 1048576) (hT : T < 32) :
    (V5zCore.finOpt (3 * 2 ^ 25) (l + 3 * (X + 2 ^ 20 * T))).elim 0 dt.vec = dt.word 24 l T X := by
  have hlt : l + 3 * (X + 2 ^ 20 * T) < 3 * 2 ^ 25 := by norm_num; omega
  unfold V5zCore.finOpt
  split
  swap
  · exact absurd hlt ‹_›
  show dt.word 24 ((l + 3 * (X + 2 ^ 20 * T)) % 3) ((l + 3 * (X + 2 ^ 20 * T)) / 3 / 2 ^ 20)
    ((l + 3 * (X + 2 ^ 20 * T)) / 3 % 2 ^ 20) = _
  have e1 : (l + 3 * (X + 2 ^ 20 * T)) % 3 = l := by omega
  have e2 : (l + 3 * (X + 2 ^ 20 * T)) / 3 / 2 ^ 20 = T := by norm_num; omega
  have e3 : (l + 3 * (X + 2 ^ 20 * T)) / 3 % 2 ^ 20 = X := by norm_num; omega
  rw [e1, e2, e3]

/-- **`T`'s data word at position `x`, slot `f`, lane `(a, t)`**: zero at `a = 1` and at the slot `(1, 1)`, else the
slot's limb of group `t`. -/
theorem grid_data (dt : MaskKer.TData) (x : Fin 20 → Bool) (f : Fin 2 → Bool) (a : Bool) (t : Fin 5 → Bool) :
    V5zCore.MaskKer.toGrid (dataT dt) x f (Fin.cons a t) =
      if a = true then 0 else if bitsToNat f = 3 then 0 else
        dt.word 24 (MaskKer.slotLimb (bitsToNat f)) (bitsToNat t) (bitsToNat x) := by
  have hx : bitsToNat x < 1048576 := by simpa using bitsToNat_lt x
  have hf : bitsToNat f < 4 := by simpa using bitsToNat_lt f
  have ht : bitsToNat t < 32 := by simpa using bitsToNat_lt t
  show (V5zCore.kerDataSel (V5zCore.MaskKer.idx x f (Fin.cons a t))).elim 0 dt.vec = _
  have hv : (V5zCore.MaskKer.idx x f (Fin.cons a t)).val =
      bitsToNat x + 2 ^ 20 * bitsToNat f + 2 ^ 22 * (a.toNat + 2 * bitsToNat t) := by
    rw [← bitsToNat_cons']; rfl
  unfold V5zCore.kerDataSel
  simp only [hv]
  generalize bitsToNat x = X at hx ⊢
  generalize bitsToNat f = F at hf ⊢
  generalize bitsToNat t = T at ht ⊢
  have ha : a.toNat < 2 := by cases a <;> decide
  have e1 : (X + 2 ^ 20 * F + 2 ^ 22 * (a.toNat + 2 * T)) % 2 ^ 20 = X := by norm_num; omega
  have e2 : (X + 2 ^ 20 * F + 2 ^ 22 * (a.toNat + 2 * T)) / 2 ^ 20 % 4 = F := by norm_num; omega
  have e3 : (X + 2 ^ 20 * F + 2 ^ 22 * (a.toNat + 2 * T)) / 2 ^ 22 % 2 = a.toNat := by norm_num; omega
  have e4 : (X + 2 ^ 20 * F + 2 ^ 22 * (a.toNat + 2 * T)) / 2 ^ 23 = T := by norm_num; omega
  simp only [e1, e2, e3, e4]
  cases a
  · simp only [Bool.toNat_false, ite_true, Bool.false_eq_true, ite_false]
    interval_cases F
    · exact vec_word dt (by norm_num) hx ht
    · exact vec_word dt (by norm_num) hx ht
    · exact vec_word dt (by norm_num) hx ht
    · rfl
  · simp

/-! ## The limb slots -/

theorem sum_two {M : Type*} [AddCommMonoid M] (g : (Fin 2 → Bool) → M) :
    ∑ f, g f = g ![false, false] + g ![true, false] + g ![false, true] + g ![true, true] := by
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
    Fintype.sum_bool]
  simp only [finTwoArrowEquiv_symm_apply]
  abel

theorem cubeEq_two (wf : Fin 2 → E) (a b : Bool) :
    cubeEq wf ![a, b] = (if a then wf 0 else 1 - wf 0) * (if b then wf 1 else 1 - wf 1) := by
  cases a <;> cases b <;> simp [cubeEq, Fin.prod_univ_two]

/-- **The limb coordinates rebuild the coefficient**: slots `(0,0), (1,0), (0,1)` (limbs `0, 2, 1`) weigh
`ε · (1, Y², Y)`, slot `(1, 1)` holds nothing. -/
theorem slot_sum (wf : Fin 2 → E) (h0 : wf 0 = ey * ey * (1 + ey * ey)⁻¹) (h1 : wf 1 = ey * (1 + ey)⁻¹)
    (dt : MaskKer.TData) (T X : ℕ) :
    ∑ f : Fin 2 → Bool, cubeEq wf f *
        ofK (if bitsToNat f = 3 then 0 else dt.word 24 (MaskKer.slotLimb (bitsToNat f)) T X) =
      limbCoordinates.2 * (ofK (dt.word 24 0 T X) + ey * ofK (dt.word 24 1 T X) +
        ey ^ 2 * ofK (dt.word 24 2 T X)) := by
  have hY : (1 : E) + ey ≠ 0 := PcsBridge.Kc3.one_add_ey_ne_zero
  have hY2 : (1 : E) + ey ^ 2 ≠ 0 := PcsBridge.Kc3.one_add_ey_sq_ne_zero
  rw [sum_two]
  simp only [cubeEq_two, bitsToNat_two, h0, h1, Matrix.cons_val_zero, Matrix.cons_val_one, Bool.toNat_false,
    Bool.toNat_true, ite_true, ite_false, Bool.false_eq_true, ← sq]
  norm_num [MaskKer.slotLimb, limbCoordinates]
  field_simp
  ring

/-! ## The lanes and the coefficient bits -/

/-- A coefficient of `T`'s data from its limbs: group `g`, in-lane position `X`. -/
noncomputable def ecoefT (dt : MaskKer.TData) (g X : ℕ) : E :=
  ofK (dt.word 24 0 g X) + ey * ofK (dt.word 24 1 g X) + ey ^ 2 * ofK (dt.word 24 2 g X)

theorem pF0 (p : Fin 25 → E) : V5zCore.MaskKer.pF (V5zCore.kerPoint p) 0 = ey * ey * (1 + ey * ey)⁻¹ := by
  show V5zCore.Y ^ 2 / (1 + V5zCore.Y ^ 2) = _
  rw [show V5zCore.Y = ey from rfl, div_eq_mul_inv, sq]

theorem pF1 (p : Fin 25 → E) : V5zCore.MaskKer.pF (V5zCore.kerPoint p) 1 = ey * (1 + ey)⁻¹ := by
  show V5zCore.Y / (1 + V5zCore.Y) = _
  rw [show V5zCore.Y = ey from rfl, div_eq_mul_inv]

/-- **A lane `a = 0` at the slot and position coordinates**: the coefficients rebuilt from their limbs. -/
theorem phi_data (dt : MaskKer.TData) (p : Fin 25 → E) (t : Fin 5 → Bool) :
    V5zCore.MaskKer.phi (V5zCore.MaskKer.toGrid (dataT dt))
        (V5zCore.MaskKer.pX (V5zCore.kerPoint p)) (V5zCore.MaskKer.pF (V5zCore.kerPoint p)) (Fin.cons false t) =
      ∑ x : Fin 20 → Bool, cubeEq (V5zCore.MaskKer.pX (V5zCore.kerPoint p)) x *
        (limbCoordinates.2 * ecoefT dt (bitsToNat t) (bitsToNat x)) := by
  unfold V5zCore.MaskKer.phi
  simp only [grid_data, Bool.false_eq_true, ite_false, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ecoefT, ← slot_sum _ (pF0 p) (pF1 p) dt (bitsToNat t) (bitsToNat x), Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ ↦ by ring

theorem lane_split (p : Fin 25 → E) :
    (fun b : Fin 5 ↦ V5zCore.MaskKer.pL (V5zCore.kerPoint p) b.succ) =
      Fin.append (fun b : Fin 3 ↦ p (Fin.castAdd 2 (Fin.natAdd 20 b))) (fun b : Fin 2 ↦ p (Fin.natAdd 23 b)) := by
  funext b
  fin_cases b <;> rfl

theorem coeff_split (p : Fin 25 → E) :
    (fun b : Fin 23 ↦ p (Fin.castAdd 2 b)) =
      Fin.append (V5zCore.MaskKer.pX (V5zCore.kerPoint p)) (fun b : Fin 3 ↦ p (Fin.castAdd 2 (Fin.natAdd 20 b))) := by
  funext b
  fin_cases b <;> rfl

/-- **`T`'s data at a `kerPoint`**: the digit and kind coordinates weigh the four data polynomials, read at the
coefficient coordinates. -/
theorem eval_data (dt : MaskKer.TData) (p : Fin 25 → E) :
    V5zCore.Table.eval (n := 28) (V5zCore.kerLayout.dataOf dt.vec) (V5zCore.kerPoint p) =
      ∑ dk : Fin 2 → Bool, cubeEq (fun b : Fin 2 ↦ p (Fin.natAdd 23 b)) dk *
        ∑ y : Fin 23 → Bool, cubeEq (fun b : Fin 23 ↦ p (Fin.castAdd 2 b)) y *
          (limbCoordinates.2 * ecoefT dt (bitsToNat y / 2 ^ 20 + 8 * bitsToNat dk) (bitsToNat y % 2 ^ 20)) := by
  show V5zCore.Table.eval (dataT dt) (V5zCore.kerPoint p) = _
  rw [V5zCore.MaskKer.eval_eq]
  unfold V5zCore.MaskKer.lineV
  rw [V5zCore.MaskKer.sum_lane]
  have hL0 : V5zCore.MaskKer.pL (V5zCore.kerPoint p) 0 = 0 := rfl
  rw [Finset.sum_eq_zero (fun g _ ↦ by simp only [V5zCore.MaskKer.cubeEq_cons, ↓reduceIte, hL0, zero_mul]),
    zero_add]
  simp only [V5zCore.MaskKer.cubeEq_cons, Bool.false_eq_true, ite_false, hL0, sub_zero, one_mul, phi_data]
  set Φ : ℕ → E := fun T ↦ ∑ x : Fin 20 → Bool, cubeEq (V5zCore.MaskKer.pX (V5zCore.kerPoint p)) x *
    (limbCoordinates.2 * ecoefT dt T (bitsToNat x)) with hΦ
  calc ∑ t : Fin 5 → Bool, cubeEq (fun b : Fin 5 ↦ V5zCore.MaskKer.pL (V5zCore.kerPoint p) b.succ) t *
          Φ (bitsToNat t)
      = ∑ dk : Fin 2 → Bool, ∑ c : Fin 3 → Bool,
          cubeEq (fun b : Fin 5 ↦ V5zCore.MaskKer.pL (V5zCore.kerPoint p) b.succ) (Fin.append c dk) *
            Φ (bitsToNat (Fin.append c dk)) :=
        ZkAlg.sum_cube_append (r := 3) (s := 2) (fun t ↦
          cubeEq (fun b : Fin 5 ↦ V5zCore.MaskKer.pL (V5zCore.kerPoint p) b.succ) t * Φ (bitsToNat t))
    _ = _ := by
      refine Finset.sum_congr rfl fun dk _ ↦ ?_
      rw [lane_split, coeff_split]
      simp only [ZkAlg.cubeEq_append, V5zCore.MaskKer.bitsToNat_append']
      rw [ZkAlg.sum_cube_append (r := 20) (s := 3), Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [hΦ, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hx : bitsToNat x < 2 ^ 20 := bitsToNat_lt x
      rw [ZkAlg.cubeEq_append, V5zCore.MaskKer.bitsToNat_append',
        show (bitsToNat x + 2 ^ 20 * bitsToNat c) / 2 ^ 20 = bitsToNat c by omega,
        show (bitsToNat x + 2 ^ 20 * bitsToNat c) % 2 ^ 20 = bitsToNat x by omega]
      ring_nf

/-! ## The coefficient coordinates -/

/-- **The coefficient coordinates read the novel basis**: at `p_k = w_k / (1 + w_k)`, the cube's sum is
`Π (1 + w_k)⁻¹` times `Σ_j F_j Π_{k ∈ j} w_k`. -/
theorem sum_cube_coords {m : ℕ} (w : ℕ → E) (hw : ∀ k < m, 1 + w k ≠ 0) (F : ℕ → E) :
    ∑ y : Fin m → Bool, cubeEq (fun b : Fin m ↦ w b * (1 + w b)⁻¹) y * F (bitsToNat y) =
      (∏ k ∈ range m, (1 + w k))⁻¹ *
        ∑ j ∈ range (2 ^ m), F j * ∏ k ∈ range m, (if j.testBit k then w k else 1) := by
  have hc : ∀ y : Fin m → Bool, cubeEq (fun b : Fin m ↦ w b * (1 + w b)⁻¹) y =
      (∏ k ∈ range m, (1 + w k))⁻¹ * ∏ k ∈ range m, (if (bitsToNat y).testBit k then w k else 1) := by
    intro y
    rw [← Fin.prod_univ_eq_prod_range (fun k ↦ 1 + w k),
      ← Fin.prod_univ_eq_prod_range (fun k ↦ if (bitsToNat y).testBit k then w k else 1),
      ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    unfold cubeEq
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [testBit_bitsToNat]
    have hb : 1 + w (b : ℕ) ≠ 0 := hw b b.isLt
    rcases Bool.eq_false_or_eq_true (y b) with h | h <;> simp only [h, ite_true, ite_false, Bool.false_eq_true]
    · ring
    · field_simp
      ring
  rw [Finset.mul_sum, Finset.sum_range (fun j ↦ (∏ k ∈ range m, (1 + w k))⁻¹ *
    (F j * ∏ k ∈ range m, (if j.testBit k then w k else 1)))]
  symm
  refine ZkAlg.sum_idx_eq_sum_cube _ _ fun i ↦ ?_
  rw [hc, show bitsToNat (ZkAlg.bitsOf m i) = i from bitsToNat_testBit i.isLt]
  ring

theorem wAt5_eq (s : E) {k : ℕ} (hk : k ≤ 23) : wAt5 s 23 k = QuotientSecurity.sq^[k] s := by
  unfold wAt5
  rw [PcsBridge.Kc3.digitsOf_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

theorem normAll5_eq (s : E) : normAll5 s 23 = (∏ k ∈ range 23, (1 + wAt5 s 23 k))⁻¹ := by
  rw [← Finset.prod_inv_distrib]
  unfold normAll5 normRest5
  rw [show List.range' 2 (23 - 2) = [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]
    from rfl]
  simp only [List.foldl_cons, List.foldl_nil, Finset.prod_range_succ, Finset.prod_range_zero]
  ring

theorem coords5_getD (s : E) {k : ℕ} (hk : k < 23) :
    (coords5 s 23).getD k 0 = wAt5 s 23 k * (1 + wAt5 s 23 k)⁻¹ := by
  unfold coords5
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

/-! ## `T`'s data of `tdOf` -/

/-- The coefficient `j` of `A₀, A₁, B₀, B₁` (digit `dg`, kind `kd`). -/
noncomputable def eco (a b0 : Array E) (b : E) (dg kd : Bool) (j : ℕ) : E :=
  if kd then (if dg then (if j = 0 then b else 0) else b0.getD j 0)
  else (if dg then a.getD (2 ^ 23 + j) 0 else a.getD j 0)

theorem limbOf_zero (l : ℕ) : limbOf (0 : E) l = 0 := by
  unfold limbOf LeanVM.Prover.limbAt
  split_ifs
  · simpa using LeanVM.Parameters.limb_ofK (0 : K) 0
  · simpa using LeanVM.Parameters.limb_ofK (0 : K) 1
  · simpa using LeanVM.Parameters.limb_ofK (0 : K) 2

theorem limbs_getD (a : Array E) (l i : ℕ) : (limbs a l).getD i 0 = limbOf (a.getD i 0) l := by
  unfold limbs
  by_cases hi : i < a.size
  · simp [Array.getD_eq_getD_getElem?, hi]
  · rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by simpa using hi),
      Array.getElem?_eq_none (by omega)]
    exact (limbOf_zero l).symm

theorem sum_limbs (e : E) : ofK (limbOf e 0) + ey * ofK (limbOf e 1) + ey ^ 2 * ofK (limbOf e 2) = e := by
  have e0 : limbOf e 0 = e.limb 0 := E2ECompleteness.Pcs.H.limbOf_lt e 0 (by norm_num)
  have e1 : limbOf e 1 = e.limb 1 := E2ECompleteness.Pcs.H.limbOf_lt e 1 (by norm_num)
  have e2 : limbOf e 2 = e.limb 2 := E2ECompleteness.Pcs.H.limbOf_lt e 2 (by norm_num)
  rw [e0, e1, e2, PcsBridge.Kc3.ey_eq_y]
  conv_rhs => rw [E.eq_sum_limbs e]
  ring

theorem word_tdOf (a b0 : Array E) (b : E) {j : ℕ} (hj : j < 2 ^ 23) (dg kd : Bool) {l : ℕ} (hl : l < 3) :
    (tdOf a b0 b).word 24 l (j / 2 ^ 20 + 8 * (dg.toNat + 2 * kd.toNat)) (j % 2 ^ 20) =
      limbOf (eco a b0 b dg kd j) l := by
  have hq : (tdOf a b0 b).q l = limbs a l := by interval_cases l <;> rfl
  have hp : (tdOf a b0 b).p l = limbs b0 l := by interval_cases l <;> rfl
  have hb : (tdOf a b0 b).b1 l = limbOf b l := rfl
  have hj' : j / 2 ^ 20 < 8 := by omega
  have hjx : j / 2 ^ 20 * 2 ^ 20 + j % 2 ^ 20 = j := Nat.div_add_mod' j _
  unfold MaskKer.TData.word eco
  simp only [MaskKer.kernelBits, hq, hp, hb, limbs_getD]
  cases dg <;> cases kd <;> simp only [Bool.toNat_false, Bool.toNat_true, ite_true, ite_false, Bool.false_eq_true]
  · simp only [show (j / 2 ^ 20 + 8 * (0 + 2 * 0)) % 8 = j / 2 ^ 20 by omega,
      show (j / 2 ^ 20 + 8 * (0 + 2 * 0)) / 8 % 2 = 0 by omega,
      show (j / 2 ^ 20 + 8 * (0 + 2 * 0)) / 16 = 0 by omega, ite_true,
      show 0 * 2 ^ (24 - 1) + j / 2 ^ 20 * 2 ^ (24 - 4) + j % 2 ^ 20 = j by norm_num; omega]
  · simp only [show (j / 2 ^ 20 + 8 * (0 + 2 * 1)) % 8 = j / 2 ^ 20 by omega,
      show (j / 2 ^ 20 + 8 * (0 + 2 * 1)) / 8 % 2 = 0 by omega,
      show (j / 2 ^ 20 + 8 * (0 + 2 * 1)) / 16 = 1 by omega, one_ne_zero, ite_false, ite_true,
      show j / 2 ^ 20 * 2 ^ (24 - 4) + j % 2 ^ 20 = j by norm_num; omega]
  · simp only [show (j / 2 ^ 20 + 8 * (1 + 2 * 0)) % 8 = j / 2 ^ 20 by omega,
      show (j / 2 ^ 20 + 8 * (1 + 2 * 0)) / 8 % 2 = 1 by omega,
      show (j / 2 ^ 20 + 8 * (1 + 2 * 0)) / 16 = 0 by omega, ite_true,
      show 1 * 2 ^ (24 - 1) + j / 2 ^ 20 * 2 ^ (24 - 4) + j % 2 ^ 20 = 2 ^ 23 + j by norm_num; omega]
  · simp only [show (j / 2 ^ 20 + 8 * (1 + 2 * 1)) % 8 = j / 2 ^ 20 by omega,
      show (j / 2 ^ 20 + 8 * (1 + 2 * 1)) / 8 % 2 = 1 by omega,
      show (j / 2 ^ 20 + 8 * (1 + 2 * 1)) / 16 = 1 by omega, one_ne_zero, ite_false]
    by_cases h0 : j = 0
    · subst h0; simp
    · have h0' : ¬ (j / 2 ^ 20 = 0 ∧ j % 2 ^ 20 = 0) := fun h ↦ h0 (by omega)
      simp only [h0', h0, ite_false, limbOf_zero]

theorem ecoefT_tdOf (a b0 : Array E) (b : E) {j : ℕ} (hj : j < 2 ^ 23) (dk : Fin 2 → Bool) :
    ecoefT (tdOf a b0 b) (j / 2 ^ 20 + 8 * bitsToNat dk) (j % 2 ^ 20) = eco a b0 b (dk 0) (dk 1) j := by
  rw [ecoefT, bitsToNat_two, word_tdOf a b0 b hj _ _ (by norm_num), word_tdOf a b0 b hj _ _ (by norm_num),
    word_tdOf a b0 b hj _ _ (by norm_num), sum_limbs]

/-! ## The data polynomials at `s` -/

/-- The novel-basis sum of coefficients `F` at `s`'s digits. -/
noncomputable def coefSum (s : E) (F : ℕ → E) : E :=
  ∑ j ∈ range (2 ^ 23), F j * ∏ k ∈ range 23, (if j.testBit k then wAt5 s 23 k else 1)

theorem novE_eval (c : Array E) (s : E) : (novE c).eval s = coefSum s fun j ↦ c.getD j 0 := by
  unfold novE coefSum
  rw [E2ECompleteness.Pcs.H.nov_eval]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (_ * ·) (Finset.prod_congr rfl fun k hk ↦ ?_)
  rw [wAt5_eq s (by simp at hk; omega)]

theorem coefSum_congr (s : E) {F G : ℕ → E} (h : ∀ j < 2 ^ 23, F j = G j) : coefSum s F = coefSum s G :=
  Finset.sum_congr rfl fun j hj ↦ by rw [h j (Finset.mem_range.mp hj)]

theorem extract_getD (a : Array E) {st en j : ℕ} (h : st + j < en) (hen : en ≤ a.size) :
    (a.extract st en).getD j 0 = a.getD (st + j) 0 := by
  have h1 : j < (a.extract st en).size := by rw [Array.size_extract]; omega
  have h2 : st + j < a.size := by omega
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2,
    Array.getElem_extract, Option.getD_some]

theorem coefSum_A0 (a b0 : Array E) (b : E) (ha : a.size = 2 ^ 24) (s : E) :
    coefSum s (eco a b0 b false false) = (msgOf a b0 b).A₀.eval s := by
  unfold msgOf
  dsimp only
  rw [novE_eval]
  refine coefSum_congr s fun j hj ↦ ?_
  rw [extract_getD a (by omega) (by rw [ha]; norm_num), zero_add]
  rfl

theorem coefSum_A1 (a b0 : Array E) (b : E) (ha : a.size = 2 ^ 24) (s : E) :
    coefSum s (eco a b0 b true false) = (msgOf a b0 b).A₁.eval s := by
  unfold msgOf
  dsimp only
  rw [novE_eval]
  refine coefSum_congr s fun j hj ↦ ?_
  rw [extract_getD a (by omega) (by rw [ha])]
  rfl

theorem coefSum_B0 (a b0 : Array E) (b : E) (s : E) :
    coefSum s (eco a b0 b false true) = (msgOf a b0 b).B₀.eval s := by
  unfold msgOf
  dsimp only
  rw [novE_eval]
  rfl

theorem coefSum_B1 (a b0 : Array E) (b : E) (s : E) :
    coefSum s (eco a b0 b true true) = (msgOf a b0 b).B₁.eval s := by
  unfold msgOf
  dsimp only
  rw [eval_C]
  unfold coefSum eco
  simp only [↓reduceIte, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' (range (2 ^ 23)) 0]
  simp only [Finset.mem_range, Nat.two_pow_pos, ↓reduceIte]
  simp only [Nat.zero_testBit, Bool.false_eq_true, ite_false, Finset.prod_const_one, mul_one]

end ReadT

open ReadT in
/-- **`T` at the copy claim's point** (`ReadTIface`): `ε N / ((1 + ζ)(ζ + D))` times `ζ q(s) + D P(s)`, whatever
the masks. -/
theorem readTIface : ReadTIface := by
  intro coins a b0 b ha hb0 s ζ D hs hζ hζD
  let p : Fin 25 → E := fun k ↦ if k.val < 23 then (coords5 s 23).getD k.val 0
    else if k.val = 23 then ζ * (1 + ζ)⁻¹ else D * (ζ + D)⁻¹
  have hcoords : (List.ofFn fun k : Fin 23 ↦ p (Fin.castLE (by omega) k)) = coords5 s 23 := by
    apply List.ext_getElem (by simp [coords5])
    intro k h1 h2
    simp only [List.length_ofFn] at h1
    simp only [p, List.getElem_ofFn, Fin.val_castLE, h1, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    rfl
  have hpt := MaskKer.point_ofFn p
  have h23 : p 23 = ζ * (1 + ζ)⁻¹ := rfl
  have h24 : p 24 = D * (ζ + D)⁻¹ := rfl
  rw [hcoords, h23, h24] at hpt
  rw [hpt, honestT_eval, eval_data]
  have hpc : (fun b : Fin 23 ↦ p (Fin.castAdd 2 b)) = fun b : Fin 23 ↦ wAt5 s 23 b * (1 + wAt5 s 23 b)⁻¹ := by
    funext k
    simp only [p, Fin.val_castAdd, k.isLt, ↓reduceIte]
    exact coords5_getD s k.isLt
  have hdk : (fun b : Fin 2 ↦ p (Fin.natAdd 23 b)) = ![ζ * (1 + ζ)⁻¹, D * (ζ + D)⁻¹] := by
    funext k
    fin_cases k <;> rfl
  rw [hpc, hdk]
  have hinner : ∀ dk : Fin 2 → Bool,
      ∑ y : Fin 23 → Bool, cubeEq (fun b : Fin 23 ↦ wAt5 s 23 b * (1 + wAt5 s 23 b)⁻¹) y *
          (limbCoordinates.2 * ecoefT (tdOf a b0 b) (bitsToNat y / 2 ^ 20 + 8 * bitsToNat dk) (bitsToNat y % 2 ^ 20)) =
        limbCoordinates.2 * (normAll5 s 23 * coefSum s (eco a b0 b (dk 0) (dk 1))) := by
    intro dk
    have key := sum_cube_coords (m := 23) (wAt5 s 23) hs (eco a b0 b (dk 0) (dk 1))
    rw [normAll5_eq, coefSum, ← key, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [ecoefT_tdOf a b0 b (bitsToNat_lt y) dk]
    ring
  rw [Finset.sum_congr rfl fun dk _ ↦ by rw [hinner dk], sum_two]
  simp only [cubeEq_two, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true, ite_false,
    Bool.false_eq_true]
  rw [coefSum_A0 a b0 b ha, coefSum_A1 a b0 b ha, coefSum_B0, coefSum_B1]
  field_simp
  ring

end PcsQuotient5.C5

/-- info: 'PcsQuotient5.C5.readTIface' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsQuotient5.C5.readTIface
