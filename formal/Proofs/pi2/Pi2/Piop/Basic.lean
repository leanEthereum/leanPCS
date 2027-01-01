module

public import LeanPCS.Spec.Pi2.Verifier
public import LeanPcs.Common.FieldLaws
public import Base.Heap.Cantor

/-!
# π2's PIOP: the points and the digits

The PIOP's polynomials live over `E` (`Spec.Field.E`, `Spec.Field`), a field of characteristic two
(`LeanPcs.Common.FieldLaws`). Position `i` is the point `ω_i = point i` of the Cantor basis `beta` (`Spec.Pi2.Cantor`,
`crates/membership/quotient/src/domain.rs`).

**The one fact** about the basis is `CantorOK`, decided by the kernel (`cantorOK`): `β_0 = 1` and `S(β_(k+1)) = β_k`
(`S(x) = x² + x`) for the 36 vectors `beta_ext` computes. With it the basis is a `QuotientSecurity.CantorBasis`
(`cantorBasis`) and `ω` is `Base.Heap.omega` of it (`omega_eq`): additive in the positions' bits, injective on
`[0, 2^36)`, and the digits `w_l = S^l` send `ω_i` to `ω_(i >> l)`. The verifier's digits `w_l(t)` are `S^l(t)`
(`digits_getD`).
-/

open LeanPCS

@[expose] public section

namespace Pi2.Piop

open Spec.Field Spec.Pi2 LeanPcs.Common
open QuotientSecurity (CantorBasis)

local notation "sq" => QuotientSecurity.sq

/-- `S(x) = x² + x` on `K`, the map a Cantor basis is closed under (`β_k = S(β_(k+1))`). -/
def sMap (x : K) : K := x * x + x

/-- **The Cantor property of the deployed basis** (evaluated, `beta_ext`): `β_0 = 1`, `S(β_(k+1)) = β_k`. -/
def CantorOK : Prop := beta 0 = 1 ∧ ∀ k < extBasis - 1, sMap (beta (k + 1)) = beta k

instance : Decidable CantorOK := inferInstanceAs (Decidable (_ ∧ ∀ k < extBasis - 1, _))

-- `decide` evaluates the 36 basis vectors' checks in `K` past the default recursion depth (512).
set_option maxRecDepth 100000 in
/-- **The deployed basis is a Cantor basis**, evaluated by the kernel (`decide`: `beta_ext`'s 36 vectors in `K`). -/
theorem cantorOK : CantorOK := by decide

/-- `S` commutes with `K ↪ E`. -/
theorem kE_sMap (x : K) : kE (sMap x) = sq (kE x) := by
  show ofKHom (x * x + x) = ofKHom x * ofKHom x + ofKHom x
  rw [map_add, map_mul]

/-- **The deployed basis in `E`**, a Cantor basis of `36` vectors given `CantorOK`. -/
def cantorBasis (h : CantorOK) : CantorBasis E extBasis where
  β k := kE (beta k)
  zero := by rw [h.1]; exact map_one ofKHom
  succ k hk := by rw [← kE_sMap, h.2 k (by omega)]

/-- **The point of position `i`** in `E`. -/
def omega (i : Nat) : E := kE (point i)

/-- `kE` is additive. -/
theorem kE_add (a b : K) : kE (a + b) = kE a + kE b := map_add ofKHom a b

/-- `kE` maps `0` to `0`. -/
theorem kE_zero : kE 0 = 0 := map_zero ofKHom

/-- Bit `k` of `i` is set iff `i / 2^k` is odd. -/
theorem testBit_iff (i k : Nat) : i.testBit k = true ↔ i / 2 ^ k % 2 = 1 := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]

/-- `point` as a sum over the bits below `36`. -/
theorem kE_point (i : Nat) :
    kE (point i) = ((List.range extBasis).map fun k ↦ if i.testBit k then kE (beta k) else 0).sum := by
  unfold point
  suffices ∀ (l : List Nat) (acc : K), kE (l.foldl (fun acc k ↦ if i / 2 ^ k % 2 = 1 then acc + beta k else acc) acc)
      = kE acc + (l.map fun k ↦ if i.testBit k then kE (beta k) else 0).sum by
    rw [this, kE_zero, zero_add]
  intro l
  induction l with
  | nil => intro acc; simp
  | cons k l ih =>
    intro acc
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
    by_cases hb : i / 2 ^ k % 2 = 1
    · rw [ite_eq_left hb, ite_eq_left ((testBit_iff i k).mpr hb), kE_add, add_assoc]
    · rw [ite_eq_right hb, ite_eq_right (fun h' ↦ hb ((testBit_iff i k).mp h')), zero_add]

/-- `ω` is `Base.Heap.omega` of the Cantor basis: the sum of the basis vectors of `i`'s bits below `36`. -/
theorem omega_eq (h : CantorOK) (i : Nat) : omega i = Base.Heap.omega (cantorBasis h) i := by
  unfold omega Base.Heap.omega
  rw [kE_point]
  show _ = (Multiset.map _ (Multiset.range extBasis)).sum
  rw [Multiset.range, Multiset.map_coe, Multiset.sum_coe]
  rfl

/-- The point `ω_0` is `0`. -/
theorem omega_zero : omega 0 = 0 := by
  unfold omega point
  suffices ∀ (l : List Nat) (acc : K),
      l.foldl (fun acc k ↦ if 0 / 2 ^ k % 2 = 1 then acc + beta k else acc) acc = acc by
    rw [this, kE_zero]
  intro l
  induction l with
  | nil => intro; rfl
  | cons k l ih => intro acc; rw [List.foldl_cons, ih]; simp

/-- **`ω` is additive** in the bits: `ω_(a ⊕ b) = ω_a + ω_b`. -/
theorem omega_xor (h : CantorOK) (a b : Nat) : omega (a ^^^ b) = omega a + omega b := by
  rw [omega_eq h, omega_eq h, omega_eq h]
  exact Base.Heap.omega_xor _ a b

/-- **`ω` is injective on `[0, 2^36)`.** -/
theorem omega_injOn (h : CantorOK) {a b : Nat} (ha : a < 2 ^ extBasis) (hb : b < 2 ^ extBasis)
    (hab : omega a = omega b) : a = b := by
  rw [omega_eq h, omega_eq h] at hab
  exact Base.Heap.omega_injOn _ ha hb hab

/-- **The digits on the points**: `w_l(ω_i) = S^l(ω_i) = ω_(i >> l)`. -/
theorem sq_iterate_omega (h : CantorOK) (l : Nat) {i : Nat} (hi : i < 2 ^ extBasis) :
    sq^[l] (omega i) = omega (i >>> l) := by
  rw [omega_eq h, omega_eq h]
  exact Base.Heap.sq_iterate_omega _ l hi

theorem digits_succ (t : E) (m : Nat) : digits t (m + 1) = (digits t m).push (sq (digits t m).back!) := by
  simp only [digits, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

/-- **The verifier's digits** (`digits`): `[t, S(t), …, S^m(t)]`. -/
theorem digits_eq (t : E) (m : Nat) : digits t m = ((List.range (m + 1)).map fun j ↦ sq^[j] t).toArray := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [digits_succ, ih, show List.range (m + 1 + 1) = List.range (m + 1) ++ [m + 1] from List.range_succ,
      List.map_append, List.map_singleton, ← List.push_toArray]
    congr 1
    rw [Function.iterate_succ_apply']
    congr 1
    rw [Array.back!, getElem!_pos _ _ (by simp)]
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range, List.size_toArray, List.length_map,
      List.length_range, Nat.add_sub_cancel]

/-- `digits t m` has `m + 1` entries. -/
theorem digits_size (t : E) (m : Nat) : (digits t m).size = m + 1 := by
  rw [digits_eq]; simp

/-- **The verifier's digits** (`digits`): `w_l(t) = S^l(t)` for `l ≤ m`. -/
theorem digits_getD (t : E) (m : Nat) {l : Nat} (hl : l ≤ m) : (digits t m).getD l 0 = sq^[l] t := by
  rw [digits_eq, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
    List.getElem?_range (by omega)]
  rfl

end Pi2.Piop

end
