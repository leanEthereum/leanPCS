module

public import Spec.Verifier.Multilinear
public import LeanVM.Parameters.Generator
import LeanPcs.Field
import Mathlib.Tactic.Ring

/-! # An integer below `2^64 - 1` as a power of the generator

The circuit holds an offset `N` of the stack as `gpow N` in `E` and its bits as boolean cells `b_k` at the positions
`low ≤ k < low + n`. One product `Π (1 + b_k (gpow (2^k) + 1)) = gpow N` binds the cells to the bits of `N`
(`bits_of_power`), because the generator has the order `2^64 - 1` (`LeanVM.Parameters.orderOf_g`) and two exponents
below it give distinct powers. The offset of a group is the product over the groups before it (`gpow_groupOffset`). -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (gpow prodE selectorPoint)

/-- The integer whose bit `k` is `bits[k]`, each `bits[k]` being `0` or `1`. -/
private def bitsValue : List Nat → Nat
  | [] => 0
  | c :: cs => c + 2 * bitsValue cs

private theorem eOfNat_zero : eOfNat 0 = 0 := rfl

private theorem eOfNat_one : eOfNat 1 = 1 := rfl

private theorem factor_power (c k : Nat) (hc : c ≤ 1) : 1 + eOfNat c * (gpow (2 ^ k) + 1) = gpow (c * 2 ^ k) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl
  · simp [eOfNat_zero, gpow]
  · rw [eOfNat_one, one_mul, ← add_assoc, add_comm 1, add_assoc, LeanPcs.Field.add_self_E, add_zero, one_mul]

private theorem product_power (cs : List Nat) (boolean : ∀ c ∈ cs, c ≤ 1) (low : Nat) (acc : E) :
    (((cs.map eOfNat).zipIdx low).map fun (b, k) => 1 + b * (gpow (2 ^ k) + 1)).foldl (· * ·) acc =
      acc * gpow (2 ^ low * bitsValue cs) := by
  induction cs generalizing low acc with
  | nil => simp [bitsValue, gpow]
  | cons c cs ih =>
    simp only [List.map_cons, List.zipIdx_cons, List.foldl_cons]
    rw [factor_power c low (boolean c List.mem_cons_self),
      ih (fun c h => boolean c (List.mem_cons_of_mem _ h)) (low + 1)]
    simp only [gpow, bitsValue, mul_assoc, ← pow_add]
    congr 2
    rw [pow_succ]
    ring

private theorem bitsValue_lt (cs : List Nat) (boolean : ∀ c ∈ cs, c ≤ 1) : bitsValue cs < 2 ^ cs.length := by
  induction cs with
  | nil => simp [bitsValue]
  | cons c cs ih =>
    have hc := boolean c List.mem_cons_self
    have rest := ih fun c h => boolean c (List.mem_cons_of_mem _ h)
    simp only [bitsValue, List.length_cons, pow_succ]
    omega

private theorem selectorPoint_bitsValue (cs : List Nat) (boolean : ∀ c ∈ cs, c ≤ 1) :
    selectorPoint (bitsValue cs) cs.length = cs.map eOfNat := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc := boolean c List.mem_cons_self
    have rest := ih fun c h => boolean c (List.mem_cons_of_mem _ h)
    simp only [selectorPoint, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map] at rest ⊢
    congr 1
    · simp only [Nat.shiftRight_zero, bitsValue]
      congr 1
      omega
    rw [← rest]
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply, bitsValue, Nat.shiftRight_eq_div_pow]
    rw [pow_succ, Nat.mul_comm (2 ^ j) 2, ← Nat.div_div_eq_div_mul,
      show (c + 2 * bitsValue cs) / 2 = bitsValue cs by omega]

private theorem bitsValue_bits (v n : Nat) :
    bitsValue ((List.range n).map fun j => v / 2 ^ j % 2) = v % 2 ^ n := by
  induction n generalizing v with
  | zero => simp [bitsValue, Nat.mod_one]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have shift : ((fun j => v / 2 ^ j % 2) ∘ Nat.succ) = fun j => v / 2 / 2 ^ j % 2 := by
      funext j
      simp only [Function.comp_apply, pow_succ, Nat.mul_comm (2 ^ j) 2, ← Nat.div_div_eq_div_mul]
    rw [shift, bitsValue, ih, pow_succ, Nat.mul_comm (2 ^ n) 2, Nat.mod_mul, Nat.pow_zero, Nat.div_one]

/-- The bits of `N` at the positions `low ≤ k < low + n` give the product `gpow N` when `N` has no other bit. Thus
the cells of an honest witness satisfy the binding of `bits_of_power`. -/
theorem power_of_bits (low n N : Nat) (aligned : N % 2 ^ low = 0) (fits : N < 2 ^ (low + n)) :
    prodE (((selectorPoint (N >>> low) n).zipIdx low).map fun (b, k) => 1 + b * (gpow (2 ^ k) + 1)) = gpow N := by
  let cs := (List.range n).map fun j => N >>> low / 2 ^ j % 2
  have binary : ∀ c ∈ cs, c ≤ 1 := by
    intro c h
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp h
    omega
  have point : selectorPoint (N >>> low) n = cs.map eOfNat := by
    simp only [selectorPoint, cs, List.map_map, Function.comp_def, Nat.shiftRight_eq_div_pow]
  have whole : 2 ^ low * bitsValue cs = N := by
    have below : N >>> low < 2 ^ n := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.add_comm]
      exact fits
    rw [bitsValue_bits, Nat.mod_eq_of_lt below, Nat.shiftRight_eq_div_pow]
    have := Nat.div_add_mod N (2 ^ low)
    omega
  rw [prodE, point, product_power cs binary low 1, one_mul, whole]

/-- Boolean cells at the positions `low, low + 1, …` whose product `Π (1 + b_k (gpow (2^k) + 1))` is `gpow N` hold
the bits of `N` at these positions, and `N` has no other bit. The positions stay below `63`, because at `64`
positions the product of all ones is `gpow (2^64 - 1) = gpow 0`. -/
theorem bits_of_power (low N : Nat) (bits : List E) (boolean : ∀ b ∈ bits, b = 0 ∨ b = 1)
    (width : low + bits.length ≤ 63) (bound : N < 2 ^ 64 - 1)
    (product : prodE ((bits.zipIdx low).map fun (b, k) => 1 + b * (gpow (2 ^ k) + 1)) = gpow N) :
    bits = selectorPoint (N >>> low) bits.length ∧ N % 2 ^ low = 0 ∧ N < 2 ^ (low + bits.length) := by
  let cs := bits.map fun b => if b = 1 then 1 else 0
  have binary : ∀ c ∈ cs, c ≤ 1 := by
    intro c h
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp h
    split <;> omega
  have values : cs.map eOfNat = bits := by
    rw [List.map_map]
    conv => rhs; rw [← List.map_id bits]
    apply List.map_congr_left
    intro b h
    rcases boolean b h with rfl | rfl
    · simp [eOfNat_zero]
    · simp [eOfNat_one]
  have length : cs.length = bits.length := List.length_map _
  have small := bitsValue_lt cs binary
  have power : gpow (2 ^ low * bitsValue cs) = gpow N := by
    rw [← product, prodE, ← values, product_power cs binary low 1, one_mul]
  have exponent : 2 ^ low * bitsValue cs = N := by
    have lt : 2 ^ low * bitsValue cs < 2 ^ 64 - 1 := by
      have : 2 ^ low * bitsValue cs < 2 ^ (low + bits.length) := by
        rw [pow_add, ← length]
        exact Nat.mul_lt_mul_of_pos_left small (Nat.two_pow_pos _)
      have : 2 ^ (low + bits.length) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) width
      omega
    apply LeanVM.Parameters.gpow_injOn lt bound
    apply LeanVM.Parameters.ofK_injective
    change ofK g ^ _ = ofK g ^ _ at power
    rwa [← LeanVM.Parameters.ofK_pow, ← LeanVM.Parameters.ofK_pow] at power
  subst exponent
  refine ⟨?_, Nat.mul_mod_right _ _, ?_⟩
  · rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), ← length,
      selectorPoint_bitsValue cs binary, values]
  · rw [pow_add, ← length]
    exact Nat.mul_lt_mul_of_pos_left small (Nat.two_pow_pos _)

end VerifierCircuit.Proof
