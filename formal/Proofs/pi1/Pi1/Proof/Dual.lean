module

public import Pi1.Proof.Eq
public import Pi1.Proof.Fold
public import Pi1.Proof.Rmfe
public import LeanVM.Parameters.MulN
public import LeanVM.Parameters.PowN
public import LeanPcs.Field
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.CharP.Lemmas

/-!
# The trace-dual basis `μ`

`μ_z` (`Spec.Pi1.Keccak.mu`) are the coefficients of `(f(T) + f(g)) / (T + g)` over `f'(g) = g² + 1`, `f` the
modulus of `K`. On words they are `K.ofBits` of `muDownN`, a recursion on native products (`muDown_eq`), and
`g μ_0 = μ_63` closes the recursion (`g_mul_mu_zero`). So `(t + g) Σ_z μ_z t^z = μ_63 f(t)` for every `t`
(`sum_mu_pow`), and `raw_moments`' closed form is `Θ(t) = Σ_z μ_z t^z` and its cyclic shift (`rawMoments_eq`).
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters Spec.Pi1.Keccak Finset Polynomial LeanPcs.Field
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-! ## `μ` on words -/

/-- `μ_63 = (g^2 + 1)⁻¹` as a word. -/
def mu63N : ℕ := 0x5555555555555552

/-- `μ_(63 − n)` as a word, by native products. -/
def muDownN : ℕ → ℕ
  | 0 => mu63N
  | n + 1 => mulN 2 (muDownN n) ^^^ if (0x1b : ℕ).testBit (63 - n) then mu63N else 0

theorem mu63_eq : mu63 = K.ofBits mu63N := by
  have h : K.ofBits 5 * K.ofBits mu63N = 1 := by
    rw [← ofBits_mulN, show (1 : K) = K.ofBits 1 from rfl]
    exact congrArg K.ofBits (by decide +kernel)
  exact inv_eq_of_mul_eq_one_right h

theorem muDown_eq : ∀ n, muDown n = K.ofBits (muDownN n)
  | 0 => mu63_eq
  | n + 1 => by
    rw [muDown, muDownN, muDown_eq n, K.ofBits_xor, ofBits_mulN, mu63_eq]
    split_ifs <;> rfl

/-- `g μ_0 = μ_63`. The division by `T + g` leaves no remainder, `f(g) = 0`. -/
theorem g_mul_mu_zero : g * mu 0 = mu63 := by
  rw [mu, muDown_eq, mu63_eq, show g = K.ofBits 2 from rfl, ← ofBits_mulN]
  exact congrArg K.ofBits (by decide +kernel)

/-- The recursion of `μ` is `μ_z = g μ_(z + 1) + [bit z + 1 of 0x1b] μ_63`. -/
theorem mu_succ {z : ℕ} (hz : z < 63) :
    mu z = g * mu (z + 1) + if (0x1b : ℕ).testBit (z + 1) then mu63 else 0 := by
  rw [mu, mu, show 63 - z = (62 - z) + 1 by omega, muDown, show 63 - (62 - z) = z + 1 by omega,
    show 62 - z = 63 - (z + 1) by omega]

theorem mu_sixtyThree : mu 63 = mu63 := rfl

/-- `f(g) = 0` in `E`, that is `g^64 + g^4 + g^3 + g = 1`. -/
theorem modulus_g : (ofK g) ^ 64 + (ofK g) ^ 4 + (ofK g) ^ 3 + ofK g = 1 := by
  have h : g ^ 64 + g ^ 4 + g ^ 3 + g = 1 := by
    rw [show g = K.ofBits 2 from rfl, K.pow_eq_ofBits_powLoopN 2 64 (by norm_num),
      K.pow_eq_ofBits_powLoopN 2 4 (by norm_num), K.pow_eq_ofBits_powLoopN 2 3 (by norm_num), ← K.ofBits_xor,
      ← K.ofBits_xor, ← K.ofBits_xor, show (1 : K) = K.ofBits 1 from rfl]
    exact congrArg K.ofBits (by decide +kernel)
  rw [← ofK_pow, ← ofK_pow, ← ofK_pow, ← ofK_add, ← ofK_add, ← ofK_add, h]; rfl

/-! ## `Θ` -/

private theorem two_eq_zero : (2 : E) = 0 := CharTwo.two_eq_zero

/-- **The moment of `μ` times `t + g`**, `(t + g) Σ_z μ_z t^z = μ_63 (t^64 + t^4 + t^3 + t + 1)`. -/
theorem sum_mu_pow {A : Type*} [CommRing A] [CharP A 2] (ι : E →+* A) (t : A) :
    (t + ι (ofK g)) * ∑ z ∈ range 64, ι (ofK (mu z)) * t ^ z =
      ι (ofK mu63) * (t ^ 64 + t ^ 4 + t ^ 3 + t + 1) := by
  have hrec : ∀ z ∈ range 63, ι (ofK (mu z)) + ι (ofK g) * ι (ofK (mu (z + 1))) =
      if (0x1b : ℕ).testBit (z + 1) then ι (ofK mu63) else 0 := by
    intro z hz
    rw [mu_succ (mem_range.mp hz)]
    split_ifs
    · rw [ofK_add, ofK_mul, map_add, map_mul]
      linear_combination ι (ofK g) * ι (ofK (mu (z + 1))) * (CharTwo.two_eq_zero : (2 : A) = 0)
    · rw [add_zero, ofK_mul, map_mul]
      linear_combination ι (ofK g) * ι (ofK (mu (z + 1))) * (CharTwo.two_eq_zero : (2 : A) = 0)
  have hc : (∑ z ∈ range 63, (if (0x1b : ℕ).testBit (z + 1) then ι (ofK mu63) else 0) * t ^ (z + 1)) =
      ι (ofK mu63) * (t + t ^ 3 + t ^ 4) := by
    simp only [ite_mul, zero_mul]
    rw [← sum_filter, show (range 63).filter (fun z ↦ (0x1b : ℕ).testBit (z + 1) = true) = {0, 2, 3} by decide]
    simp; ring
  have h0 : ι (ofK g) * ι (ofK (mu 0)) = ι (ofK mu63) := by rw [← map_mul, ← ofK_mul, g_mul_mu_zero]
  have s1 : ∑ z ∈ range 64, t * (ι (ofK (mu z)) * t ^ z) =
      ∑ z ∈ range 63, ι (ofK (mu z)) * t ^ (z + 1) + ι (ofK mu63) * t ^ 64 := by
    rw [sum_range_succ, mu_sixtyThree]
    exact congrArg₂ (· + ·) (sum_congr rfl fun _ _ ↦ by ring) (by ring)
  have s2 : ∑ z ∈ range 64, ι (ofK g) * (ι (ofK (mu z)) * t ^ z) =
      ∑ z ∈ range 63, ι (ofK g) * ι (ofK (mu (z + 1))) * t ^ (z + 1) + ι (ofK mu63) := by
    rw [sum_range_succ', ← h0]
    exact congrArg₂ (· + ·) (sum_congr rfl fun _ _ ↦ by ring) (by ring)
  have s3 : ∑ z ∈ range 63, (ι (ofK (mu z)) + ι (ofK g) * ι (ofK (mu (z + 1)))) * t ^ (z + 1) =
      ∑ z ∈ range 63, ι (ofK (mu z)) * t ^ (z + 1) +
        ∑ z ∈ range 63, ι (ofK g) * ι (ofK (mu (z + 1))) * t ^ (z + 1) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
  rw [sum_congr rfl fun z hz ↦ congrArg (· * t ^ (z + 1)) (hrec z hz), hc] at s3
  rw [add_mul, mul_sum, mul_sum, s1, s2]
  linear_combination -s3

/-- **`raw_moments` is `Θ` and its shift**, `Θ(t) = Σ_z μ_z t^z`, `Θ'(t) = Σ_z μ_z t^((z + 1) mod 64)`. -/
theorem rawMoments_eq (t : E) :
    rawMoments t = (∑ z ∈ range 64, ofK (mu z) * t ^ z, ∑ z ∈ range 64, ofK (mu z) * t ^ ((z + 1) % 64)) := by
  have hX : (X + C (ofK g) : E[X]) ≠ 0 := X_add_C_ne_zero _
  have hpoly : (∑ z ∈ range 64, C (ofK (mu z)) * X ^ z : E[X]) = C (ofK mu63) *
      ((X + C (ofK g)) ^ 63 + (X + C (ofK g)) ^ 3 + X ^ 2 + X * C (ofK g) + C (ofK (K.ofBits 5))) := by
    apply mul_left_cancel₀ hX
    rw [sum_mu_pow C X]
    have h5 : C (ofK (K.ofBits 5)) = (C (ofK g) : E[X]) ^ 2 + 1 := by
      rw [← map_pow, ← map_one C, ← map_add, ← ofK_pow, show (1 : E) = ofK 1 from rfl, ← ofK_add]
      refine congrArg (fun a : K ↦ (C (ofK a) : E[X])) ?_
      rw [show g = K.ofBits 2 from rfl, K.pow_eq_ofBits_powLoopN 2 2 (by norm_num), show (1 : K) = K.ofBits 1 from rfl,
        ← K.ofBits_xor]
      exact congrArg K.ofBits (by decide +kernel)
    have hf : (C (ofK g) : E[X]) ^ 64 + C (ofK g) ^ 4 + C (ofK g) ^ 3 + C (ofK g) = 1 := by
      rw [← map_pow, ← map_pow, ← map_pow, ← map_add, ← map_add, ← map_add, modulus_g, map_one]
    have e64 : (X + C (ofK g) : E[X]) ^ 64 = X ^ 64 + C (ofK g) ^ 64 := add_pow_char_pow X _ 2 6
    have e4 : (X + C (ofK g) : E[X]) ^ 4 = X ^ 4 + C (ofK g) ^ 4 := add_pow_char_pow X _ 2 2
    rw [h5]
    generalize hD : (X + C (ofK g) : E[X]) = D at e64 e4 ⊢
    have hD' : D ^ 63 * D = D ^ 64 := by ring
    have hD3 : D ^ 3 * D = D ^ 4 := by ring
    linear_combination (-C (ofK mu63)) * e64 + (-C (ofK mu63)) * e4 + (-C (ofK mu63)) * hf +
      C (ofK mu63) * (X ^ 2 + X * C (ofK g) + C (ofK g) ^ 2 + 1) * hD -
        C (ofK mu63) * (X ^ 2 * C (ofK g) + X * C (ofK g) ^ 2) * (CharTwo.two_eq_zero : (2 : E[X]) = 0)
  have hfst : (rawMoments t).1 = ∑ z ∈ range 64, ofK (mu z) * t ^ z := by
    have := congrArg (eval t) hpoly
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_add] at this
    rw [this]
    show ofK mu63 * ((List.range 4).foldl (fun p _ ↦ p * p * (t + ofK g)) ((t + ofK g) * ((t + ofK g) * (t + ofK g))) +
      (t + ofK g) * ((t + ofK g) * (t + ofK g)) + t * t + t * ofK g + ofK (K.ofBits 5)) = _
    generalize t + ofK g = d
    have h63 : (List.range 4).foldl (fun p _ ↦ p * p * d) (d * (d * d)) = d ^ 63 := by
      simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
      ring
    rw [h63]; ring
  refine Prod.ext hfst ?_
  have hs : ∑ z ∈ range 64, ofK (mu z) * t ^ ((z + 1) % 64) =
      t * ∑ z ∈ range 64, ofK (mu z) * t ^ z + ofK mu63 * (1 + t ^ 64) := by
    rw [sum_range_succ, sum_range_succ (fun z ↦ ofK (mu z) * t ^ z), mul_add, mul_sum, mu_sixtyThree]
    have h : ∀ z ∈ range 63, ofK (mu z) * t ^ ((z + 1) % 64) = t * (ofK (mu z) * t ^ z) := fun z hz ↦ by
      rw [Nat.mod_eq_of_lt (by have := mem_range.mp hz; omega), pow_succ]; ring
    rw [sum_congr rfl h, show (63 + 1) % 64 = 0 from rfl, pow_zero]
    linear_combination (-(ofK mu63 * t ^ 64)) * two_eq_zero
  have hm := sum_mu_pow (RingHom.id E) t
  simp only [RingHom.id_apply] at hm
  show (rawMoments t).1 * ofK g + ofK mu63 * (t + t * (t * t) + t * t * (t * t)) = _
  rw [hfst, hs]
  linear_combination hm + (ofK mu63 * (t + t ^ 3 + t ^ 4) - t * ∑ z ∈ range 64, ofK (mu z) * t ^ z) * two_eq_zero

/-! ## The trace -/

/-- `Tr(a) = Σ_(k<64) a^(2^k)`, the trace of `K` over `GF(2)`. -/
def traceK (a : K) : K := ∑ k ∈ range 64, a ^ 2 ^ k

theorem traceK_add (a b : K) : traceK (a + b) = traceK a + traceK b := by
  simp only [traceK, ← sum_add_distrib]
  exact sum_congr rfl fun k _ ↦ add_pow_char_pow a b 2 k

/-- The trace as an additive map. -/
def traceHom : K →+ K where
  toFun := traceK
  map_zero' := by simp [traceK]
  map_add' := traceK_add

/-- The trace on words, by native products, is the sum of the `64` squarings. -/
def traceN (n : ℕ) : ℕ :=
  ((List.range 64).foldl (fun (acc : ℕ × ℕ) _ ↦ (acc.1 ^^^ acc.2, mulN acc.2 acc.2)) (0, n)).1

private theorem foldl_trace (n : ℕ) : ∀ (k acc : ℕ),
    (K.ofBits ((List.range k).foldl (fun (acc : ℕ × ℕ) _ ↦ (acc.1 ^^^ acc.2, mulN acc.2 acc.2)) (acc, n)).1 =
      K.ofBits acc + ∑ i ∈ range k, K.ofBits n ^ 2 ^ i) ∧
    K.ofBits ((List.range k).foldl (fun (acc : ℕ × ℕ) _ ↦ (acc.1 ^^^ acc.2, mulN acc.2 acc.2)) (acc, n)).2 =
      K.ofBits n ^ 2 ^ k
  | 0, acc => by simp
  | k + 1, acc => by
    obtain ⟨h1, h2⟩ := foldl_trace n k acc
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨?_, ?_⟩
    · simp only [K.ofBits_xor, h1, h2, sum_range_succ, add_assoc]
    · rw [ofBits_mulN, h2, ← sq, ← pow_mul, pow_succ]

theorem traceK_ofBits (n : ℕ) : traceK (K.ofBits n) = K.ofBits (traceN n) := by
  rw [traceN, (foldl_trace n 64 0).1, K.ofBits_zero, zero_add]; rfl

/-- **Kernel check** that `Tr(g^i)` is `1` at `i = 61, 63` and `0` below `64` else. -/
theorem traceN_two_pow : ∀ i < 64, traceN (2 ^ i) = if i = 61 ∨ i = 63 then 1 else 0 := by
  decide +kernel

/-- The trace of a word is the parity of its bits `61` and `63`. -/
theorem traceK_word (m : ℕ) (hm : m < 2 ^ 64) :
    traceK (K.ofBits m) = (if m.testBit 61 then 1 else 0) + if m.testBit 63 then 1 else 0 := by
  rw [K.ofBits_eq_sum hm]
  change traceHom (∑ c ∈ range 64, _) = _
  rw [map_sum]
  have h : ∀ c ∈ range 64, traceHom (if m.testBit c then K.ofBits (2 ^ c) else 0) =
      if m.testBit c ∧ (c = 61 ∨ c = 63) then 1 else 0 := by
    intro c hc
    by_cases h1 : m.testBit c
    · have := traceN_two_pow c (mem_range.mp hc)
      simp only [h1, ↓reduceIte, true_and]
      show traceK _ = _
      rw [traceK_ofBits, this]
      split_ifs <;> rfl
    · simp only [h1, ↓reduceIte, false_and, Bool.false_eq_true, map_zero]
  rw [sum_congr rfl h, sum_eq_add_of_mem 61 63 (by simp) (by simp) (by omega)
    (fun c _ hc ↦ by simp only [show ¬ (c = 61 ∨ c = 63) by omega, and_false, ↓reduceIte])]
  simp

/-- **Kernel check of the dual basis** that `Tr(μ_z x^j) = [z = j]`, on the products' words. -/
theorem dual_words : ∀ z < 64, ∀ j < 64,
    Bool.xor ((mulN (muDownN (63 - z)) (2 ^ j) % 2 ^ 64).testBit 61)
      ((mulN (muDownN (63 - z)) (2 ^ j) % 2 ^ 64).testBit 63) = decide (z = j) := by
  decide +kernel

private theorem ite_add_ite (a b : Bool) :
    ((if a = true then 1 else 0) + if b = true then 1 else 0 : K) = if Bool.xor a b = true then 1 else 0 := by
  cases a <;> cases b <;> simp [CharTwo.add_self_eq_zero]

/-- **`μ` is the trace-dual basis**, `Tr(μ_z x^j) = [z = j]`. -/
theorem traceK_mu_mul (z j : ℕ) (hz : z < 64) (hj : j < 64) :
    traceK (mu z * K.ofBits (2 ^ j)) = if z = j then 1 else 0 := by
  rw [mu, muDown_eq, ← ofBits_mulN, ← K.ofBits_mod, traceK_word _ (Nat.mod_lt _ (by norm_num)), ite_add_ite,
    dual_words z hz j hj]
  simp

/-- A word is the sum of its bits, `q = Σ_j bit_j(q) x^j`. -/
theorem eq_sum_bits (q : K) : q = ∑ j ∈ range 64, if q.lane.toNat.testBit j then K.ofBits (2 ^ j) else 0 := by
  conv_lhs => rw [show q = K.ofBits q.lane.toNat from by simp [K.ofBits]]
  exact K.ofBits_eq_sum (UInt64.toNat_lt _)

/-- **Bit `z` of `q` is `Tr(μ_z q)`.** -/
theorem traceK_mu (q : K) {z : ℕ} (hz : z < 64) : traceK (mu z * q) = if q.lane.toNat.testBit z then 1 else 0 := by
  conv_lhs => rw [eq_sum_bits q, mul_sum]
  change traceHom (∑ j ∈ range 64, _) = _
  rw [map_sum]
  have h : ∀ j ∈ range 64, traceHom (mu z * if q.lane.toNat.testBit j then K.ofBits (2 ^ j) else 0) =
      if q.lane.toNat.testBit j ∧ z = j then 1 else 0 := by
    intro j hj
    by_cases h1 : q.lane.toNat.testBit j
    · simp only [h1, ↓reduceIte, true_and]
      exact traceK_mu_mul z j hz (mem_range.mp hj)
    · simp only [h1, ↓reduceIte, mul_zero, map_zero, false_and, Bool.false_eq_true]
  rw [sum_congr rfl h, sum_eq_single z (fun j _ hj ↦ by simp [Ne.symm hj]) (fun h ↦ absurd (mem_range.mpr hz) h)]
  simp

/-! ## `ψ` on `K` -/

theorem K.pow_two_pow_add_64 (b : K) (n : ℕ) : b ^ 2 ^ (n + 64) = b ^ 2 ^ n := by
  rw [pow_add, mul_comm, pow_mul, K.pow_two_pow_sixtyFour]

/-- `ψ^k` of a word of `K` is a power of the word, `ψ^k = φ^((64 − k) mod 64)` on `K`. -/
theorem psi_ofK (b : K) {k : ℕ} (hk : k < 64) : psi (ofK b) k = ofK (b ^ 2 ^ ((64 - k) % 64)) := by
  rw [psi_eq, iterateFrobenius_def, ← ofK_pow]
  congr 1
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [show 192 - 0 = 0 + 64 + 64 + 64 from rfl, K.pow_two_pow_add_64, K.pow_two_pow_add_64, K.pow_two_pow_add_64]
  · rw [show 192 - k = (64 - k) % 64 + 64 + 64 by omega, K.pow_two_pow_add_64, K.pow_two_pow_add_64]

/-- `Σ_(k<64) f((64 − k) mod 64) = Σ_(k<64) f k`. -/
theorem sum_range_neg (f : ℕ → K) : ∑ k ∈ range 64, f ((64 - k) % 64) = ∑ k ∈ range 64, f k := by
  refine sum_nbij' (fun k ↦ (64 - k) % 64) (fun k ↦ (64 - k) % 64) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ rfl) <;> simp only [mem_range] at hk ⊢ <;> omega

/-- **`Σ_(k<64) ψ^k(a) = Tr(a)`** for `a ∈ K`. -/
theorem sum_psi_ofK (a : K) : ∑ k ∈ range 64, psi (ofK a) k = ofK (traceK a) := by
  rw [sum_congr rfl fun k hk ↦ psi_ofK a (mem_range.mp hk), ← ofK_sum, sum_range_neg (fun k ↦ a ^ 2 ^ k)]; rfl

theorem K.powTwoPow_eq : ∀ (a : K) (k : ℕ), K.powTwoPow a k = a ^ 2 ^ k
  | a, 0 => by simp [K.powTwoPow]
  | a, k + 1 => by rw [K.powTwoPow, K.powTwoPow_eq, ← sq, ← pow_mul, pow_succ']

/-- `(d^(2^k))^(2^((64 − k) mod 64)) = d`. -/
theorem K.pow_two_pow_neg (d : K) {k : ℕ} (hk : k < 64) : (d ^ 2 ^ k) ^ 2 ^ ((64 - k) % 64) = d := by
  rw [← pow_mul, ← pow_add]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  · rw [show k + (64 - k) % 64 = 64 by omega, K.pow_two_pow_sixtyFour]

/-! ## `Dec` through the dual basis -/

theorem decode_add (a b : K) : decode (a + b) = decode a + decode b := by
  rw [decode, decode, decode, ← embed_xor]
  exact congrArg embed (funext fun i ↦ project_add a b i)

/-- `Dec` as an additive map. -/
def decodeHom : K →+ K := AddMonoidHom.mk' decode decode_add

/-- `Dec(q) = Σ_z q_z Dec(g^z)`, `q_z` bit `z` of `q`. -/
theorem decode_eq_sum (q : K) :
    decode q = ∑ z ∈ range 64, if q.lane.toNat.testBit z then decode (K.ofBits (2 ^ z)) else 0 := by
  conv_lhs => rw [eq_sum_bits q]
  change decodeHom (∑ z ∈ range 64, _) = _
  rw [map_sum]
  exact sum_congr rfl fun z _ ↦ by split_ifs; exacts [rfl, map_zero _]

private theorem shift_eq : ∀ z < 64, (1 : UInt64) <<< z.toUInt64 = (2 ^ z : ℕ).toUInt64 := by decide +kernel

theorem dualDecode_eq (k : ℕ) : dualDecode k = ∑ z ∈ range 64, mu z * decode (K.ofBits (2 ^ z)) ^ 2 ^ k := by
  rw [dualDecode, foldl_add_range, zero_add]
  refine sum_congr rfl fun z hz ↦ ?_
  rw [shift_eq z (mem_range.mp hz), K.powTwoPow_eq]
  rfl

theorem K.sum_pow_two_pow (s : Finset ℕ) (f : ℕ → K) (m : ℕ) : (∑ z ∈ s, f z) ^ 2 ^ m = ∑ z ∈ s, f z ^ 2 ^ m := by
  rw [← iterateFrobenius_def (p := 2), map_sum]; rfl

/-- **`Σ_(k<64) ψ^k(m_k q) = Dec(q)`**. The twists' weights `m_k` give `Dec`. -/
theorem sum_psi_dualDecode (q : K) : ∑ k ∈ range 64, psi (ofK (dualDecode k * q)) k = ofK (decode q) := by
  have h : ∀ k ∈ range 64, psi (ofK (dualDecode k * q)) k =
      ofK (∑ z ∈ range 64, (mu z * q) ^ 2 ^ ((64 - k) % 64) * decode (K.ofBits (2 ^ z))) := by
    intro k hk
    rw [psi_ofK _ (mem_range.mp hk), dualDecode_eq, sum_mul, K.sum_pow_two_pow]
    refine congrArg ofK (sum_congr rfl fun z _ ↦ ?_)
    rw [mul_right_comm, mul_pow, K.pow_two_pow_neg _ (mem_range.mp hk)]
  rw [sum_congr rfl h, ← ofK_sum, sum_comm, decode_eq_sum]
  refine congrArg ofK (sum_congr rfl fun z hz ↦ ?_)
  rw [← sum_mul, sum_range_neg (fun k ↦ (mu z * q) ^ 2 ^ k), ← traceK, traceK_mu q (mem_range.mp hz)]
  split_ifs <;> simp

/-- **`Σ_(k<64) ψ^k(μ_z q) = q_z`**, bit `z` of `q`. -/
theorem sum_psi_mu (q : K) {z : ℕ} (hz : z < 64) :
    ∑ k ∈ range 64, psi (ofK (mu z * q)) k = if q.lane.toNat.testBit z then 1 else 0 := by
  rw [sum_psi_ofK, traceK_mu q hz]
  split_ifs <;> simp

end Pi1.Proof

end
