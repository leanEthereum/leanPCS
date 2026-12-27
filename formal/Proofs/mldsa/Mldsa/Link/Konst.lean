-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Link.Spec
public import Mldsa.Exp.Order
public import LeanPcs.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# `konst`: the builder's constants

`Gb.konst c` returns `0`, `1`, `3` as the constant sources, a cached source for a word built before, or builds the
word `w = c.lane` from `1` by Horner's rule, a row `(3, b_i, acc)` for each bit `b_i` of `w` below its top bit, from
the top down, and caches it. Under every satisfying valuation the row gives `b_i + g·acc` (`3 = g + 1`), so after
the bits from `top` down to `i` the accumulator is `Σ_j b_{i+j} g^j`, and at the end `Σ_{j ≤ top} b_j g^j`, which is
the word `w` (`ofBits_eq_sum_g`: `K.ofBits_eq_sum` with `x^j = g^j`, `g_pow_eq_ofBits`).

- `spec_konst`: the output reads `c`, and the cache stays sound;
- `spec_konst_gexp`: `konst (gexp e)` reads `g^e`, `Mldsa.Exp.gz e` (`gexp_eq_gz`).
-/

@[expose] public section

namespace Mldsa.Link

open Spec.Field Spec.Membership Spec.Mldsa.Circuit

/-! ## Words as polynomials in `g` -/

/-- One step of `x^c · x = x^(c+1)` below `x^64`, checked by the kernel. -/
theorem ofBits_two_pow_mul_g : ∀ c < 63, K.ofBits (2 ^ c) * g = K.ofBits (2 ^ (c + 1)) := by
  decide +kernel

/-- **`g^c` is the word `2^c`** (`x^c`) for `c < 64`. -/
theorem g_pow_eq_ofBits : ∀ c < 64, g ^ c = K.ofBits (2 ^ c) := by
  intro c
  induction c with
  | zero => intro _; rw [pow_zero]; decide +kernel
  | succ c ih =>
    intro hc
    rw [pow_succ, ih (by omega), ofBits_two_pow_mul_g c (by omega)]

/-- `K`'s constant `3` (`THREE = F64(3)`, `Spec.Membership.three`) is `g + 1`: a Horner row `(3, b, acc)` gives
`b + g · acc`. -/
theorem three_K : K.ofBits 3 = g + 1 := by decide

/-- `K.ofLane w` is `K.ofBits` of its number. -/
theorem ofLane_eq_ofBits (w : UInt64) : K.ofLane w = K.ofBits w.toNat := by
  rw [K.ofBits, UInt64.ofNat_toNat]

/-- **A word as a polynomial in `g`**: `N = Σ_{j < n} b_j g^j` for `N < 2^n`, `n ≤ 64`. -/
theorem ofBits_eq_sum_g {N n : Nat} (hN : N < 2 ^ n) (hn : n ≤ 64) :
    K.ofBits N = ∑ j ∈ Finset.range n, Mldsa.Bits.bitF (N.testBit j) * g ^ j := by
  rw [K.ofBits_eq_sum hN]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [g_pow_eq_ofBits j (by simp only [Finset.mem_range] at hj; omega), Mldsa.Bits.bitF]
  split <;> simp

/-- `gexp e` (`gadgets.rs`) is `Mldsa.Exp`'s `g^e`. -/
theorem gexp_eq_gz (e : Int) : gexp e = Mldsa.Exp.gz e := by
  rw [Mldsa.Exp.gz_eq_pow_emod, gexp, order]
  norm_num
  rfl

/-! ## The gadget -/

/-- Running `modify`. -/
theorem grun_modify (f : Gb → Gb) (g : Gb) : grun (modify f : GbM Unit) g = ((), f g) := rfl

/-- Horner's step on the sum: `b_i + g · Σ_j b_{i+1+j} g^j = Σ_j b_{i+j} g^j`. -/
theorem horner_sum (b : ℕ → K) (i k : Nat) :
    b i + g * ∑ j ∈ Finset.range (k + 1), b (i + 1 + j) * g ^ j = ∑ j ∈ Finset.range (k + 2), b (i + j) * g ^ j := by
  rw [Finset.sum_range_succ' _ (k + 1), Finset.mul_sum, Nat.add_zero, pow_zero, mul_one, add_comm]
  refine congrArg (· + b i) (Finset.sum_congr rfl fun j _ => ?_)
  rw [show i + (j + 1) = i + 1 + j by omega, pow_succ]
  ring

/-- `(w >>> i) % 2 = 1` is bit `i`. -/
theorem shiftRight_mod_two (w i : Nat) : ((w >>> i) % 2 = 1) = (w.testBit i = true) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, decide_eq_true_iff]

/-- The top bit of a nonzero number is set. -/
theorem testBit_log2 {w : Nat} (hw : w ≠ 0) : w.testBit (Nat.log2 w) = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
  have h1 : 2 ^ Nat.log2 w ≤ w := Nat.log2_self_le hw
  have h2 : w < 2 ^ (Nat.log2 w + 1) := Nat.lt_log2_self
  rw [pow_succ] at h2
  rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]

/-- `get` reads the state and changes nothing. -/
theorem spec_get (g : Gb) : GSpecAt (get : GbM Gb) g fun x g' => x = g ∧ g' = g :=
  fun hc => ⟨Ext.refl g, hc, rfl, rfl⟩

/-- The cache entry inserted by `konst`, for a source reading the word. -/
theorem cacheOk_insert {g : Gb} (hok : CacheOk g) (w : UInt64) (s : Src)
    (hs : Forced g fun val => val s = K.ofLane w) :
    CacheOk { g with consts := g.consts.insert w s } := by
  have he : Ext g { g with consts := g.consts.insert w s } :=
    ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, id⟩
  refine ⟨fun w' s' h => ?_, fun r sq h => (hok.squares r sq h).of_ext he⟩
  rw [Std.HashMap.get?_insert] at h
  split at h
  · next hw =>
    cases h
    have : w = w' := by simpa using hw
    subst this
    exact hs.of_ext he
  · exact (hok.consts w' s' h).of_ext he

/-- **`konst c`** reads `c` under every satisfying valuation; the cache stays sound. -/
theorem spec_konst (c : K) (g : Gb) :
    GSpecAt (Gb.konst c) g fun o g' => Forced g' fun val => val o = c := by
  have hc : c = K.ofLane c.lane := rfl
  unfold Gb.konst
  dsimp only
  split_ifs with h0 h1 h3
  · exact GSpecAt.pure fun val hv => by dsimp only; rw [hv.zero, hc, h0]; rfl
  · exact GSpecAt.pure fun val hv => by dsimp only; rw [hv.one, hc, h1]; rfl
  · exact GSpecAt.pure fun val hv => by dsimp only; rw [hv.three, hc, h3]; decide +kernel
  refine (spec_get g).bind fun x g1 _ hok1 ⟨hx, hg1⟩ => ?_
  subst hx hg1
  split
  · next s hs => exact GSpecAt.pure fun val hv => by dsimp only; rw [hok1.consts _ s hs val hv]
  set w := c.lane with hwdef
  have hw0 : w.toNat ≠ 0 := fun h => h0 (UInt64.toNat_inj.mp (by rw [h]; rfl))
  set top := topBit w.toNat with htop
  have hlt : w.toNat < 2 ^ (top + 1) := Nat.lt_log2_self
  have h64 : top < 64 := by
    have := UInt64.toNat_lt w
    exact (Nat.log2_lt hw0).2 this
  let I : Nat → Src → Gb → Prop := fun k acc g' =>
    Forced g' fun val => val acc = ∑ j ∈ Finset.range (k + 1), Mldsa.Bits.bitF (w.toNat.testBit (top - k + j)) * g ^ j
  refine (GSpecAt.forIn_range 0 top Src.one _ I _ ?_ ?_).bind fun s g2 _ hok2 hI => ?_
  · intro val hv
    show val .one = _
    rw [hv.one, Nat.zero_add, Finset.sum_range_one, pow_zero, mul_one, Nat.sub_zero, Nat.add_zero, htop, topBit,
      testBit_log2 hw0]
    rfl
  · intro i _ hi acc g' _ hacc
    refine (spec_row _ _ _ g').bind fun o g'' he _ ⟨_, hf⟩ => GSpecAt.pure ⟨o, rfl, fun val hv => ?_⟩
    have hv' := hv.of_ext he
    show val o = _
    rw [hf val hv.toRSat, hacc val hv', hv'.three, show top - (i + 1) = top - 1 - i by omega,
      show i + 1 + 1 = i + 2 from rfl, ← horner_sum (fun n => Mldsa.Bits.bitF (w.toNat.testBit n)) (top - 1 - i) i,
      show top - 1 - i + 1 = top - i by omega]
    have hb : val (if w.toNat >>> (top - 1 - i) % 2 = 1 then Src.one else Src.zero) =
        Mldsa.Bits.bitF (w.toNat.testBit (top - 1 - i)) := by
      rw [Mldsa.Bits.bitF]
      split_ifs with h1 h2 h2
      · exact hv'.one
      · rw [shiftRight_mod_two] at h1; exact absurd h1 h2
      · rw [shiftRight_mod_two] at h1; exact absurd h2 h1
      · exact hv'.zero
    rw [hb, Spec.Membership.three, three_K]
    have h2 := CharTwo.add_self_eq_zero
      (∑ j ∈ Finset.range (i + 1), Mldsa.Bits.bitF (w.toNat.testBit (top - i + j)) * g ^ j)
    linear_combination h2
  · have hs : Forced g2 fun val => val s = K.ofLane w := fun val hv => by
      show val s = _
      rw [hI val hv, ofLane_eq_ofBits, ofBits_eq_sum_g hlt (by omega)]
      refine Finset.sum_congr (by congr 1; omega) fun j _ => ?_
      rw [show top - (0 + (top - 0)) + j = j by omega]
    intro hok
    rw [grun_bind, grun_modify, grun_pure]
    have he : Ext g2 { g2 with consts := g2.consts.insert w s } :=
      ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, id⟩
    exact ⟨he, cacheOk_insert hok w s hs, fun val hv => (hs val (hv.of_ext he)).trans hc.symm⟩

/-- **`konst (gexp e)`** reads `g^e` (`Mldsa.Exp`'s `gz e`): the cell of the constant exponent integer `e`. -/
theorem spec_konst_gexp (e : Int) (g : Gb) :
    GSpecAt (Gb.konst (gexp e)) g fun o g' => Forced g' fun val => val o = Mldsa.Exp.gz e :=
  (spec_konst _ g).mono fun _ _ _ _ h val hv => (h val hv).trans (gexp_eq_gz e)

end Mldsa.Link

end
