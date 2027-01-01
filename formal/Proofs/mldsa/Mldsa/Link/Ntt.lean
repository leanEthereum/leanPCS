-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Link.Exp
public import Mldsa.Ntt.Bounds
public import Mldsa.Ntt.Pointwise
public import LeanPCS.Spec.Mldsa.Circuit.Verify
import Base.Facts
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# The builder's NTT is `Mldsa.Ntt`'s lazy NTT

`Gb.ntt` (`circuit.rs`'s `ntt`) runs Algorithm 41's three loops in place on exponent integers, each butterfly
`scale_reduce`, `sub_lazy`, `add` (`Mldsa.Link.Exp`). Under every valuation satisfying the final state, if the state
stays `ok` (the Rust's value-free assertions, among them every `2^62` check; `ok` is `build`'s flag, which the deployed
check evaluates):

- each butterfly `(j, j + len)` of layer `l` relates its inputs and outputs as `Mldsa.Ntt`'s `Butterfly` (`BflyR`, from
  `bflyR_of`), its outputs' bounds the Rust's;
- `spec_jloop`, `spec_layer`: a block's and a layer's loops, in place, read through `Done` (the pairs processed);
- **`spec_ntt`**: for an input of `256` exponent integers with one bound `[lo₀, hi₀]`, `0 ≤ lo₀`, `hi₀ ≤ 2^24` (the
  circuit's three inputs, `Mldsa.Ntt`'s `inputs_ok`): the outputs' bounds are `Mldsa.Ntt`'s `bdUpTo 8`, and for input
  integers `x0` there are integers `x` with `x 0 = x0`, `Mldsa.Ntt`'s `LazyNtt x` (so `LazyNtt.ntt_eq`: the output is
  `NTT(x0 mod q)`), and the outputs holding `x 8`.
-/

open LeanPCS

@[expose] public section

namespace Mldsa.Link

open Spec.Field Spec.Membership Spec.Mldsa.Circuit
open Mldsa.Ntt (zIdx len)
open Base (getD_set!_ne getD_set!_eq)

/-! ## One butterfly -/

/-- The modulus of ML-DSA is prime. -/
theorem qMod_prime : qMod.Prime := by
  rw [Nat.prime_def_minFac]
  decide +kernel

/-- The part of `scale_reduce` used by a butterfly, independent of the quotient width. -/
private theorem spec_twiddle (b : ExpInt) (ζ : ℕ) (frac : ℤ × ℤ) (g : Gb) :
    GSpecAt (Gb.scaleReduce b ζ frac qMod 23) g fun t g' => g'.ok = true → 0 ≤ b.lo ∧
      Forced g' (fun val => t.lo = 0 ∧ t.hi = 2 ^ 23 - 1 ∧ ∀ bv, (toE val b).Holds bv →
        ∃ tv : Int, (toE val t).Holds tv ∧ tv ≡ ζ * bv [ZMOD (qMod : ℤ)] ∧ 0 ≤ tv ∧ tv < 2 ^ 23) := by
  refine (spec_scaleReduce b ζ frac _ 23 qMod_prime g).mono fun t g' _ _ h hok =>
    ⟨(h hok).1, fun val hv => ?_⟩
  obtain ⟨h0, hhi, hr⟩ := (h hok).2 val hv
  refine ⟨h0, hhi, fun bv hb => ?_⟩
  obtain ⟨tv, _, ht, he, hl, hu, -⟩ := hr bv hb
  exact ⟨tv, ht, he, hl, hu⟩

/-- **One butterfly's relation** under `val`, as `Mldsa.Ntt`'s `Butterfly`: the outputs' bounds are the Rust's and
checked, and for inputs holding `av`, `bv` there is `t ≡ ζ·bv` modulo `q`, `0 ≤ t < 2^23`, with
`a'` holding `av + t`, `b'` holding `av + 2q − t`. -/
def BflyR (val : Src → K) (ζ : ℕ) (a b a' b' : ExpInt) : Prop :=
  a'.lo = a.lo ∧ a'.hi = a.hi + (2 ^ 23 - 1) ∧ b'.lo = a.lo + 2 * (qMod : ℤ) - (2 ^ 23 - 1) ∧
  b'.hi = a.hi + 2 * (qMod : ℤ) ∧ CheckedB a' ∧ CheckedB b' ∧
  ∀ av bv, (toE val a).Holds av → (toE val b).Holds bv →
    ∃ t : ℤ, t ≡ ζ * bv [ZMOD (qMod : ℤ)] ∧ 0 ≤ t ∧ t < 2 ^ 23 ∧
      (toE val a').Holds (av + t) ∧ (toE val b').Holds (av + 2 * (qMod : ℤ) - t)

/-- The three gadgets of a butterfly give `BflyR`. -/
theorem bflyR_of {a b t hi lo : ExpInt} {ζ : ℕ} {g2 g3 g4 : Gb} (he3 : Ext g2 g3) (he4 : Ext g3 g4)
    (hred : g2.ok = true → 0 ≤ b.lo ∧
      Forced g2 (fun val => t.lo = 0 ∧ t.hi = 2 ^ 23 - 1 ∧ ∀ bv, (toE val b).Holds bv →
        ∃ tv : Int, (toE val t).Holds tv ∧ tv ≡ ζ * bv [ZMOD (qMod : ℤ)] ∧ 0 ≤ tv ∧ tv < 2 ^ 23))
    (hsub : (g3.ok = true → CheckedB hi) ∧
      Forced g3 (fun val => toE val hi = (toE val a).subLazy (toE val t) (2 * (qMod : ℤ)) (val hi.cell) ∧
        val hi.cell * (toE val t).cell = ((toE val a).addConst (2 * (qMod : ℤ))).cell))
    (hadd : Forced g4 (fun val => toE val lo = (toE val a).add (toE val t)) ∧ (g4.ok = true → CheckedB lo))
    (hok : g4.ok = true) : 0 ≤ b.lo ∧ Forced g4 fun val => BflyR val ζ a b lo hi := by
  obtain ⟨hblo, hr⟩ := hred (he3.ok (he4.ok hok))
  refine ⟨hblo, fun val hv => ?_⟩
  have hv3 := hv.of_ext he4
  have hv2 := hv3.of_ext he3
  obtain ⟨htlo, hthi, hrel⟩ := hr val hv2
  obtain ⟨hs1, hs2⟩ := hsub.2 val hv3
  have ha1 := hadd.1 val hv
  have hlo_lo : lo.lo = a.lo + t.lo := congrArg Mldsa.Exp.ExpInt.lo ha1
  have hlo_hi : lo.hi = a.hi + t.hi := congrArg Mldsa.Exp.ExpInt.hi ha1
  have hhi_lo : hi.lo = a.lo + 2 * (qMod : ℤ) - t.hi := congrArg Mldsa.Exp.ExpInt.lo hs1
  have hhi_hi : hi.hi = a.hi + 2 * (qMod : ℤ) - t.lo := congrArg Mldsa.Exp.ExpInt.hi hs1
  refine ⟨by rw [hlo_lo, htlo, add_zero], by rw [hlo_hi, hthi], by rw [hhi_lo, hthi],
    by rw [hhi_hi, htlo, sub_zero], hadd.2 hok, hsub.1 (he4.ok hok), fun av bv ha hb => ?_⟩
  obtain ⟨tv, htv, h1, h2, h3⟩ := hrel bv hb
  refine ⟨tv, h1, h2, h3, ?_, ?_⟩
  · rw [ha1]
    exact ha.add htv
  · exact holds_subLazy ⟨hs1, hs2⟩ ha htv

/-! ## Index geometry -/

/-- `128 >>> l` is `Mldsa.Ntt`'s `len l` below `8`. -/
theorem shift_eq_len {l : ℕ} (hl : l < 8) : 128 >>> l = len l := by
  interval_cases l <;> rfl

/-- `len l` is positive. -/
theorem len_pos' (l : ℕ) : 0 < len l := Nat.two_pow_pos _

/-- A block's lower half: its indices are tops, of the block's `zIdx`. -/
theorem blk_facts {l blk j : ℕ} (h1 : 2 * len l * blk ≤ j) (h2 : j < 2 * len l * blk + len l) :
    Mldsa.Ntt.IsTop l j ∧ j / (2 * len l) = blk := by
  have hp := len_pos' l
  have e1 : j / len l = 2 * blk := Nat.div_eq_of_lt_le (by rw [show 2 * blk * len l = 2 * len l * blk by ring]; omega)
    (by rw [show (2 * blk + 1) * len l = 2 * len l * blk + len l by ring]; omega)
  have e2 : j / (2 * len l) = blk :=
    Nat.div_eq_of_lt_le (by rw [show blk * (2 * len l) = 2 * len l * blk by ring]; omega)
    (by rw [show (blk + 1) * (2 * len l) = 2 * len l * blk + 2 * len l by ring]; omega)
  refine ⟨?_, e2⟩
  show j / len l % 2 = 0
  omega

/-- No top in a block's upper half. -/
theorem not_top_upper {l blk p : ℕ} (h1 : 2 * len l * blk + len l ≤ p) (h2 : p < 2 * len l * blk + 2 * len l) :
    ¬Mldsa.Ntt.IsTop l p := by
  have hp := len_pos' l
  have e1 : p / len l = 2 * blk + 1 := Nat.div_eq_of_lt_le
    (by rw [show (2 * blk + 1) * len l = 2 * len l * blk + len l by ring]; omega)
    (by rw [show (2 * blk + 1 + 1) * len l = 2 * len l * blk + 2 * len l by ring]; omega)
  show ¬(p / len l % 2 = 0)
  omega

/-- Two tops differ by other than `len`. -/
theorem top_add_len_ne {l j j' : ℕ} (hj : Mldsa.Ntt.IsTop l j) (hj' : Mldsa.Ntt.IsTop l j') : j' + len l ≠ j := by
  intro h
  have hp := len_pos' l
  have : j / len l = j' / len l + 1 := by rw [← h, Nat.add_div_right _ hp]
  unfold Mldsa.Ntt.IsTop at hj hj'
  omega

/-- The blocks of a layer cover `256` indices. -/
theorem blocks_cover {l : ℕ} (hl : l < 8) : 2 * len l * 2 ^ l = 256 := by
  interval_cases l <;> rfl

/-- The circuit's `zetas` are `Mldsa.Ntt`'s. -/
theorem zetas_eq {m : ℕ} (hm : m < 256) : Spec.Mldsa.Circuit.zetas.getD m 0 = Mldsa.Ntt.zetas m := by
  simp only [Spec.Mldsa.Circuit.zetas, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range,
    nCoeffs, Spec.Mldsa.Fips204.n, hm, ite_true, Option.map_some, Option.getD_some]
  rfl

/-! ## A block, in place -/

/-- Index `p` is processed when the next lower index is `cur`: a top below `cur`, or the partner of one. -/
def Done (l cur p : ℕ) : Prop :=
  (Mldsa.Ntt.IsTop l p ∧ p < cur) ∨ (¬Mldsa.Ntt.IsTop l p ∧ len l ≤ p ∧ p - len l < cur)

/-- A layer in progress, from its first array `A`: the array has `256` entries, the unprocessed ones `A`'s, and each
processed butterfly is `BflyR` (if `ok`). -/
def LayerInv (l : ℕ) (A : Array ExpInt) (cur : ℕ) (arr : Array ExpInt) (g : Gb) : Prop :=
  arr.size = 256 ∧ (∀ p < 256, ¬Done l cur p → arr.getD p default = A.getD p default) ∧
  (g.ok = true → ∀ j < 256, Mldsa.Ntt.IsTop l j → j < cur → 0 ≤ (A.getD (j + len l) default).lo ∧
    Forced g fun val => BflyR val (Mldsa.Ntt.zetas (zIdx l j)) (A.getD j default) (A.getD (j + len l) default)
      (arr.getD j default) (arr.getD (j + len l) default))

/-- **A block's loop** (`j` over the block's lower half): from the layer's invariant at the block's start to the next
block's. -/
theorem spec_jloop {l : ℕ} (hl : l < 8) (A : Array ExpInt) (blk : ℕ) (hblk : blk < 2 ^ l) (m : ℕ)
    (hm : m + 1 = 2 ^ l + blk) (arr : Array ExpInt) (g : Gb) (hJ : LayerInv l A (2 * len l * blk) arr g) :
    GSpecAt (forIn [2 * (128 >>> l) * blk : 2 * (128 >>> l) * blk + (128 >>> l)] arr fun j s => do
        let t ← Gb.scaleReduce (s.getD (j + (128 >>> l)) default) (zetas.getD (m + 1) 0)
          (Gb.fractions.getD (m + 1) (0, 0)) (↑qMod) 23
        let hi ← Gb.subLazy (s.getD j default) t (2 * ↑qMod)
        let lo ← Gb.add (s.getD j default) t
        pure (ForInStep.yield ((s.set! (j + (128 >>> l)) hi).set! j lo))) g
      fun arr' g' => LayerInv l A (2 * len l * (blk + 1)) arr' g' := by
  rw [shift_eq_len hl]
  have hcov := blocks_cover hl
  have hp := len_pos' l
  have hbl : 2 * len l * (blk + 1) ≤ 256 := by
    rw [← hcov]
    exact Nat.mul_le_mul_left _ hblk
  have hS : 2 * len l * (blk + 1) = 2 * len l * blk + 2 * len l := by ring
  refine (GSpecAt.forIn_range _ _ arr _ (fun j arr g' => LayerInv l A j arr g') g hJ ?_).mono
    fun arr' g' _ _ h => ?_
  · intro j hj1 hj2 s g1 _ ⟨hsz, hun, hdone⟩
    obtain ⟨htop, hblkj⟩ := blk_facts hj1 hj2
    have hz : zetas.getD (m + 1) 0 = Mldsa.Ntt.zetas (zIdx l j) := by
      rw [zetas_eq (by have : 2 ^ l ≤ 128 := by interval_cases l <;> norm_num
                       omega), hm, zIdx, hblkj]
    have hjl : j + len l < 256 := by omega
    have hnd_j : ¬Done l j j := by
      rintro (⟨_, h⟩ | ⟨h, _⟩)
      · omega
      · exact h htop
    have hnd_jl : ¬Done l j (j + len l) := by
      unfold Done
      intro h
      rcases h with ⟨h1, _⟩ | ⟨_, _, h3⟩
      · exact top_add_len_ne h1 htop rfl
      · omega
    have hsa : s.getD j default = A.getD j default := hun j (by omega) hnd_j
    have hsb : s.getD (j + len l) default = A.getD (j + len l) default := hun _ hjl hnd_jl
    rw [hz, hsa, hsb]
    refine (spec_twiddle _ _ _ g1).bind fun t g2 he2 _ hred => (spec_subLazy _ _ _ g2).bind
      fun hi g3 he3 _ hsub => (spec_add _ _ g3).bind fun lo g4 he4 _ hadd => GSpecAt.pure ⟨_, rfl, ?_, ?_, ?_⟩
    · simp [hsz]
    · intro p hp' hnd
      have hpj : p ≠ j := fun h => hnd (by subst h; left; exact ⟨htop, by omega⟩)
      have hpjl : p ≠ j + len l := fun h => hnd (by
        subst h; right; exact ⟨fun h' => top_add_len_ne h' htop rfl, by omega, by omega⟩)
      rw [getD_set!_ne _ _ _ hpj.symm, getD_set!_ne _ _ _ hpjl.symm]
      refine hun p hp' fun hd => hnd ?_
      rcases hd with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨h1, by omega⟩
      · exact Or.inr ⟨h1, h2, by omega⟩
    · intro hok j' hj' htop' hlt
      by_cases hjj : j' = j
      · subst hjj
        have hsz' : (s.set! (j' + len l) hi).size = 256 := by simp [hsz]
        rw [getD_set!_eq _ _ _ (by omega), getD_set!_ne _ _ _ (by omega), getD_set!_eq _ _ _ (by omega)]
        exact bflyR_of he3 he4 hred hsub hadd hok
      · have hj'lt : j' < j := by omega
        have h1 : j' ≠ j + len l := by omega
        have h2 : j' + len l ≠ j := top_add_len_ne htop htop'
        have h3 : j' + len l ≠ j + len l := by omega
        rw [getD_set!_ne _ _ _ (Ne.symm hjj), getD_set!_ne _ _ _ h1.symm, getD_set!_ne _ _ _ h2.symm,
          getD_set!_ne _ _ _ h3.symm]
        obtain ⟨hb, hf⟩ := hdone (he2.ok (he3.ok (he4.ok hok))) j' hj' htop' hj'lt
        exact ⟨hb, (hf.of_ext he2).of_ext he3 |>.of_ext he4⟩
  · obtain ⟨hsz, hun, hdone⟩ := h
    rw [show 2 * len l * blk + (2 * len l * blk + len l - 2 * len l * blk) = 2 * len l * blk + len l by omega]
      at hun hdone
    have hskip : ∀ p, Mldsa.Ntt.IsTop l p → p < 2 * len l * (blk + 1) → p < 2 * len l * blk + len l :=
      fun p htop hlt => by
        by_contra hge
        exact not_top_upper (blk := blk) (by omega) (by omega) htop
    refine ⟨hsz, fun p hp' hnd => hun p hp' fun hd => hnd ?_, fun hok j hj htop hlt => hdone hok j hj htop
      (hskip j htop hlt)⟩
    rcases hd with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1, by omega⟩
    · exact Or.inr ⟨h1, h2, by omega⟩

/-! ## A layer, the layers -/

/-- **A layer's loop** (the blocks): from its first array `A` to the processed layer (`LayerInv` at `256`); the
counter `m` from `2^l − 1` to `2^(l+1) − 1`. -/
theorem spec_layer {l : ℕ} (hl : l < 8) (A : Array ExpInt) (hA : A.size = 256) (m : ℕ) (hm : m = 2 ^ l - 1)
    (g : Gb) :
    GSpecAt (forIn [:2 ^ l] (A, m) fun blk (st : Array ExpInt × ℕ) => do
        let a' ← forIn [2 * (128 >>> l) * blk : 2 * (128 >>> l) * blk + (128 >>> l)] st.1 fun j s => do
          let t ← Gb.scaleReduce (s.getD (j + (128 >>> l)) default) (zetas.getD (st.2 + 1) 0)
            (Gb.fractions.getD (st.2 + 1) (0, 0)) (↑qMod) 23
          let hi ← Gb.subLazy (s.getD j default) t (2 * ↑qMod)
          let lo ← Gb.add (s.getD j default) t
          pure (ForInStep.yield ((s.set! (j + (128 >>> l)) hi).set! j lo))
        pure (ForInStep.yield (a', st.2 + 1))) g
      fun st g' => st.2 = 2 ^ (l + 1) - 1 ∧ LayerInv l A 256 st.1 g' := by
  have h1 : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  refine (GSpecAt.forIn_range 0 (2 ^ l) (A, m) _
    (fun blk st g' => st.2 = 2 ^ l - 1 + blk ∧ LayerInv l A (2 * len l * blk) st.1 g') g
    ⟨by simp [hm], hA, fun _ _ _ => rfl, fun _ _ _ _ h => absurd h (by omega)⟩ ?_).mono
    fun st g' _ _ ⟨hm', hinv⟩ => ⟨by rw [hm', pow_succ]; omega, by
      rw [Nat.zero_add, Nat.sub_zero, blocks_cover hl] at hinv; exact hinv⟩
  intro blk _ hblk st g1 _ ⟨hm1, hinv⟩
  exact (spec_jloop hl A blk hblk st.2 (by omega) st.1 g1 hinv).bind fun a' g2 _ _ h =>
    GSpecAt.pure ⟨_, rfl, by simp only; omega, h⟩

/-- Extensions keep a layer's invariant. -/
theorem LayerInv.of_ext {l : ℕ} {A : Array ExpInt} {cur : ℕ} {arr : Array ExpInt} {g g' : Gb} (h : Ext g g')
    (hi : LayerInv l A cur arr g) : LayerInv l A cur arr g' :=
  ⟨hi.1, hi.2.1, fun hok j hj ht hlt => by
    obtain ⟨hb, hf⟩ := hi.2.2 (h.ok hok) j hj ht hlt
    exact ⟨hb, hf.of_ext h⟩⟩

/-- **The NTT's layers**: arrays `As 0 = a, …, As 8 = out` of `256` exponent integers, each layer processed
(`LayerInv … 256`, if `ok`). -/
theorem spec_ntt_layers (a : Array ExpInt) (ha : a.size = 256) (g : Gb) :
    GSpecAt (Gb.ntt a) g fun out g' => ∃ As : ℕ → Array ExpInt, As 0 = a ∧ As 8 = out ∧
      (∀ l ≤ 8, (As l).size = 256) ∧ (g'.ok = true → ∀ l < 8, LayerInv l (As l) 256 (As (l + 1)) g') := by
  unfold Gb.ntt
  dsimp only
  let L : Nat → Array ExpInt × ℕ → Gb → Prop := fun l st g' => st.2 = 2 ^ l - 1 ∧
    ∃ As : ℕ → Array ExpInt, As 0 = a ∧ As l = st.1 ∧ (∀ l' ≤ l, (As l').size = 256) ∧
      (g'.ok = true → ∀ l' < l, LayerInv l' (As l') 256 (As (l' + 1)) g')
  refine (GSpecAt.forIn_range 0 8 (a, 0) _ L g ⟨rfl, fun _ => a, rfl, rfl, fun _ _ => ha,
    fun _ l' h => absurd h (by omega)⟩ ?_).bind fun st g' _ _ ⟨_, As, h0, h8, hsz, hrel⟩ =>
      GSpecAt.pure ⟨As, h0, h8, hsz, hrel⟩
  intro l _ hl st g1 _ ⟨hm, As, h0, hl', hsz, hrel⟩
  refine (spec_layer hl st.1 (hl' ▸ hsz l le_rfl) st.2 hm g1).bind fun st' g2 he2 _ ⟨hm', hinv⟩ =>
    GSpecAt.pure ⟨_, rfl, hm', fun k => if k = l + 1 then st'.1 else As k, by simp [h0], by simp, ?_, ?_⟩
  · intro l' hl''
    by_cases h : l' = l + 1
    · simp only [h, ite_true]
      exact hinv.1
    · simp only [h, ite_false]
      exact hsz l' (by omega)
  · intro hok l' hl''
    have hne : l' ≠ l + 1 := by omega
    simp only [hne, ite_false]
    by_cases h : l' = l
    · subst h
      simp only [ite_true]
      rw [hl']
      exact hinv
    · have hne' : l' + 1 ≠ l + 1 := by omega
      simp only [hne', ite_false]
      exact (hrel (he2.ok hok) l' (by omega)).of_ext he2

/-! ## The NTT -/

open Classical in
/-- The integer an exponent integer holds under `val` (any, `0` if none). -/
noncomputable def intOf (val : Src → K) (e : ExpInt) : ℤ :=
  if h : ∃ v, (toE val e).Holds v then h.choose else 0

/-- `intOf` holds when some integer does. -/
theorem intOf_holds {val : Src → K} {e : ExpInt} {v : ℤ} (h : (toE val e).Holds v) :
    (toE val e).Holds (intOf val e) := by
  have hx : ∃ v, (toE val e).Holds v := ⟨v, h⟩
  rw [intOf, dite_eq_left hx]
  exact hx.choose_spec

/-- `intOf` is the integer held, for a checked exponent integer. -/
theorem intOf_eq {val : Src → K} {e : ExpInt} {v : ℤ} (h : (toE val e).Holds v) (hc : CheckedB e) : intOf val e = v :=
  (intOf_holds h).unique h hc

/-- **The builder's NTT is `Mldsa.Ntt`'s lazy NTT.** For `256` exponent integers with one bound `[lo₀, hi₀]`, `0 ≤ lo₀`,
`hi₀ ≤ 2^24`: if `ok`, under every satisfying valuation the outputs' bounds are `Mldsa.Ntt`'s `bdUpTo 8`, and input
integers `x0` extend to integers `x` with `x 0 = x0`, `LazyNtt x`, the outputs holding `x 8`. -/
theorem spec_ntt (a : Array ExpInt) (ha : a.size = 256) (lo₀ hi₀ : ℤ)
    (hb : ∀ p < 256, (a.getD p default).lo = lo₀ ∧ (a.getD p default).hi = hi₀) (hlo : 0 ≤ lo₀)
    (hhi : hi₀ ≤ 2 ^ 24) (g : Gb) :
    GSpecAt (Gb.ntt a) g fun out g' => g'.ok = true → out.size = 256 ∧ Forced g' fun val =>
      (∀ j : Fin 256, (out.getD j default).lo = (Mldsa.Ntt.bdUpTo 8 (fun _ => (lo₀, hi₀)) j).1 ∧
        (out.getD j default).hi = (Mldsa.Ntt.bdUpTo 8 (fun _ => (lo₀, hi₀)) j).2) ∧
      ∀ x0 : Fin 256 → ℤ, (∀ j : Fin 256, (toE val (a.getD j default)).Holds (x0 j)) →
        ∃ x : ℕ → Fin 256 → ℤ, x 0 = x0 ∧ Mldsa.Ntt.LazyNtt x ∧
          ∀ j : Fin 256, (toE val (out.getD j default)).Holds (x 8 j) := by
  refine (spec_ntt_layers a ha g).mono fun out g' _ _ ⟨As, h0, h8, hsz, hrel⟩ hok => ⟨h8 ▸ hsz 8 le_rfl,
    fun val hv => ?_⟩
  subst h8 h0
  set B0 : Fin 256 → ℤ × ℤ := fun _ => (lo₀, hi₀)
  have hq : ((qMod : ℕ) : ℤ) = ((Mldsa.Ntt.q : ℕ) : ℤ) := rfl
  -- every butterfly
  have BF : ∀ l < 8, ∀ j < 256, Mldsa.Ntt.IsTop l j →
      BflyR val (Mldsa.Ntt.zetas (zIdx l j)) ((As l).getD j default) ((As l).getD (j + len l) default)
        ((As (l + 1)).getD j default) ((As (l + 1)).getD (j + len l) default) := fun l hl j hj ht =>
    ((hrel hok l hl).2.2 hok j hj ht hj).2 val hv
  -- the bounds
  have hbd : ∀ l ≤ 8, ∀ j : Fin 256, ((As l).getD j default).lo = (Mldsa.Ntt.bdUpTo l B0 j).1 ∧
      ((As l).getD j default).hi = (Mldsa.Ntt.bdUpTo l B0 j).2 := by
    intro l
    induction l with
    | zero => intro _ j; exact hb j j.isLt
    | succ l ih =>
      intro hl j
      have hl8 : l < 8 := by omega
      simp only [Mldsa.Ntt.bdUpTo, Mldsa.Ntt.bdLayer]
      by_cases ht : Mldsa.Ntt.IsTop l j
      · obtain ⟨e1, e2, -⟩ := BF l hl8 j j.isLt ht
        rw [ite_eq_left ht]
        exact ⟨by rw [e1, (ih (by omega) j).1], by rw [e2, (ih (by omega) j).2]⟩
      · obtain ⟨h1, h2, -, -⟩ := Mldsa.Ntt.bot_geom hl8 j.isLt ht
        have hlt : j.val - len l < 256 := by omega
        obtain ⟨-, -, e3, e4, -⟩ := BF l hl8 _ hlt h2
        rw [Nat.sub_add_cancel h1] at e3 e4
        rw [ite_eq_right ht, Mldsa.Ntt.get_lt _ hlt]
        exact ⟨by rw [e3, (ih (by omega) ⟨_, hlt⟩).1, hq], by rw [e4, (ih (by omega) ⟨_, hlt⟩).2, hq]⟩
  refine ⟨hbd 8 le_rfl, fun x0 hx0 => ?_⟩
  -- every entry checked
  have hchk : ∀ l ≤ 8, ∀ j < 256, CheckedB ((As l).getD j default) := by
    intro l hl j hj
    cases l with
    | zero =>
      obtain ⟨e1, e2⟩ := hb j hj
      refine ⟨?_, ?_⟩ <;> rw [Mldsa.Exp.intBound]
      · rw [e1]; linarith
      · rw [e2]; linarith
    | succ l =>
      by_cases ht : Mldsa.Ntt.IsTop l j
      · exact (BF l (by omega) j hj ht).2.2.2.2.1
      · obtain ⟨h1, h2, -, -⟩ := Mldsa.Ntt.bot_geom (by omega) hj ht
        have := (BF l (by omega) (j - len l) (by omega) h2).2.2.2.2.2.1
        rwa [Nat.sub_add_cancel h1] at this
  let x : ℕ → Fin 256 → ℤ := fun l j => if l = 0 then x0 j else intOf val ((As l).getD j default)
  have hx0' : x 0 = x0 := rfl
  have hxs : ∀ l j, x (l + 1) j = intOf val ((As (l + 1)).getD j default) := fun l j => by
    simp only [x, Nat.add_one_ne_zero, ite_false]
  -- every entry holds its integer
  have H : ∀ l ≤ 8, ∀ j : Fin 256, (toE val ((As l).getD j default)).Holds (x l j) := by
    intro l
    induction l with
    | zero => intro _ j; exact hx0 j
    | succ l ih =>
      intro hl j
      rw [hxs]
      by_cases ht : Mldsa.Ntt.IsTop l j
      · obtain ⟨h1, -, -, -⟩ := Mldsa.Ntt.top_geom (by omega) j.isLt ht
        obtain ⟨-, -, -, -, -, -, hrel'⟩ := BF l (by omega) j j.isLt ht
        obtain ⟨t, -, -, -, ha', -⟩ := hrel' _ _ (ih (by omega) j) (ih (by omega) ⟨_, h1⟩)
        exact intOf_holds ha'
      · obtain ⟨h1, h2, -, -⟩ := Mldsa.Ntt.bot_geom (by omega) j.isLt ht
        have hlt : j.val - len l < 256 := by omega
        obtain ⟨-, -, -, -, -, -, hrel'⟩ := BF l (by omega) _ hlt h2
        obtain ⟨t, -, -, -, -, hb'⟩ := hrel' _ _ (ih (by omega) ⟨_, hlt⟩)
          (ih (by omega) ⟨_, by omega⟩)
        rw [Nat.sub_add_cancel h1] at hb'
        exact intOf_holds hb'
  refine ⟨x, hx0', fun l hl j ht => ?_, H 8 le_rfl⟩
  obtain ⟨h1, -, -, -⟩ := Mldsa.Ntt.top_geom hl j.isLt ht
  obtain ⟨-, -, -, -, -, -, hrel'⟩ := BF l hl j j.isLt ht
  obtain ⟨t, e1, e2, e3, ha', hb'⟩ := hrel' _ _ (H l hl.le j) (H l hl.le ⟨_, h1⟩)
  rw [Mldsa.Ntt.get_lt _ h1, Mldsa.Ntt.get_lt _ h1, hxs, hxs, intOf_eq ha' (hchk _ hl j j.isLt),
    intOf_eq hb' (hchk _ hl _ h1)]
  exact ⟨t, e1, e2, e3, rfl, rfl⟩

/-! ## Congruences, the pointwise check -/

/-- **`assert_congruent(lhs, x)`** (`Mldsa.Exp`'s `congruent_sound`): if `ok`, under every satisfying valuation, `lhs`
holding `lv` and `x` holding `xv` give `lv + q·M = xv + q·k` for some `k`, `M = ⌊x.hi / q⌋ + 1`. -/
theorem spec_assertCongruent (lhs x : ExpInt) (g : Gb) :
    GSpecAt (Gb.assertCongruent lhs x) g fun _ g' => g'.ok = true → Forced g' fun val =>
      ∀ lv xv, (toE val lhs).Holds lv → (toE val x).Holds xv →
        ∃ k : ℤ, lv + (qMod : ℤ) * (x.hi.tdiv qMod + 1) = xv + (qMod : ℤ) * k := by
  unfold Gb.assertCongruent
  dsimp only
  refine (spec_addConst _ _ g).bind fun l' g1 _ _ ⟨hl', hlc⟩ => (spec_bits _ g1).bind fun kb g2 he2 _ ⟨hksz, hkb⟩ =>
    (spec_intFromBits _ _ 0 g2).bind fun qk g3 he3 _ ⟨hqk, _⟩ => (spec_add _ _ g3).bind
      fun r g4 he4 _ ⟨hr, hrc⟩ => (spec_assertIntEq _ _ g4).bind fun _ g5 he5 _ ⟨hassert, _⟩ =>
        GSpecAt.pure fun hok val hv lv xv hl hx => ?_
  have hv4 := hv.of_ext he5
  have hv3 := hv4.of_ext he4
  have hv2 := hv3.of_ext he3
  have hv1 := hv2.of_ext he2
  have hQK : toE val qk = Mldsa.Exp.ExpInt.reduceQK qMod (kb.toList.map val) := by
    rw [hqk val hv3, bitPairs_binary val kb qMod hksz]
    rfl
  have hR : toE val r = (toE val x).add (Mldsa.Exp.ExpInt.reduceQK qMod (kb.toList.map val)) := by
    rw [hr val hv4, hQK]
  have hL : toE val l' = (toE val lhs).addConst (qMod * (x.hi.tdiv qMod + 1)) := hl' val hv1
  obtain ⟨k, -, -, hk⟩ := Mldsa.Exp.ExpInt.congruent_sound hl hx (hkb.map hv2)
    (by rw [← hL]; exact hlc (he2.ok (he3.ok (he4.ok (he5.ok hok)))))
    (by rw [← hR]; exact hrc (he5.ok hok))
    (by rw [← hL, ← hR]; exact hassert val hv)
  exact ⟨k, hk⟩

/-- **The pointwise check at slot `(i, s)`** holds, as `Mldsa.Ntt`'s `PointwiseCheck`, under every valuation: for
`ẑ_j[s]` holding `zh j`, `ĉ[s]` holding `ch`, `ŵ_i[s]` holding `xv`. -/
def SlotOk (key : ExpandedKey) (zHat : Array (Array ExpInt)) (cHat : Array ExpInt) (wHat : Array (Array ExpInt))
    (i s : ℕ) (g : Gb) : Prop :=
  Forced g fun val => ∀ (zh : Fin 7 → ℤ) (ch xv : ℤ),
    (∀ j : Fin 7, (toE val ((zHat.getD j #[]).getD s default)).Holds (zh j)) →
    (toE val (cHat.getD s default)).Holds ch → (toE val ((wHat.getD i #[]).getD s default)).Holds xv →
    Mldsa.Ntt.PointwiseCheck (fun j : Fin 7 => (key.a i j s : ℤ)) (key.t i s) zh ch xv
      (((wHat.getD i #[]).getD s default).hi.tdiv qMod + 1)

/-- Extensions keep a slot's check. -/
theorem SlotOk.of_ext {key : ExpandedKey} {zHat : Array (Array ExpInt)} {cHat : Array ExpInt}
    {wHat : Array (Array ExpInt)} {i s : ℕ} {g g' : Gb} (h : Ext g g') (hs : SlotOk key zHat cHat wHat i s g) :
    SlotOk key zHat cHat wHat i s g' :=
  Forced.of_ext h hs

/-- A function on `Fin 7` read on `ℕ`. -/
def fin7 (zh : Fin 7 → ℤ) (j : ℕ) : ℤ := if h : j < 7 then zh ⟨j, h⟩ else 0

/-- `scale`'s integer: if `ok`, a scaled exponent integer holds `ζ` times the integer. -/
theorem scale_holds {b r : ExpInt} {zeta : ℕ} {g : Gb}
    (h : g.ok = true → 0 ≤ b.lo ∧ CheckedB r ∧ Forced g (fun val => ∃ σ : ℕ → K,
      Mldsa.Exp.ExpInt.Squares (val b.cell) σ (Nat.size zeta) ∧ toE val r = (toE val b).scale σ zeta))
    (hok : g.ok = true) : Forced g fun val => ∀ u, (toE val b).Holds u → (toE val r).Holds (u * zeta) :=
  fun val hv u hu => by
    obtain ⟨σ, hσ, hr⟩ := (h hok).2.2 val hv
    rw [hr]
    exact hu.scale hσ

/-- **One slot**: the scalings, the sum, the congruence. -/
theorem spec_slot (key : ExpandedKey) (zHat : Array (Array ExpInt)) (cHat : Array ExpInt)
    (wHat : Array (Array ExpInt)) (i s : ℕ) (ht : key.t i s ≤ qMod) (g : Gb) :
    GSpecAt (do
        let lhs ← Gb.scale (cHat.getD s default) ((qMod - key.t i s) % qMod)
        let r ← forIn [:lCols] lhs fun j r => do
          let term ← Gb.scale ((zHat.getD j #[]).getD s default) (key.a i j s)
          let x ← Gb.add r term
          pure (ForInStep.yield x)
        Gb.assertCongruent r ((wHat.getD i #[]).getD s default)
        pure (ForInStep.yield PUnit.unit)) g
      fun r g' => r = .yield PUnit.unit ∧ (g'.ok = true → SlotOk key zHat cHat wHat i s g') := by
  set ct : ℕ := (qMod - key.t i s) % qMod
  let R : ℕ → ExpInt → Gb → Prop := fun k lhs g' => g'.ok = true → Forced g' fun val =>
    ∀ (zh : Fin 7 → ℤ) (ch : ℤ), (∀ j : Fin 7, (toE val ((zHat.getD j #[]).getD s default)).Holds (zh j)) →
      (toE val (cHat.getD s default)).Holds ch →
      (toE val lhs).Holds (ch * ct + ∑ j ∈ Finset.range k, fin7 zh j * (key.a i j s : ℤ))
  refine (spec_scale _ _ g).bind fun c0 g1 _ _ hc0 => ?_
  refine (GSpecAt.forIn_range 0 lCols c0 _ R g1 (fun hok val hv zh ch _ hch => by
      rw [Finset.range_zero, Finset.sum_empty, add_zero]
      exact scale_holds hc0 hok val hv ch hch) ?_).bind fun r g2 he2 _ hR => ?_
  · intro j _ hj lhs g' _ hl
    refine (spec_scale _ _ g').bind fun term g3 he3 _ hterm => (spec_add _ _ g3).bind
      fun x g4 he4 _ ⟨hx, _⟩ => GSpecAt.pure ⟨x, rfl, fun hok val hv zh ch hzh hch => ?_⟩
    have hv3 := hv.of_ext he4
    have hv2 := hv3.of_ext he3
    have h1 := hl (he3.ok (he4.ok hok)) val hv2 zh ch hzh hch
    have h2 := scale_holds hterm (he4.ok hok) val hv3 (zh ⟨j, hj⟩) (hzh ⟨j, hj⟩)
    rw [hx val hv, Finset.sum_range_succ, ← add_assoc]
    have : fin7 zh j = zh ⟨j, hj⟩ := by rw [fin7, dite_eq_left (show j < 7 from hj)]
    rw [this]
    exact h1.add h2
  refine (spec_assertCongruent _ _ g2).bind fun _ g3 he3 _ hcong =>
    GSpecAt.pure ⟨rfl, fun hok val hv zh ch xv hzh hch hxv => ?_⟩
  have h1 := hR (he3.ok hok) val (hv.of_ext he3) zh ch hzh hch
  obtain ⟨k, hk⟩ := hcong hok val hv _ xv h1 hxv
  refine ⟨k, ?_⟩
  have hsum : ∑ j : Fin 7, (key.a i j s : ℤ) * zh j = ∑ j ∈ Finset.range lCols, fin7 zh j * (key.a i j s : ℤ) := by
    rw [show lCols = 7 from rfl, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [fin7, mul_comm]
  have hct : ((ct : ℕ) : ℤ) = ((Mldsa.Ntt.q : ℤ) - key.t i s) % Mldsa.Ntt.q := by
    rw [Int.natCast_mod, Nat.cast_sub ht]
    rfl
  rw [hsum, ← hct, show ((Mldsa.Ntt.q : ℕ) : ℤ) = ((qMod : ℕ) : ℤ) from rfl]
  rw [Nat.zero_add, Nat.sub_zero] at hk
  linarith

/-- **The pointwise checks** (`run`'s congruences): if `ok`, every slot `(i, s)`, `i < 8`, `s < 256`, satisfies
`Mldsa.Ntt`'s `PointwiseCheck` (for a key with `t̂ ≤ q`). -/
theorem spec_pointwise (key : ExpandedKey) (zHat : Array (Array ExpInt)) (cHat : Array ExpInt)
    (wHat : Array (Array ExpInt)) (hkey : ∀ i < kRows, ∀ s < nCoeffs, key.t i s ≤ qMod) (g : Gb) :
    GSpecAt (Gb.pointwise key zHat cHat wHat) g fun _ g' => g'.ok = true →
      ∀ i < kRows, ∀ s < nCoeffs, SlotOk key zHat cHat wHat i s g' := by
  unfold Gb.pointwise
  dsimp only
  refine (GSpecAt.forIn_range 0 kRows PUnit.unit _
    (fun i0 _ g' => g'.ok = true → ∀ i < i0, ∀ s < nCoeffs, SlotOk key zHat cHat wHat i s g') g
    (fun _ i h => absurd h (by omega)) ?_).bind fun _ g' _ _ h => GSpecAt.pure fun hok i hi s hs =>
      h hok i (by omega) s hs
  intro i0 _ hi0 _ g1 _ hprev
  refine (GSpecAt.forIn_range 0 nCoeffs PUnit.unit _
    (fun s0 _ g' => g'.ok = true → (∀ i < i0, ∀ s < nCoeffs, SlotOk key zHat cHat wHat i s g') ∧
      ∀ s < s0, SlotOk key zHat cHat wHat i0 s g') g1
    (fun hok => ⟨hprev hok, fun _ h => absurd h (by omega)⟩) ?_).bind fun _ g2 _ _ h =>
      GSpecAt.pure ⟨_, rfl, fun hok i hi s hs => ?_⟩
  · intro s0 _ hs0 _ g3 _ hinv
    refine (spec_slot key zHat cHat wHat i0 s0 (hkey i0 hi0 s0 hs0) g3).mono
      fun r g4 he4 _ ⟨hr, hslot⟩ => ⟨PUnit.unit, hr, fun hok => ⟨fun i hi s hs => ?_, fun s hs => ?_⟩⟩
    · exact ((hinv (he4.ok hok)).1 i hi s hs).of_ext he4
    · by_cases hss : s = s0
      · subst hss; exact hslot hok
      · exact ((hinv (he4.ok hok)).2 s (by omega)).of_ext he4
  · obtain ⟨h1, h2⟩ := h hok
    by_cases hii : i = i0
    · subst hii; exact h2 s (by omega)
    · exact h1 i (by omega) s hs

end Mldsa.Link

end
