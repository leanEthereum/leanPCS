-- New here: a quotient whose pieces are a polynomial's values is that polynomial, and fits (π1's quotients,
-- completeness).
module

public import Pi1.Complete.Core.Rel.Quot.Interp

/-!
# `quotientOn` on exact pieces

**`quotientOn_exact`**: if every piece `quotientOn` asks for (on the prefix's blocks and on the check's block after
them) holds the values of the polynomial `Q = Σ_a q_a X_a` at its points, `q` zero from `count ≤ T` on, then the
quotient's coefficients are `q`'s first `T`, its check holds and it fits its count.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset Polynomial QuotientSecurity

namespace Pi1.Complete.Core.Quot

open LeanVM.Parameters Spec.Membership Spec.Pi1.Prover
open Base.Novel (nov nov_extend nov_congr)
open Base.Novel (getD_ofFn)

/-! ## `Spec.Pi1.log2Ceil` -/

/-- `v ≤ 2 ^ log2Ceil v`. -/
theorem le_pow_log2Ceil (v : ℕ) : v ≤ 2 ^ Spec.Pi1.log2Ceil v := by
  unfold Spec.Pi1.log2Ceil
  split_ifs with h
  · simp; omega
  · have := Nat.lt_log2_self (n := v - 1); omega

/-- `log2Ceil v ≤ k` when `v ≤ 2^k`. -/
theorem log2Ceil_le {v k : ℕ} (hv : v ≤ 2 ^ k) : Spec.Pi1.log2Ceil v ≤ k := by
  unfold Spec.Pi1.log2Ceil
  split_ifs with h
  · omega
  · have := (Nat.log2_lt (n := v - 1) (k := k) (by omega)).mpr (by omega)
    omega

/-! ## The pieces put together -/

/-- `N` pieces of `2^p` values from `s` on, appended. -/
theorem inner_pieces (piece : ℕ → ℕ → Array E) (s p : ℕ) (Qv : ℕ → E) :
    ∀ (N : ℕ) (acc : Array E), (∀ jj < N, (piece (s + jj * 2 ^ p) p).size = 2 ^ p ∧
      ∀ i < 2 ^ p, (piece (s + jj * 2 ^ p) p).getD i 0 = Qv (s + jj * 2 ^ p + i)) →
    ((List.range N).foldl (fun acc jj ↦ acc ++ piece (s + jj * 2 ^ p) p) acc).size = acc.size + N * 2 ^ p ∧
    (∀ i < acc.size, ((List.range N).foldl (fun acc jj ↦ acc ++ piece (s + jj * 2 ^ p) p) acc).getD i 0 =
      acc.getD i 0) ∧
    ∀ i < N * 2 ^ p,
      ((List.range N).foldl (fun acc jj ↦ acc ++ piece (s + jj * 2 ^ p) p) acc).getD (acc.size + i) 0 = Qv (s + i)
  | 0, acc, _ => by simp
  | N + 1, acc, hpc => by
    obtain ⟨hs, hlo, hhi⟩ := inner_pieces piece s p Qv N acc fun jj hj ↦ hpc jj (by omega)
    obtain ⟨hps, hpg⟩ := hpc N (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨by rw [Array.size_append, hs, hps]; ring, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [getD_append_of_lt _ _ (by rw [hs]; nlinarith), hlo i hi]
    · by_cases h1 : i < N * 2 ^ p
      · rw [getD_append_of_lt _ _ (by rw [hs]; omega), hhi i h1]
      · rw [getD_append_of_ge _ _ (by rw [hs]; omega), hs]
        have h2 : i - N * 2 ^ p < 2 ^ p := by rw [add_mul, one_mul] at hi; omega
        rw [show acc.size + i - (acc.size + N * 2 ^ p) = i - N * 2 ^ p by omega, hpg _ h2]
        congr 1; omega

/-- The prefix's values: block `k`'s pieces of `2^min(e_k, cap)` points. -/
def prefixValues (sizes : List ℕ) (base cap : ℕ) (piece : ℕ → ℕ → Array E) : Array E :=
  ((prefixStarts sizes base).zip sizes).foldl (fun acc (s, e) ↦
    let p := min e cap
    (List.range (2 ^ (e - p))).foldl (fun acc j ↦ acc ++ piece (s + j * 2 ^ p) p) acc) #[]

/-- `quotientOn` is the prefix's `interpolatePrefix` coefficients, `count`, and whether their values on the next `2^g`
  points equal `piece`'s. -/
theorem quotientOn_eq (sizes : List ℕ) (base g cap count : ℕ) (piece : ℕ → ℕ → Array E) :
    quotientOn sizes base g cap count piece =
      let novel := interpolatePrefix sizes base (prefixValues sizes base cap piece)
      ⟨novel, count, valuesOnE (Spec.Pi1.log2Ceil novel.size) (Array.ofFn (n := 2 ^ Spec.Pi1.log2Ceil novel.size) fun i ↦
        novel.getD i.val 0) (base + novel.size) g == piece (base + novel.size) g⟩ := rfl

/-- **The prefix's values are the polynomial's** at `ω_(base + i)`, `i < T`. -/
theorem prefixValues_spec {sizes : List ℕ} {base cap : ℕ} {piece : ℕ → ℕ → Array E} {Qv : ℕ → E}
    (hd : sizes.Pairwise (· > ·)) (hdvd : 2 ^ (ex sizes 0 + 1) ∣ base)
    (hpiece : ∀ first p, p ≤ cap → 2 ^ p ∣ first → base ≤ first → first + 2 ^ p ≤ base + T sizes →
      (piece first p).size = 2 ^ p ∧ ∀ i < 2 ^ p, (piece first p).getD i 0 = Qv (first + i)) :
    (prefixValues sizes base cap piece).size = T sizes ∧
      ∀ i < T sizes, (prefixValues sizes base cap piece).getD i 0 = Qv (base + i) := by
  unfold prefixValues
  rw [blocks_eq]
  suffices h : ∀ k ≤ sizes.length,
      let acc := ((List.range k).map fun k ↦ (base + S sizes k, ex sizes k)).foldl (fun acc (s, e) ↦
        let p := min e cap
        (List.range (2 ^ (e - p))).foldl (fun acc j ↦ acc ++ piece (s + j * 2 ^ p) p) acc) #[]
      acc.size = S sizes k ∧ ∀ i < S sizes k, acc.getD i 0 = Qv (base + i) by
    have := h sizes.length le_rfl
    simp only [S_length] at this
    exact this
  intro k
  induction k with
  | zero => intro _; simp [S_zero]
  | succ k ih =>
    intro hk
    obtain ⟨hs, hg⟩ := ih (by omega)
    have hkn : k < sizes.length := by omega
    have hs1 := S_succ sizes hkn
    have hT1 := S_le_T sizes (k + 1)
    have hdv : 2 ^ ex sizes k ∣ base + S sizes k := by
      have hle : ex sizes k ≤ ex sizes 0 := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · exact le_rfl
        · exact (ex_lt hd hpos hkn).le
      exact Nat.dvd_add ((Nat.pow_dvd_pow 2 (by omega)).trans hdvd)
        ((Nat.pow_dvd_pow 2 (Nat.le_succ _)).trans (dvd_S hd hkn))
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.foldl_append, List.foldl_cons,
      List.foldl_nil] at hs hg ⊢
    have hp : min (ex sizes k) cap ≤ ex sizes k := min_le_left _ _
    have hsplit : 2 ^ (ex sizes k - min (ex sizes k) cap) * 2 ^ min (ex sizes k) cap = 2 ^ ex sizes k := by
      rw [← pow_add]; congr 1; omega
    obtain ⟨hs', hlo, hhi⟩ := inner_pieces piece (base + S sizes k) (min (ex sizes k) cap) Qv
      (2 ^ (ex sizes k - min (ex sizes k) cap)) _ fun jj hjj ↦ by
        have hjj' : jj * 2 ^ min (ex sizes k) cap + 2 ^ min (ex sizes k) cap ≤ 2 ^ ex sizes k := by
          rw [← hsplit, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hjj
        refine hpiece _ _ (min_le_right _ _) (Nat.dvd_add ((Nat.pow_dvd_pow 2 hp).trans hdv) (Nat.dvd_mul_left _ _)) (by omega) ?_
        omega
    rw [hs, hsplit] at hs' hhi
    refine ⟨by rw [hs', hs1], fun i hi ↦ ?_⟩
    by_cases h1 : i < S sizes k
    · rw [hlo i (by rw [hs]; exact h1), hg i h1]
    · have := hhi (i - S sizes k) (by omega)
      rw [show S sizes k + (i - S sizes k) = i by omega, show base + S sizes k + (i - S sizes k) = base + i by omega]
        at this
      exact this

/-- **A quotient whose pieces are the polynomial's values is exact and fits**: its coefficients are `q`'s first
`T`, its check holds, and it fits its count. -/
theorem quotientOn_exact {sizes : List ℕ} {base g cap count : ℕ} {piece : ℕ → ℕ → Array E} {q : ℕ → E}
    (hd : sizes.Pairwise (· > ·)) (hsmall : ∀ j < sizes.length, ex sizes j < basisSize)
    (hdvd : 2 ^ (ex sizes 0 + 1) ∣ base) (hg : 2 ^ g ∣ base + T sizes)
    (hfits : base + T sizes + 2 ^ g ≤ 2 ^ basisSize) (hcount : count ≤ T sizes) (hq : ∀ a, count ≤ a → q a = 0)
    (hgcap : g ≤ cap)
    (hpiece : ∀ first p, p ≤ cap → 2 ^ p ∣ first → base ≤ first → first + 2 ^ p ≤ base + T sizes + 2 ^ g →
      (piece first p).size = 2 ^ p ∧
        ∀ i < 2 ^ p, (piece first p).getD i 0 = (nov 0 basisSize q).eval (ofK (point (first + i)))) :
    (quotientOn sizes base g cap count piece).novel = Array.ofFn (n := T sizes) (fun a ↦ q a.val) ∧
      (quotientOn sizes base g cap count piece).holds = true ∧ (quotientOn sizes base g cap count piece).fits = true := by
  have hT2 : T sizes ≤ 2 ^ basisSize := by have := Nat.one_le_two_pow (n := g); omega
  obtain ⟨hvs, hvg⟩ := prefixValues_spec (cap := cap) (Qv := fun x ↦ (nov 0 basisSize q).eval (ofK (point x))) hd hdvd
    (fun first p h0 h1 h2 h3 ↦ hpiece first p h0 h1 h2 (by omega))
  have hyp : Hyp sizes base q := ⟨hd, hsmall, hdvd, by omega, fun a ha ↦ hq a (by omega)⟩
  have hnovel := interpolatePrefix_eq hyp _ hvs fun i hi ↦ hvg i hi
  rw [quotientOn_eq]
  simp only
  rw [hnovel, Array.size_ofFn]
  set m := Spec.Pi1.log2Ceil (T sizes)
  have hm : T sizes ≤ 2 ^ m := le_pow_log2Ceil _
  have hm36 : m ≤ basisSize := log2Ceil_le hT2
  have hpad : (Array.ofFn (n := 2 ^ m) fun i ↦ (Array.ofFn (n := T sizes) fun a ↦ q a.val).getD i.val 0).size =
      2 ^ m := Array.size_ofFn
  have hpadget : ∀ a < 2 ^ m, (Array.ofFn (n := 2 ^ m) fun i ↦
      (Array.ofFn (n := T sizes) fun a ↦ q a.val).getD i.val 0).getD a 0 = q a := by
    intro a ha
    rw [getD_ofFn _ ha]
    by_cases hlt : a < T sizes
    · rw [getD_ofFn _ hlt]
    · have hsz : (Array.ofFn (n := T sizes) fun a ↦ q a.val).size ≤ a := by simp only [Array.size_ofFn]; omega
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hsz, Option.getD_none, hq a (by omega)]
  have hQm : nov 0 basisSize q = nov 0 m q := by
    have := nov_extend m q (fun a ha ↦ hq a (by omega)) (basisSize - m)
    rwa [Nat.add_sub_cancel' hm36] at this
  have hcheck : (valuesOnE m (Array.ofFn (n := 2 ^ m) fun i ↦
      (Array.ofFn (n := T sizes) fun a ↦ q a.val).getD i.val 0) (base + T sizes) g ==
      piece (base + T sizes) g) = true := by
    obtain ⟨hps, hpg⟩ := hpiece (base + T sizes) g hgcap hg (by omega) le_rfl
    rw [beq_iff_eq]
    apply Array.ext
    · rw [hps]
      unfold valuesOnE ofLimbArrays limbArrays
      simp only [List.map_cons, List.map_nil, Array.size_ofFn]
      exact valuesOnK_size m _ (by rw [Array.size_map, hpad]) _ _
    · intro i h1 h2
      have hi : i < 2 ^ g := by rw [hps] at h2; exact h2
      have e1 := valuesOnE_getD hm36 _ hpad hg hfits hi
      have e2 := hpg i hi
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Option.getD_some] at e1
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2, Option.getD_some] at e2
      rw [e1, e2, hQm, nov_congr 0 m (g := q) fun a ha ↦ hpadget a ha]
  refine ⟨rfl, hcheck, ?_⟩
  unfold Quot.fits
  simp only [hcheck, ↓reduceIte, Array.size_ofFn, List.all_eq_true, List.mem_range', beq_iff_eq]
  rintro i ⟨k, hk, rfl⟩
  rw [one_mul, getD_ofFn _ (Nat.add_lt_of_lt_sub' hk), hq _ (Nat.le_add_right _ _)]

end Pi1.Complete.Core.Quot

end

/-- info: 'Pi1.Complete.Core.Quot.quotientOn_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.quotientOn_exact
