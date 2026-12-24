-- New here: a quotient's chunks at `t`, on the chunk sizes `chunks` makes (completeness).
module

public import Pi1.Complete.Core.Rel.AtT

/-!
# The chunks `chunks` makes

`chunks count` is not strictly descending: `chunks (2^r − 1) = [r − 1, r − 2, r − 2]` (its last chunk rounds the rest
up). Its sizes are **`Desc`**: each later size is at most the size before it, and the later chunks fit in that size's
`2^e` coefficients (`chunks_desc`); they cover `count` (`le_sum_chunks`). On `Desc` sizes the chunks' decomposition
holds (`nov_chunks'`, generalizing `AtT.nov_chunks`), so the verifier's chunk terms at `t` are the quotient at `t`
(**`quotientTerms_eval'`**).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Polynomial QuotientSecurity

namespace Pi1.Complete.Core.Assemble

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Pi1.Sound.Code Pi1.Complete.Core.AtT
open Base.Novel (nov nov_split nov_extend nov_congr nov_zero_fun)

/-- **Chunk sizes that fit**: each later size at most the size before it, the later chunks within its `2^e`
coefficients. -/
def Desc : List Nat → Prop
  | [] => True
  | e :: rest => (∀ x ∈ rest, x ≤ e) ∧ (rest.map (2 ^ ·)).sum ≤ 2 ^ e ∧ Desc rest

/-- **The chunks' decomposition on `Desc` sizes.** -/
theorem nov_chunks' : ∀ (L : List Nat) (N : Nat) (f : Nat → E), Desc L → (∀ e ∈ L, e ≤ N) →
    (L.map (2 ^ ·)).sum ≤ 2 ^ N → (∀ a, (L.map (2 ^ ·)).sum ≤ a → f a = 0) → nov 0 N f = chunksPoly L f
  | [], N, f, _, _, _, hz => by
    rw [chunksPoly, show nov 0 N f = nov 0 N (fun _ ↦ 0) from nov_congr 0 N fun j _ ↦ hz j (by simp), nov_zero_fun]
  | [e], N, f, _, hb, _, hz => by
    have he : e ≤ N := hb e (by simp)
    obtain ⟨m, rfl⟩ : ∃ m, N = e + m := ⟨N - e, by omega⟩
    rw [nov_extend e f (fun a ha ↦ hz a (by simpa using ha)) m, chunksPoly, chunksPoly, mul_zero, add_zero]
  | e :: x :: rest, N, f, hd, hb, hs, hz => by
    obtain ⟨hle, hsum, hd'⟩ := hd
    have he : e < N := by
      have : 2 ^ e < 2 ^ N := by
        simp only [List.map_cons, List.sum_cons] at hs hsum
        have := Nat.two_pow_pos x
        omega
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
    have hz' : ∀ a, 2 ^ (e + 1) ≤ a → f a = 0 := fun a ha ↦ hz a (by
      simp only [List.map_cons, List.sum_cons] at hsum ⊢; rw [pow_succ] at ha; omega)
    obtain ⟨m, rfl⟩ : ∃ m, N = e + 1 + m := ⟨N - (e + 1), by omega⟩
    rw [nov_extend (e + 1) f hz' m, nov_split, chunksPoly]
    congr 2
    exact nov_chunks' (x :: rest) e (fun a ↦ f (2 ^ e + a)) hd' hle hsum fun a ha ↦ hz _ (by
      simp only [List.map_cons, List.sum_cons] at ha ⊢; omega)

/-- **The verifier's chunk terms at `t`**, on `Desc` sizes: for `Q = nov 0 N q` zero past its chunks' total, chunk
`c` read as the novel polynomial of `q` from `S_c`, the terms' values are `scale · Q(t)`. -/
theorem quotientTerms_eval' (st : Stacks) (column : Nat → Column) (sizes : List Nat) (t : E) {n N : Nat}
    (scale : E) (q : Nat → E) (hd : Desc sizes) (hn : ∀ e ∈ sizes, e < n) (hN : ∀ e ∈ sizes, e ≤ N)
    (hs : (sizes.map (2 ^ ·)).sum ≤ 2 ^ N) (hz : ∀ a, (sizes.map (2 ^ ·)).sum ≤ a → q a = 0)
    (hread : ∀ i < sizes.length, termValue st (term (column i) ((digitsE t n).take (sizes.getD i 0)) 1) =
      (nov 0 (sizes.getD i 0) (fun a ↦ q (pre sizes i + a))).eval t) :
    ((quotientTermsE column sizes (digitsE t n) scale).map (termValue st)).sum = scale * (nov 0 N q).eval t := by
  rw [quotientTerms_sum st column sizes _ scale _ hread,
    chunkValues_eval t sizes q 0 scale hn _ fun i hi ↦ by rw [Nat.zero_add],
    nov_chunks' sizes N q hd hN hs hz, chunksPoly_eval]

/-! ## `chunks` -/

theorem go_succ (fuel : Nat) (sizes : List Nat) (left : Nat) :
    chunks.go (fuel + 1) sizes left =
      if left = 0 then sizes
      else if sizes.length = 2 ∧ left ≠ 2 ^ Nat.log2 left then sizes ++ [Nat.log2 left + 1]
      else chunks.go fuel (sizes ++ [Nat.log2 left]) (left - 2 ^ Nat.log2 left) := rfl

theorem go_zero (fuel : Nat) (sizes : List Nat) : chunks.go fuel sizes 0 = sizes := by
  cases fuel <;> rfl

theorem log2_pow_le {n : Nat} (h : n ≠ 0) : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le h

theorem lt_pow_log2 (n : Nat) : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self

/-- `log2 n < k` when `n ≠ 0` and `n < 2^k`. -/
theorem log2_lt_of_lt {n k : Nat} (h : n ≠ 0) (hk : n < 2 ^ k) : Nat.log2 n < k := (Nat.log2_lt h).mpr hk

/-- **`chunks`' three cases**: one chunk, two, or three, the last rounding the rest up. -/
theorem chunks_cases (count : Nat) (hc : count ≠ 0) :
    let t1 := Nat.log2 count
    let l1 := count - 2 ^ t1
    let t2 := Nat.log2 l1
    let l2 := l1 - 2 ^ t2
    let t3 := Nat.log2 l2
    chunks count = (if l1 = 0 then [t1] else if l2 = 0 then [t1, t2] else if l2 ≠ 2 ^ t3 then [t1, t2, t3 + 1]
      else [t1, t2, t3]) := by
  intro t1 l1 t2 l2 t3
  unfold chunks
  rw [show (64 : Nat) = 63 + 1 from rfl, go_succ, ite_eq_right hc]
  simp only [List.length_nil, OfNat.zero_ne_ofNat, false_and, ↓reduceIte, List.nil_append]
  rw [show (63 : Nat) = 62 + 1 from rfl, go_succ]
  by_cases h1 : l1 = 0
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1]
    simp only [List.length_singleton, OfNat.one_ne_ofNat, false_and, ↓reduceIte, List.singleton_append]
    rw [show (62 : Nat) = 61 + 1 from rfl, go_succ]
    by_cases h2 : l2 = 0
    · rw [ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right h2]
      simp only [List.length_nil, List.length_cons, List.nil_append, List.cons_append, Nat.zero_add,
        Nat.reduceAdd, true_and]
      by_cases h3 : l2 ≠ 2 ^ t3
      · rw [ite_eq_left h3, ite_eq_left h3]
      · rw [ite_eq_right h3, ite_eq_right h3]
        have h0 : l2 - 2 ^ Nat.log2 l2 = 0 := by
          rw [ne_eq, not_not] at h3
          have h4 : (2 : Nat) ^ Nat.log2 l2 = 2 ^ t3 := rfl
          omega
        rw [h0, go_zero]

/-- **`chunks`' sizes are `Desc`, cover `count` and are at most `log₂ count`.** -/
theorem chunks_spec (count : Nat) :
    Desc (chunks count) ∧ count ≤ ((chunks count).map (2 ^ ·)).sum ∧ ∀ e ∈ chunks count, e ≤ Nat.log2 count := by
  by_cases hc : count = 0
  · subst hc
    have : chunks 0 = [] := rfl
    rw [this]
    simp [Desc]
  rw [chunks_cases count hc]
  have hb1 := log2_pow_le hc
  have hu1 := lt_pow_log2 count
  set t1 := Nat.log2 count
  set l1 := count - 2 ^ t1
  have hl1 : l1 < 2 ^ t1 := by rw [pow_succ] at hu1; omega
  by_cases h1 : l1 = 0
  · rw [ite_eq_left h1]
    simp [Desc]; omega
  rw [ite_eq_right h1]
  have hb2 := log2_pow_le h1
  have hu2 := lt_pow_log2 l1
  have ht2 : Nat.log2 l1 < t1 := log2_lt_of_lt h1 hl1
  set t2 := Nat.log2 l1
  set l2 := l1 - 2 ^ t2
  have hl2 : l2 < 2 ^ t2 := by rw [pow_succ] at hu2; omega
  have hp2 : 2 ^ t2 < 2 ^ t1 := Nat.pow_lt_pow_right (by norm_num) ht2
  by_cases h2 : l2 = 0
  · rw [ite_eq_left h2]
    refine ⟨⟨by simp; omega, by simp; omega, by simp [Desc]⟩, by simp; omega, by simp; omega⟩
  rw [ite_eq_right h2]
  have hu3 := lt_pow_log2 l2
  have hb3 := log2_pow_le h2
  have ht3 : Nat.log2 l2 < t2 := log2_lt_of_lt h2 hl2
  set t3 := Nat.log2 l2
  have hp3 : 2 ^ (t3 + 1) ≤ 2 ^ t2 := Nat.pow_le_pow_right (by norm_num) ht3
  have hp3' : 2 ^ t3 ≤ 2 ^ t2 := Nat.pow_le_pow_right (by norm_num) ht3.le
  have h2t : 2 * 2 ^ t2 ≤ 2 ^ t1 := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) ht2
  by_cases h3 : l2 ≠ 2 ^ t3
  · rw [ite_eq_left h3]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · simp; omega
    · simp; omega
    · refine ⟨by simp; omega, by simp; omega, by simp [Desc]⟩
    · simp; omega
    · simp; omega
  · rw [ite_eq_right h3]
    rw [ne_eq, not_not] at h3
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · simp; omega
    · simp; omega
    · refine ⟨by simp; omega, by simp; omega, by simp [Desc]⟩
    · simp; omega
    · simp; omega

/-- `chunks`' sizes total at most `2^(log₂ count + 1)`. -/
theorem sum_chunks_le (count : Nat) : ((chunks count).map (2 ^ ·)).sum ≤ 2 ^ (Nat.log2 count + 1) := by
  obtain ⟨hd, -, hle⟩ := chunks_spec count
  rcases hcs : chunks count with _ | ⟨e, rest⟩
  · simp
  · rw [hcs] at hd hle
    obtain ⟨-, hsum, -⟩ := hd
    have he : e ≤ Nat.log2 count := hle e (by simp)
    simp only [List.map_cons, List.sum_cons]
    have : 2 ^ e ≤ 2 ^ Nat.log2 count := Nat.pow_le_pow_right (by norm_num) he
    rw [pow_succ]
    omega

end Pi1.Complete.Core.Assemble

end

/-- info: 'Pi1.Complete.Core.Assemble.quotientTerms_eval'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.quotientTerms_eval'

/-- info: 'Pi1.Complete.Core.Assemble.chunks_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.chunks_spec
