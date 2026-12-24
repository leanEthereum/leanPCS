-- New here: a quotient's chunks at `t` (completeness, the identities at `t`).
module

public import Pi1.Complete.Core.Rel.AtT.Digits

/-!
# A quotient's chunks at `t`

`C2` holds a quotient `Q = nov 0 N q` in chunks of `2^(e_c)` coefficients, sizes `e_0 > e_1 > …` (`chunks`,
`chunkNovel`): chunk `c` is `q` from `S_c = Σ_(c' < c) 2^(e_c')`. Since the sizes descend, `X_(S_c + a) =
(Π_(c' < c) w_(e_c')) X_a` for `a < 2^(e_c)`, so

  `Q = Σ_c (Π_(c' < c) w_(e_c')) · nov 0 e_c (q (S_c + ·))`  (**`nov_chunks`**),

which is what the verifier's chunk terms state at `t` (`quotientTermsE`: chunk `c` at `w.take e_c`, coefficient
`scale · Π_(c' < c) w[e_c']`): **`quotientTerms_sum`** (the terms' values, from the chunks' values) and
**`quotientTerms_eval`** (at the digits of `t`, `scale · Q(t)`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset Polynomial QuotientSecurity

namespace Pi1.Complete.Core.AtT

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Pi1.Sound.Code Pi1.Complete.Core.Values
open Membership.Completeness.Novel (nov nov_split nov_extend nov_congr nov_zero_fun)

/-! ## The chunks' decomposition -/

/-- `S_c`: the coefficients before chunk `c`. -/
def pre (sizes : List ℕ) (c : ℕ) : ℕ := ((sizes.take c).map (2 ^ ·)).sum

/-- The chunks' polynomial `Σ_c (Π_(c' < c) w_(e_c')) · nov 0 e_c (f (S_c + ·))`. -/
noncomputable def chunksPoly : List ℕ → (ℕ → E) → E[X]
  | [], _ => 0
  | e :: rest, f => nov 0 e f + digitPoly e * chunksPoly rest (fun a ↦ f (2 ^ e + a))

theorem sum_pow_lt_of_desc : ∀ (L : List ℕ) (b : ℕ), L.Pairwise (· > ·) → (∀ e ∈ L, e < b) →
    (L.map (2 ^ ·)).sum < 2 ^ b
  | [], b, _, _ => by simp
  | e :: rest, b, hd, hb => by
    rw [List.pairwise_cons] at hd
    have he : e < b := hb e (by simp)
    have hrest := sum_pow_lt_of_desc rest e hd.2 fun x hx ↦ hd.1 x hx
    simp only [List.map_cons, List.sum_cons]
    have : 2 ^ e + 2 ^ e ≤ 2 ^ b := by
      rw [← two_mul, ← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) he
    omega

/-- **The chunks**: on descending sizes all below `N`, a table zero past their total is the chunks' sum. -/
theorem nov_chunks : ∀ (L : List ℕ) (N : ℕ) (f : ℕ → E), L.Pairwise (· > ·) → (∀ e ∈ L, e < N) →
    (∀ a, (L.map (2 ^ ·)).sum ≤ a → f a = 0) → nov 0 N f = chunksPoly L f
  | [], N, f, _, _, hz => by
    rw [chunksPoly]
    rw [show nov 0 N f = nov 0 N (fun _ ↦ 0) from nov_congr 0 N fun j _ ↦ hz j (by simp), nov_zero_fun]
  | e :: rest, N, f, hd, hb, hz => by
    rw [List.pairwise_cons] at hd
    have he : e < N := hb e (by simp)
    have hrest := sum_pow_lt_of_desc rest e hd.2 fun x hx ↦ hd.1 x hx
    have hz' : ∀ a, 2 ^ (e + 1) ≤ a → f a = 0 := fun a ha ↦ hz a (by
      simp only [List.map_cons, List.sum_cons]; rw [pow_succ] at ha; omega)
    obtain ⟨m, rfl⟩ : ∃ m, N = e + 1 + m := ⟨N - (e + 1), by omega⟩
    rw [nov_extend (e + 1) f hz' m, nov_split, chunksPoly]
    congr 2
    exact nov_chunks rest e (fun a ↦ f (2 ^ e + a)) hd.2 (fun x hx ↦ hd.1 x hx) fun a ha ↦ hz _ (by
      simp only [List.map_cons, List.sum_cons]; omega)

/-- The chunks' polynomial at a point, chunk by chunk. -/
noncomputable def chunksAt : List ℕ → (ℕ → E) → E → E
  | [], _, _ => 0
  | e :: rest, f, x => (nov 0 e f).eval x + QuotientSecurity.sq^[e] x * chunksAt rest (fun a ↦ f (2 ^ e + a)) x

theorem chunksPoly_eval : ∀ (L : List ℕ) (f : ℕ → E) (x : E), (chunksPoly L f).eval x = chunksAt L f x
  | [], _, _ => by simp [chunksPoly, chunksAt]
  | e :: rest, f, x => by
    rw [chunksPoly, chunksAt, Polynomial.eval_add, Polynomial.eval_mul, digitPoly_eval, chunksPoly_eval rest]

/-! ## The verifier's chunk terms -/

/-- The terms' values from a start `k`, a scale `s`: `Σ_i s Π_(i' < i) w[e_i'] · val (k + i)`. -/
def chunkValues (w : List E) (val : ℕ → E) : List ℕ → ℕ → E → E
  | [], _, _ => 0
  | e :: rest, k, s => s * val k + chunkValues w val rest (k + 1) (s * w[e]!)

theorem quotientTerms_fold (st : Stacks) (column : ℕ → Column) (w : List E) (val : ℕ → E) :
    ∀ (L : List ℕ) (k : ℕ) (acc : Array (Term E) × E),
    (∀ i < L.length, termValue st (term (column (k + i)) (w.take (L.getD i 0)) 1) = val (k + i)) →
    (((L.zipIdx k).foldl (fun (acc : Array (Term E) × E) (e, chunk) ↦
      (acc.1.push (term (column chunk) (w.take e) acc.2), acc.2 * w[e]!)) acc).1.toList.map (termValue st)).sum =
      (acc.1.toList.map (termValue st)).sum + chunkValues w val L k acc.2
  | [], k, acc, _ => by simp [chunkValues]
  | e :: rest, k, acc, hread => by
    rw [List.zipIdx_cons, List.foldl_cons]
    rw [quotientTerms_fold st column w val rest (k + 1) _ fun i hi ↦ by
      have := hread (i + 1) (by simp; omega); rw [show k + (i + 1) = k + 1 + i by omega] at this; simpa using this]
    have h0 := hread 0 (by simp)
    simp only [Nat.add_zero, List.getD_cons_zero] at h0
    have hval : termValue st (term (column k) (w.take e) acc.2) = acc.2 * val k := by
      rw [← h0]
      unfold termValue term
      cases column k <;> simp [mul_assoc]
    rw [chunkValues, Array.toList_push, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      hval, add_assoc]

/-- **The verifier's chunk terms**: their values sum to the chunks' values. -/
theorem quotientTerms_sum (st : Stacks) (column : ℕ → Column) (sizes : List ℕ) (w : List E) (scale : E)
    (val : ℕ → E)
    (hread : ∀ i < sizes.length, termValue st (term (column i) (w.take (sizes.getD i 0)) 1) = val i) :
    ((quotientTermsE column sizes w scale).map (termValue st)).sum = chunkValues w val sizes 0 scale := by
  unfold quotientTermsE
  rw [quotientTerms_fold st column w val sizes 0 _ fun i hi ↦ by rw [Nat.zero_add]; exact hread i hi]
  simp

/-- At the digits of `t`, the chunks' values with chunk `c` the novel polynomial of `f` from `S_c` are the chunks'
polynomial at `t`. -/
theorem chunkValues_eval (t : E) {n : ℕ} : ∀ (L : List ℕ) (f : ℕ → E) (k : ℕ) (s : E), (∀ e ∈ L, e < n) →
    ∀ val : ℕ → E, (∀ i < L.length, val (k + i) = (nov 0 (L.getD i 0) (fun a ↦ f (pre L i + a))).eval t) →
    chunkValues (digitsE t n) val L k s = s * chunksAt L f t
  | [], _, _, _, _, _, _ => by simp [chunkValues, chunksAt]
  | e :: rest, f, k, s, hb, val, hval => by
    have h0 := hval 0 (by simp)
    simp only [Nat.add_zero, List.getD_cons_zero, pre, List.take_zero, List.map_nil, List.sum_nil,
      Nat.zero_add] at h0
    rw [chunkValues, chunksAt, h0, getElem!_digitsE t (hb e (by simp)),
      chunkValues_eval t rest (fun a ↦ f (2 ^ e + a)) (k + 1) _ (fun x hx ↦ hb x (by simp [hx])) val
        fun i hi ↦ by
          have := hval (i + 1) (by simp; omega)
          rw [show k + (i + 1) = k + 1 + i by omega] at this
          rw [this]
          simp only [List.getD_cons_succ, pre, List.take_succ_cons, List.map_cons, List.sum_cons]
          congr 2; funext a; rw [Nat.add_assoc]]
    ring

/-- **The verifier's chunk terms at `t`**: for a quotient `Q = nov 0 N q` zero past its chunks' total, chunk `c` read
as the novel polynomial of `q` from `S_c`, the terms' values are `scale · Q(t)`. -/
theorem quotientTerms_eval (st : Stacks) (column : ℕ → Column) (sizes : List ℕ) (t : E) {n N : ℕ} (scale : E)
    (q : ℕ → E) (hd : sizes.Pairwise (· > ·)) (hn : ∀ e ∈ sizes, e < n) (hN : ∀ e ∈ sizes, e < N)
    (hz : ∀ a, (sizes.map (2 ^ ·)).sum ≤ a → q a = 0)
    (hread : ∀ i < sizes.length, termValue st (term (column i) ((digitsE t n).take (sizes.getD i 0)) 1) =
      (nov 0 (sizes.getD i 0) (fun a ↦ q (pre sizes i + a))).eval t) :
    ((quotientTermsE column sizes (digitsE t n) scale).map (termValue st)).sum = scale * (nov 0 N q).eval t := by
  rw [quotientTerms_sum st column sizes _ scale _ hread,
    chunkValues_eval t sizes q 0 scale hn _ fun i hi ↦ by rw [Nat.zero_add],
    nov_chunks sizes N q hd hN hz, chunksPoly_eval]

end Pi1.Complete.Core.AtT

end

/-- info: 'Pi1.Complete.Core.AtT.nov_chunks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.AtT.nov_chunks

/-- info: 'Pi1.Complete.Core.AtT.quotientTerms_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.AtT.quotientTerms_eval
