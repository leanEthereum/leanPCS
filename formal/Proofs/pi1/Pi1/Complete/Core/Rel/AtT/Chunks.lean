-- New here: a quotient's chunks at `t` (completeness, the identities at `t`).
module

public import Pi1.Complete.Core.Rel.AtT.Digits
public import Pi1.Complete.Core.Rel.Holds

/-!
# A quotient's chunks at `t`

`C2` holds a quotient `Q = nov 0 N q` in chunks of `2^(e_c)` coefficients, sizes `e_0 ≥ e_1 ≥ …` (`chunks`,
`chunkNovel`): chunk `c` is `q` from `S_c = Σ_(c' < c) 2^(e_c')`. Since the sizes descend, `X_(S_c + a) =
(Π_(c' < c) w_(e_c')) X_a` for `a < 2^(e_c)`, so

  `Q = Σ_c (Π_(c' < c) w_(e_c')) · nov 0 e_c (q (S_c + ·))`  (**`chunksPoly`**, `S_c` is `pre`),

which is what the verifier's chunk terms state at `t` (`quotientTermsE`: chunk `c` at `w.take e_c`, coefficient
`scale · Π_(c' < c) w[e_c']`): **`quotientTerms_sum`** (the terms' values, from the chunks' values) and
**`chunkValues_eval`** (at the digits of `t`, `scale` times the chunks' polynomial at `t`). The decomposition of `Q`
is `Assemble/Chunks.lean`'s `nov_chunks'`.
-/

@[expose] public section

open Finset Polynomial QuotientSecurity

namespace Pi1.Complete.Core.AtT

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Pi1.Sound.Code
open Base.Novel (nov nov_split nov_extend nov_congr nov_zero_fun)

/-! ## The chunks' decomposition -/

/-- `S_c`: the coefficients before chunk `c`. -/
def pre (sizes : List ℕ) (c : ℕ) : ℕ := ((sizes.take c).map (2 ^ ·)).sum

/-- The chunks' polynomial `Σ_c (Π_(c' < c) w_(e_c')) · nov 0 e_c (f (S_c + ·))`. -/
noncomputable def chunksPoly : List ℕ → (ℕ → E) → E[X]
  | [], _ => 0
  | e :: rest, f => nov 0 e f + digitPoly e * chunksPoly rest (fun a ↦ f (2 ^ e + a))

/-- The chunks' polynomial at a point, chunk by chunk. -/
noncomputable def chunksAt : List ℕ → (ℕ → E) → E → E
  | [], _, _ => 0
  | e :: rest, f, x => (nov 0 e f).eval x + QuotientSecurity.sq^[e] x * chunksAt rest (fun a ↦ f (2 ^ e + a)) x

/-- `chunksPoly L f` at `x` is `chunksAt L f x`. -/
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
      cases column k <;> simp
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

end Pi1.Complete.Core.AtT

end
