module

public import Pi1.Proof.HonestSpecBasic
public import Pi1.Proof.HonestSpecTablesWrite
public import Pi1.Proof.Sound
public import Pi1.Proof.Fold

/-!
# The Spec prover's tables against the model's

An array holds a table on `V` variables (`IsTable`) if it has at most `2^V` entries and they are the table's values
below `2^V`. A fold keeps this with one variable less (`IsTable.fold`), so the Spec prover's tables after the challenges
`r` hold the model's tables folded at `r` (`IsTable.foldl`). A round's message of two or three such arrays is then the
coefficients of the model's round polynomial (`IsTable.pairMessage`, `IsTable.tripleMessage`). The joint sum's message
is the sum of its products' messages (`message_sum`). The fold messages' twists after the folds at `λ` are the model's
folded bundle (`halve_foldl`), and their upper half is `upperHalf` (`upper_eq`).
-/

@[expose] public section

namespace Pi1.Proof.Honest

open LeanVM.Parameters Spec.Pi1 Spec.Pi1.Keccak Finset Polynomial Pi1.Rounds Pi1.Statement
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-! ## Tables -/

/-- **The array `a` holds the table `f` on `V` variables**, at most `2^V` entries and `f`'s values below `2^V`. -/
def IsTable (V : ℕ) (a : Array E) (f : ℕ → E) : Prop := a.size ≤ 2 ^ V ∧ ∀ i < 2 ^ V, tableOf a i = f i

theorem IsTable.fold {V : ℕ} {a : Array E} {f : ℕ → E} (h : IsTable (V + 1) a f) (x : E) :
    IsTable V (Prover.fold a x) (foldT f x) := by
  have hs := h.1
  rw [pow_succ] at hs
  refine ⟨by simp only [Prover.fold, Array.size_ofFn]; omega, fun i hi ↦ ?_⟩
  rw [tableOf, fold_getD, foldT, foldT, h.2 _ (by rw [pow_succ]; omega), h.2 _ (by rw [pow_succ]; omega)]

/-- **The tables after the challenges `r`** hold the model's tables folded at `r`. -/
theorem IsTable.foldl : ∀ (r : List E) {V W : ℕ} {a : Array E} {f : ℕ → E}, V + r.length = W → IsTable W a f →
    IsTable V (r.foldl Prover.fold a) (foldAll f r)
  | [], _, _, _, _, hW, h => by rw [← hW] at h; exact h
  | x :: r, V, W, a, f, hW, h => by
    rw [List.foldl_cons]
    exact IsTable.foldl r rfl (((show W = V + r.length + 1 by rw [← hW, List.length_cons]; omega) ▸ h).fold x)

theorem pairPoly_congr {a b a' b' : ℕ → E} {n : ℕ} (ha : ∀ i < 2 * n, a i = a' i) (hb : ∀ i < 2 * n, b i = b' i) :
    pairPoly a b n = pairPoly a' b' n := by
  refine sum_congr rfl fun i hi ↦ ?_
  have := mem_range.mp hi
  simp only [ProdSum.lin, ha (2 * i) (by omega), ha (2 * i + 1) (by omega), hb (2 * i) (by omega),
    hb (2 * i + 1) (by omega)]

theorem triplePoly_congr {a b c a' b' c' : ℕ → E} {n : ℕ} (ha : ∀ i < 2 * n, a i = a' i)
    (hb : ∀ i < 2 * n, b i = b' i) (hc : ∀ i < 2 * n, c i = c' i) : triplePoly a b c n = triplePoly a' b' c' n := by
  refine sum_congr rfl fun i hi ↦ ?_
  have := mem_range.mp hi
  simp only [ProdSum.lin, ha (2 * i) (by omega), ha (2 * i + 1) (by omega), hb (2 * i) (by omega),
    hb (2 * i + 1) (by omega), hc (2 * i) (by omega), hc (2 * i + 1) (by omega)]

/-- **A message of two tables** is the coefficients `c_0, c_2` of the model's round polynomial. -/
theorem IsTable.pairMessage {V : ℕ} {a b : Array E} {f g : ℕ → E} (ha : IsTable (V + 1) a f)
    (hb : IsTable (V + 1) b g) :
    Prover.pairMessage a b = ((pairPoly f g (2 ^ V)).coeff 0, (pairPoly f g (2 ^ V)).coeff 2) := by
  have := ha.1
  have := hb.1
  rw [pow_succ] at *
  rw [pairMessage_eq a b (n := 2 ^ V) (by omega), pairPoly_congr (fun i hi ↦ ha.2 i (by rw [pow_succ]; omega))
    (fun i hi ↦ hb.2 i (by rw [pow_succ]; omega))]

/-- **A message of three tables** is the coefficients `c_0, c_2, c_3` of the model's round polynomial. -/
theorem IsTable.tripleMessage {V : ℕ} {a b c : Array E} {f g h : ℕ → E} (ha : IsTable (V + 1) a f)
    (hb : IsTable (V + 1) b g) (hc : IsTable (V + 1) c h) :
    Prover.tripleMessage a b c = ((triplePoly f g h (2 ^ V)).coeff 0, (triplePoly f g h (2 ^ V)).coeff 2,
      (triplePoly f g h (2 ^ V)).coeff 3) := by
  have := ha.1
  have := hb.1
  have := hc.1
  rw [pow_succ] at *
  rw [tripleMessage_eq a b c (n := 2 ^ V) (by omega), triplePoly_congr (fun i hi ↦ ha.2 i (by rw [pow_succ]; omega))
    (fun i hi ↦ hb.2 i (by rw [pow_succ]; omega)) (fun i hi ↦ hc.2 i (by rw [pow_succ]; omega))]

theorem pairPoly_coeff_three (a b : ℕ → E) (n : ℕ) : (pairPoly a b n).coeff 3 = 0 := by
  rw [pairPoly, finsetSum_coeff]
  exact sum_eq_zero fun i _ ↦ (coeff_lin_mul a b i).2.2

theorem foldAll_one (r : List E) : foldAll (fun _ ↦ (1 : E)) r = fun _ ↦ 1 := by
  induction r with
  | nil => rfl
  | cons x r ih =>
    rw [foldAll, List.foldl_cons, show foldT (fun _ ↦ (1 : E)) x = fun _ ↦ 1 from funext fun _ ↦ by
      simp only [foldT, CharTwo.add_self_eq_zero, mul_zero, add_zero]]
    exact ih

/-- A product with the table one is a product of two tables. -/
theorem triplePoly_one (a b : ℕ → E) (n : ℕ) : triplePoly a b (fun _ ↦ 1) n = pairPoly a b n := by
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [ProdSum.lin, CharTwo.add_self_eq_zero, C_0, mul_zero, add_zero, C_1, mul_one]

/-! ## The joint sum -/

theorem foldl_bind (J : Prover.Joint) : ∀ r : List E, r.foldl Prover.Joint.bind J =
    ⟨J.pairs.map fun p ↦ (r.foldl Prover.fold p.1, r.foldl Prover.fold p.2),
      J.triples.map fun p ↦ (r.foldl Prover.fold p.1, r.foldl Prover.fold p.2.1, r.foldl Prover.fold p.2.2)⟩ := by
  intro r
  induction r generalizing J with
  | nil => simp
  | cons x r ih => simp [ih, Prover.Joint.bind, List.map_map, Function.comp_def]

private theorem foldl_sum₂ {α : Type} (F : E × E → α → E × E) (g : α → E × E)
    (hF : ∀ acc a, F acc a = (acc.1 + (g a).1, acc.2 + (g a).2)) : ∀ (l : List α) (acc : E × E),
    l.foldl F acc = (acc.1 + (l.map fun a ↦ (g a).1).sum, acc.2 + (l.map fun a ↦ (g a).2).sum)
  | [], acc => by simp
  | a :: l, acc => by rw [List.foldl_cons, foldl_sum₂ F g hF l, hF]; simp [add_assoc]

private theorem foldl_sum₃ {α : Type} (F : E × E × E → α → E × E × E) (g : α → E × E × E)
    (hF : ∀ acc a, F acc a = (acc.1 + (g a).1, acc.2.1 + (g a).2.1, acc.2.2 + (g a).2.2)) :
    ∀ (l : List α) (acc : E × E × E), l.foldl F acc = (acc.1 + (l.map fun a ↦ (g a).1).sum,
      acc.2.1 + (l.map fun a ↦ (g a).2.1).sum, acc.2.2 + (l.map fun a ↦ (g a).2.2).sum)
  | [], acc => by simp
  | a :: l, acc => by rw [List.foldl_cons, foldl_sum₃ F g hF l, hF]; simp [add_assoc]

/-- **The joint sum's message** is the sum of its products' messages. -/
theorem message_sum (J : Prover.Joint) : J.message =
    ((J.pairs.map fun p ↦ (Prover.pairMessage p.1 p.2).1).sum +
        (J.triples.map fun p ↦ (Prover.tripleMessage p.1 p.2.1 p.2.2).1).sum,
      (J.pairs.map fun p ↦ (Prover.pairMessage p.1 p.2).2).sum +
        (J.triples.map fun p ↦ (Prover.tripleMessage p.1 p.2.1 p.2.2).2.1).sum,
      (J.triples.map fun p ↦ (Prover.tripleMessage p.1 p.2.1 p.2.2).2.2).sum) := by
  unfold Prover.Joint.message
  rw [foldl_sum₂ _ fun p ↦ Prover.pairMessage p.1 p.2]
  · dsimp only
    rw [foldl_sum₃ _ fun p ↦ Prover.tripleMessage p.1 p.2.1 p.2.2]
    · simp only [zero_add]
    · intro _ _; rfl
  · intro _ _; rfl

/-! ## The fold messages -/

theorem halve_getD (T : Array E) (lam : E) {i : ℕ} (hi : i < T.size / 2) :
    (Prover.halve T lam).getD i 0 = T.getD i 0 + phi lam i * T.getD (i + T.size / 2) 0 :=
  getD_ofFn_lt _ _ hi

/-- **The twists after the folds at `λ`** hold the model's folded bundle. -/
theorem halve_foldl (T₀ : Array E) (B : ℕ → E) (h₀ : T₀.size = 64) (hB : ∀ i < 64, T₀.getD i 0 = B i) :
    ∀ lams : List E, lams.length ≤ 6 → (lams.foldl Prover.halve T₀).size = 2 ^ (6 - lams.length) ∧
      ∀ i < 2 ^ (6 - lams.length), (lams.foldl Prover.halve T₀).getD i 0 = foldsOf B lams i := by
  intro lams
  induction lams using List.reverseRecOn with
  | nil => exact fun _ ↦ ⟨h₀, hB⟩
  | append_singleton lams y ih =>
    intro hl
    rw [List.length_append, List.length_singleton] at hl
    obtain ⟨hs, hT⟩ := ih (by omega)
    have hn : 2 ^ (6 - lams.length) / 2 = 2 ^ (6 - (lams.length + 1)) := by
      rw [show 6 - lams.length = 6 - (lams.length + 1) + 1 by omega, pow_succ, Nat.mul_div_cancel _ two_pos]
    have hp : 2 ^ (6 - lams.length) = 2 * 2 ^ (6 - (lams.length + 1)) := by
      rw [← hn, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (by
        rw [show 6 - lams.length = 6 - (lams.length + 1) + 1 by omega, pow_succ, Nat.mul_mod_left]))]
    rw [List.length_append, List.length_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨by simp only [Prover.halve, Array.size_ofFn, hs, hn], fun i hi ↦ ?_⟩
    have hi' : i < (lams.foldl Prover.halve T₀).size / 2 := by rw [hs, hn]; exact hi
    rw [halve_getD _ _ hi', hs, hn, hT i (by omega), hT _ (by omega), foldsOf_append _ _ _ (by omega),
      folds_getD (by omega), foldBundle, show 5 - lams.length = 6 - (lams.length + 1) by omega]

theorem upper_eq (T : Array E) : Prover.upper T = upperHalf (T.size / 2) (tableOf T) := by
  rw [Prover.upper, sum_eq]
  rfl

theorem upperHalf_congr {n : ℕ} {f g : ℕ → E} (h : ∀ i < 2 * n, f i = g i) : upperHalf n f = upperHalf n g :=
  sum_congr rfl fun k hk ↦ by rw [h _ (by have := mem_range.mp hk; omega)]

end Pi1.Proof.Honest

end
