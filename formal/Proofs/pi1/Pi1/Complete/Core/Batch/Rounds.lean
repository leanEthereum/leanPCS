-- New here: the prover's batching sumcheck rounds against the verifier's, on the stream it writes.
module

public import Pi1.Complete.Core.Batch.Tables
public import Pi1.Complete.Core.Batch.Reads

/-!
# The batch's rounds, prover and verifier

On tables that are the folds of a sum of products `P` at the point so far (`TabsAt`), with the claim `P.T` there:

* **a pair round** (`pair_step`): the prover's check passes (`c_3 + c_6` is the claim: `pairPolynomial`'s sum over
  `V_2`), it writes eight coefficients and draws a narrow challenge `z`; the tables are the folds at the pair point and
  the new claim `P.T` there; the verifier's `pairRound` reads the eight and draws `z`, and its step (`pairStepE`)
  rebuilds the same polynomial and claim;
* **the last round** (`last_step`, `vars` odd): two coefficients, a narrow challenge, the same on both sides.

`pairs_sync` and `last_sync` chain them over the rounds.
-/

@[expose] public section

namespace Pi1.Complete

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 UniSound UniStatement Finset Pi1.Sound.Code

/-! ## The pair polynomial's sum over `V_2` -/

/-- A list of nine is `pairCoeffs` of its `c_3 + c_6` and the eight others. -/
theorem pairCoeffs_of_nine (c : List E) (hc : c.length = 9) :
    pairCoeffs (c.getD 3 0 + c.getD 6 0) (c.take 3 ++ c.drop 4) = c := by
  rcases c with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | ⟨c6, _ | ⟨c7, _ | ⟨c8, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp only [List.length_cons, List.length_nil] at hc
  all_goals try omega
  simp only [pairCoeffs, List.take, List.drop, List.cons_append, List.nil_append, List.getD_cons_zero,
    List.getD_cons_succ, List.cons.injEq, and_true, true_and]
  linear_combination c6 * two_eq_zero_E

theorem length_pairPolynomial (g : Array E) : (Spec.Pi1.Prover.pairPolynomial g).length = 9 := by
  simp [Spec.Pi1.Prover.pairPolynomial]

/-- **A pair round's check passes on honest tables**: `c_3 + c_6` of its polynomial is `P.T` at the point. -/
theorem pairCheck {P : ProdSum} {r : List E} {t : Spec.Pi1.Prover.BatchTables} (h : TabsAt P r t)
    (hr : r.length + 2 ≤ P.vars) (scales : List E) (hs : ∀ k < P.n, scales.getD k 0 = P.coef k) :
    (Spec.Pi1.Prover.pairPolynomial (roundG scales t)).getD 3 0 +
      (Spec.Pi1.Prover.pairPolynomial (roundG scales t)).getD 6 0 = P.T r := by
  set c := Spec.Pi1.Prover.pairPolynomial (roundG scales t)
  have hb := UniSound.cantorBeta1_spec
  have hsum := pairSum hb (c.getD 3 0 + c.getD 6 0) (c.take 3 ++ c.drop 4)
  rw [pairCoeffs_of_nine c (length_pairPolynomial _)] at hsum
  rw [← hsum, P.T_eq_pair _ hb r hr]
  congr 1
  refine List.map_congr_left fun x _ ↦ ?_
  rw [ProdSum.eval_pairH, ← pairPolynomial_roundG h hr scales hs x]
  rfl

/-! ## A pair round, run -/

theorem pairCheck_bne {P : ProdSum} {r : List E} {t : Spec.Pi1.Prover.BatchTables} (h : TabsAt P r t)
    (hr : r.length + 2 ≤ P.vars) (scales : List E) (hs : ∀ k < P.n, scales.getD k 0 = P.coef k) :
    ((Spec.Pi1.Prover.pairPolynomial (roundG scales t)).getD 3 0 +
      (Spec.Pi1.Prover.pairPolynomial (roundG scales t)).getD 6 0 != P.T r) = false := by
  rw [pairCheck h hr scales hs]; simp

/-- **A pair round of the prover, run**: on honest tables its check passes; it writes the polynomial but `c_3`, draws
a narrow `z`, binds the pair point, and goes on from `G(z)`. -/
theorem pair_run (g : KeccakState → KeccakState) {P : ProdSum} {r : List E} {t : Spec.Pi1.Prover.BatchTables}
    (h : TabsAt P r t) (hr : r.length + 2 ≤ P.vars) (scales : List E) (hs : ∀ k < P.n, scales.getD k 0 = P.coef k)
    (fuel : ℕ) (c : KeccakChannel) :
    (Spec.Pi1.Prover.batchRounds (permOf g) scales P.vars (fuel + 1) (t, r, P.T r)).run c =
      let cs := Spec.Pi1.Prover.pairPolynomial (roundG scales t)
      let c1 := c.write (scalarsBytes (cs.take 3 ++ cs.drop 4))
      let s := Id.run (c1.sampleWith (permOf g))
      let u := Spec.Pi1.Prover.pairPointE (narrow s.1)
      (Spec.Pi1.Prover.batchRounds (permOf g) scales P.vars fuel
        ((t.fold u.1 r.length).fold u.2 (r.length + 1), r ++ [u.1, u.2],
          Spec.Pi1.Prover.polyEvalE cs (narrow s.1))).run s.2 := by
  simp only [Spec.Pi1.Prover.batchRounds, hr, ↓reduceIte, ← roundG.eq_1]
  rw [pairCheck_bne h hr scales hs]
  simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, sendAll_run, pure_bind, sampleNarrowW_run]

theorem length_msg (g : Array E) :
    ((Spec.Pi1.Prover.pairPolynomial g).take 3 ++ (Spec.Pi1.Prover.pairPolynomial g).drop 4).length = 8 := by
  simp [length_pairPolynomial]

/-- **After a pair round** the tables are the folds at the pair point, the claim `P.T` there. -/
theorem pair_next {P : ProdSum} {r : List E} {t : Spec.Pi1.Prover.BatchTables} (h : TabsAt P r t)
    (hr : r.length + 2 ≤ P.vars) (scales : List E) (hs : ∀ k < P.n, scales.getD k 0 = P.coef k) (z : E) :
    TabsAt P (r ++ [(Spec.Pi1.Prover.pairPointE z).1, (Spec.Pi1.Prover.pairPointE z).2])
        ((t.fold (Spec.Pi1.Prover.pairPointE z).1 r.length).fold (Spec.Pi1.Prover.pairPointE z).2 (r.length + 1)) ∧
      Spec.Pi1.Prover.polyEvalE (Spec.Pi1.Prover.pairPolynomial (roundG scales t)) z =
        P.T (r ++ [(Spec.Pi1.Prover.pairPointE z).1, (Spec.Pi1.Prover.pairPointE z).2]) := by
  constructor
  · have h1 := h.fold (by omega) (Spec.Pi1.Prover.pairPointE z).1
    have h2 := h1.fold (by simp; omega) (Spec.Pi1.Prover.pairPointE z).2
    simpa [List.append_assoc] using h2
  · rw [pairPolynomial_roundG h hr scales hs z]
    simp only [UniSound.pairPoint, Spec.Pi1.Prover.pairPointE, Ids.cantorBeta1_eq]

/-- **The verifier's pair round** reads the prover's eight coefficients and draws its `z`. -/
theorem runC_pairRound (g : KeccakState → KeccakState) {c : KeccakChannel} (h : Written c) (msg : List E)
    (hm : msg.length = 8) (rest : Bytes) (Z : Array E) :
    runC (pairRound (m := Id)) (permOf g) (R c (scalarsBytes msg ++ rest) Z) =
      pure (.ok (msg, narrow (Id.run ((c.write (scalarsBytes msg)).sampleWith (permOf g))).1),
        R (Id.run ((c.write (scalarsBytes msg)).sampleWith (permOf g))).2 rest Z) := by
  unfold pairRound
  rw [runC_bind, ← hm, runC_nextScalars_R g h msg rest Z]
  simp only [pure_bind]
  rw [runC_bind, runC_sampleNarrow_R g (h.write _) rest Z]
  simp only [pure_bind, runC_pure]

/-- **The verifier's pair step** on the prover's round rebuilds its polynomial and claim. -/
theorem pairStepE_honest {P : ProdSum} {r : List E} {t : Spec.Pi1.Prover.BatchTables} (h : TabsAt P r t)
    (hr : r.length + 2 ≤ P.vars) (scales : List E) (hs : ∀ k < P.n, scales.getD k 0 = P.coef k) (pt ch : Array E)
    (z : E) :
    pairStepE (pt, ch, P.T r) ((Spec.Pi1.Prover.pairPolynomial (roundG scales t)).take 3 ++
        (Spec.Pi1.Prover.pairPolynomial (roundG scales t)).drop 4, z) =
      ((pt.push (Spec.Pi1.Prover.pairPointE z).1).push (Spec.Pi1.Prover.pairPointE z).2, ch.push z,
        Spec.Pi1.Prover.polyEvalE (Spec.Pi1.Prover.pairPolynomial (roundG scales t)) z) := by
  unfold pairStepE
  dsimp only
  rw [Ids.pairRoundPolyE_eq _ _ (length_msg _), ← pairCheck h hr scales hs,
    pairCoeffs_of_nine _ (length_pairPolynomial _), Ids.polyEvalE_eq]
  rfl

/-! ## The pair rounds -/

theorem mapM_range_succ {β : Type} (p : ChannelM Id β) (n : ℕ) :
    (List.range (n + 1)).mapM (fun _ ↦ p) = (do
      let a ← p
      let as ← (List.range n).mapM fun _ ↦ p
      pure (a :: as)) := by
  rw [List.range_succ_eq_map, List.mapM_cons, List.mapM_map]
  rfl

/-- The bytes of the pair rounds' messages. -/
def recsBytes (recs : List (List E × E)) : Bytes := recs.flatMap fun x ↦ scalarsBytes x.1

/-- **The pair rounds**, prover and verifier: `n` pair rounds from honest tables at `r` keep them honest at
`r ++ more`; the prover's run is its run from the state after them; the verifier's `n` `pairRound`s read them, and
its fold of `pairStepE` arrives at the prover's point and claim. -/
theorem pairs_sync (g : KeccakState → KeccakState) {P : ProdSum} (scales : List E)
    (hs : ∀ k < P.n, scales.getD k 0 = P.coef k) :
    ∀ (n fuel : ℕ) (t : Spec.Pi1.Prover.BatchTables) (r : List E) (c : KeccakChannel) (pt ch : Array E),
      Written c → TabsAt P r t → r.length + 2 * n ≤ P.vars →
      ∃ (recs : List (List E × E)) (t' : Spec.Pi1.Prover.BatchTables) (more : List E) (c' : KeccakChannel),
        recs.length = n ∧ more.length = 2 * n ∧
        (Spec.Pi1.Prover.batchRounds (permOf g) scales P.vars (n + fuel) (t, r, P.T r)).run c =
          (Spec.Pi1.Prover.batchRounds (permOf g) scales P.vars fuel (t', r ++ more, P.T (r ++ more))).run c' ∧
        Written c' ∧ TabsAt P (r ++ more) t' ∧
        (∀ (rest : Bytes) (Z : Array E), runC ((List.range n).mapM fun _ ↦ pairRound (m := Id)) (permOf g)
          (R c (recsBytes recs ++ rest) Z) = pure (.ok recs, R c' rest Z)) ∧
        recs.foldl pairStepE (pt, ch, P.T r) = (pt ++ more.toArray, ch ++ (recs.map (·.2)).toArray,
          P.T (r ++ more))
  | 0, fuel, t, r, c, pt, ch, hc, h, _ => by
    refine ⟨[], t, [], c, rfl, rfl, by simp, hc, by simpa using h, fun rest Z ↦ ?_, by simp⟩
    simp [recsBytes, runC_pure]
  | n + 1, fuel, t, r, c, pt, ch, hc, h, hn => by
    have hr : r.length + 2 ≤ P.vars := by omega
    set cs := Spec.Pi1.Prover.pairPolynomial (roundG scales t)
    set msg := cs.take 3 ++ cs.drop 4
    set c1 := c.write (scalarsBytes msg)
    set s := Id.run (c1.sampleWith (permOf g))
    set z := narrow s.1
    set u := Spec.Pi1.Prover.pairPointE z
    obtain ⟨hT, hclaim⟩ := pair_next h hr scales hs z
    have hc1 : Written s.2 := written_sample (hc.write _) g
    obtain ⟨recs, t', more, c', hl, hm, hrun, hc', hT', hread, hfold⟩ :=
      pairs_sync g scales hs n fuel _ _ s.2 ((pt.push u.1).push u.2) (ch.push z) hc1 hT (by simp; omega)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hrun hT' hfold
    refine ⟨(msg, z) :: recs, t', u.1 :: u.2 :: more, c', by simp [hl], by simp [hm]; omega, ?_, hc', hT',
      fun rest Z ↦ ?_, ?_⟩
    · rw [show n + 1 + fuel = (n + fuel) + 1 by omega, pair_run g h hr scales hs (n + fuel) c]
      dsimp only
      rw [hclaim]
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using hrun
    · rw [mapM_range_succ, runC_bind]
      simp only [recsBytes, List.flatMap_cons, List.append_assoc]
      rw [runC_pairRound g hc msg (length_msg _) _ Z]
      simp only [pure_bind]
      rw [runC_bind]
      have := hread rest Z
      simp only [recsBytes] at this
      rw [this]
      simp only [pure_bind, runC_pure]
      rfl
    · rw [List.foldl_cons, pairStepE_honest h hr scales hs, hclaim, hfold]
      simp [List.map_cons, u]

/-! ## The last round -/

/-- The last round's two coefficients (`batchRounds`' plain round). -/
def lastQ (scales : List E) (t : Spec.Pi1.Prover.BatchTables) : E × E :=
  (List.range t.stacks.size).foldl (fun (q0, q2) k ↦
    let w := t.weights.getD k #[]
    let s := t.stacks.getD k #[]
    let (a, b) := Nat.fold (w.size / 2) (fun i _ (a, b) ↦
      let (w0, w1, c0, c1) := (w.getD (2 * i) 0, w.getD (2 * i + 1) 0, s.getD (2 * i) 0, s.getD (2 * i + 1) 0)
      (a + w0 * c0, b + (w0 + w1) * (c0 + c1))) ((0 : E), (0 : E))
    (q0 + scales.getD k 0 * a, q2 + scales.getD k 0 * b)) ((0 : E), (0 : E))

theorem fold_pair_sum (n : ℕ) (f h : ℕ → E) :
    Nat.fold n (fun i _ (ab : E × E) ↦ (ab.1 + f i, ab.2 + h i)) ((0 : E), (0 : E)) =
      (∑ i ∈ range n, f i, ∑ i ∈ range n, h i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.fold_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]

theorem foldl_pair_sum (n : ℕ) (f h : ℕ → E) :
    (List.range n).foldl (fun (ab : E × E) k ↦ (ab.1 + f k, ab.2 + h k)) ((0 : E), (0 : E)) =
      (∑ k ∈ range n, f k, ∑ k ∈ range n, h k) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]

/-- **The last round's coefficients** as sums over the tables' pairs. -/
theorem lastQ_eq (scales : List E) (t : Spec.Pi1.Prover.BatchTables) :
    lastQ scales t =
      (∑ k ∈ range t.stacks.size, scales.getD k 0 * ∑ i ∈ range ((t.weights.getD k #[]).size / 2),
          (t.weights.getD k #[]).getD (2 * i) 0 * (t.stacks.getD k #[]).getD (2 * i) 0,
        ∑ k ∈ range t.stacks.size, scales.getD k 0 * ∑ i ∈ range ((t.weights.getD k #[]).size / 2),
          ((t.weights.getD k #[]).getD (2 * i) 0 + (t.weights.getD k #[]).getD (2 * i + 1) 0) *
            ((t.stacks.getD k #[]).getD (2 * i) 0 + (t.stacks.getD k #[]).getD (2 * i + 1) 0)) := by
  unfold lastQ
  simp only [fold_pair_sum]
  exact foldl_pair_sum _ _ _

/-- **The last round's polynomial** at `x` is `P.T` one variable later. -/
theorem last_eval {P : ProdSum} {r : List E} {t : Spec.Pi1.Prover.BatchTables} (h : TabsAt P r t)
    (hr : r.length < P.vars) (scales : List E) (hs : ∀ k < P.n, scales.getD k 0 = P.coef k) (x : E) :
    (lastQ scales t).1 + (P.T r + (lastQ scales t).2) * x + (lastQ scales t).2 * x * x = P.T (r ++ [x]) := by
  obtain ⟨m, hm⟩ : ∃ m, P.vars - r.length = m + 1 := ⟨P.vars - r.length - 1, by omega⟩
  have hm1 : P.vars - (r.length + 1) = m := by omega
  have hsz : ∀ k < P.n, (t.weights.getD k #[]).size / 2 = 2 ^ m := fun k hk ↦ by
    rw [h.sizeW k hk, hm, pow_succ]; simp
  have hp : 2 ^ (P.vars - r.length) = 2 * 2 ^ m := by rw [hm, pow_succ]; ring
  set a0 := fun k i ↦ foldAll (P.A k) r (2 * i)
  set a1 := fun k i ↦ foldAll (P.A k) r (2 * i + 1)
  set b0 := fun k i ↦ foldAll (P.B k) r (2 * i)
  set b1 := fun k i ↦ foldAll (P.B k) r (2 * i + 1)
  have hq : lastQ scales t = (∑ k ∈ range P.n, ∑ i ∈ range (2 ^ m), P.coef k * (a0 k i * b0 k i),
      ∑ k ∈ range P.n, ∑ i ∈ range (2 ^ m), P.coef k * ((a0 k i + a1 k i) * (b0 k i + b1 k i))) := by
    rw [lastQ_eq, h.ns]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> refine Finset.sum_congr rfl fun k hk ↦ ?_ <;>
      have hk' := Finset.mem_range.mp hk <;> rw [hs k hk', hsz k hk', Finset.mul_sum] <;>
      refine Finset.sum_congr rfl fun i hi ↦ ?_ <;> have hi' := Finset.mem_range.mp hi
    · rw [h.getW k hk' (2 * i) (by omega), h.getS k hk' (2 * i) (by omega)]
    · rw [h.getW k hk' (2 * i) (by omega), h.getW k hk' (2 * i + 1) (by omega),
        h.getS k hk' (2 * i) (by omega), h.getS k hk' (2 * i + 1) (by omega)]
  have hT : P.T r = ∑ k ∈ range P.n, ∑ i ∈ range (2 ^ m), P.coef k * (a0 k i * b0 k i + a1 k i * b1 k i) := by
    rw [P.T_eq r hr, P.eval_H, P.eval_H]
    unfold ProdSum.T
    simp only [List.length_append, List.length_singleton, foldAll_append, foldT, hm1, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [a0, a1, b0, b1]
    linear_combination P.coef k * (2 * foldAll (P.A k) r (2 * i) * foldAll (P.B k) r (2 * i) +
      foldAll (P.A k) r (2 * i) * foldAll (P.B k) r (2 * i + 1) +
      foldAll (P.A k) r (2 * i + 1) * foldAll (P.B k) r (2 * i)) * two_eq_zero_E
  have hTx : P.T (r ++ [x]) = ∑ k ∈ range P.n, ∑ i ∈ range (2 ^ m),
      P.coef k * ((a0 k i + x * (a0 k i + a1 k i)) * (b0 k i + x * (b0 k i + b1 k i))) := by
    unfold ProdSum.T
    simp only [List.length_append, List.length_singleton, foldAll_append, foldT, hm1, Finset.mul_sum]
    rfl
  rw [hq, hT, hTx]
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  linear_combination P.coef k * x * a1 k i * b1 k i * two_eq_zero_E

/-- **The prover's last round, run** (`vars` odd, one variable left). -/
theorem last_run (g : KeccakState → KeccakState) {P : ProdSum} {r : List E} {t : Spec.Pi1.Prover.BatchTables}
    (hr : r.length + 1 = P.vars) (scales : List E) (claim : E) (fuel : ℕ) (c : KeccakChannel) :
    (Spec.Pi1.Prover.batchRounds (permOf g) scales P.vars (fuel + 1) (t, r, claim)).run c =
      let q := lastQ scales t
      let c1 := c.write (scalarsBytes [q.1, q.2])
      let s := Id.run (c1.sampleWith (permOf g))
      (Spec.Pi1.Prover.batchRounds (permOf g) scales P.vars fuel
        (t.fold (narrow s.1) r.length, r ++ [narrow s.1],
          q.1 + (claim + q.2) * narrow s.1 + q.2 * narrow s.1 * narrow s.1)).run s.2 := by
  have h1 : ¬ r.length + 2 ≤ P.vars := by omega
  have h2 : r.length < P.vars := by omega
  simp only [Spec.Pi1.Prover.batchRounds, h1, h2, ↓reduceIte, ← lastQ.eq_1]
  simp only [StateT.run_bind, send_run, pure_bind, sampleNarrowW_run, write_write, scalarsBytes]
  rfl

/-- **The verifier's last round** reads the prover's two coefficients and draws its narrow challenge. -/
theorem runC_lastRound (g : KeccakState → KeccakState) {c : KeccakChannel} (h : Written c) (q0 q2 : E)
    (rest : Bytes) (Z : Array E) :
    runC (sumcheckRound (m := Id) 3 true) (permOf g) (R c (scalarsBytes [q0, q2] ++ rest) Z) =
      pure (.ok ([q0, q2], narrow (Id.run ((c.write (scalarsBytes [q0, q2])).sampleWith (permOf g))).1),
        R (Id.run ((c.write (scalarsBytes [q0, q2])).sampleWith (permOf g))).2 rest Z) := by
  unfold sumcheckRound
  rw [runC_bind, show 3 - 1 = [q0, q2].length from rfl, runC_nextScalars_R g h [q0, q2] rest Z]
  simp only [pure_bind, ↓reduceIte]
  rw [runC_bind, runC_sampleNarrow_R g (h.write _) rest Z]
  simp only [pure_bind, runC_pure]

/-- **The verifier's last fold** on the prover's last round is its claim. -/
theorem sumcheckFold_last (q0 q2 claim z : E) :
    sumcheckFold [none] [([q0, q2], z)] claim = ([z], q0 + (claim + q2) * z + q2 * z * z) := by
  simp only [sumcheckFold, List.zip_cons_cons, List.zip_nil_left, List.foldl_cons, List.foldl_nil, roundPolyE,
    Ids.polyEvalE_eq]
  simp [UniStatement.polyEval, UniStatement.esum]
  ring

end Pi1.Complete

end

/-- info: 'Pi1.Complete.pairCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.pairCheck
