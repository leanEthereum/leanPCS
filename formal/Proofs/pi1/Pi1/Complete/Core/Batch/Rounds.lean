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

end Pi1.Complete

end

/-- info: 'Pi1.Complete.pairCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.pairCheck
