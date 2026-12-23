-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `PostLam`): the opening after `λ` (`SimCoins.lean`'s `tailAfter`) as a program with tracked
-- queries, after `PlainZkTable`'s `coinPrefixC1` (`CoinsAltDrop2.lean`). The opening is leanerVM `mumbai`'s
-- (6175f1a0, MIT OR Apache-2.0).
import ZK5End.SimCoins
import PlainZkTable.CoinsAltDrop4

/-!
# The opening after `λ` with tracked queries (`tailAfterC`)

`tailAfter F t c claim q` (`SimCoins.lean`) runs the opening from the sponge `q.2.2` left by `λ`: two reads, the six
lane rounds, level 1's tree, its root's halves, level 1's samples, three reads, the proof of work, the query
squeezes. **`tailAfterC`** is the same as a `CProg` (`PlainZkTable`'s pieces: `readsC`, `laneRoundsC`, `step1`,
`postC`): the lane challenges and the query squeezes are coin queries, the other sponge calls tracked non-coin
queries, level 1's tree one black-box step.

* **`interpR_tailAfterC`**: run for real, it is `tailAfter` over the lazily sampled permutation.
-/

open OracleComp OracleSpec Common
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover PcsQuotient WhirView
open PcsQuotient.EndToEnd Zk5FS.OpeningAlt V5zCore.PlainZkTable V5zCore.PlainZkTable.CoinsAlt
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

variable {A : Type}

/-- The script after `λ`: the opening's script, `λ` given to it. -/
def tailS0 (n : ℕ) (t : Array K) (c : Commitment) (claim : Claim) (q : List E × E × Sponge) :
    Option (Script Unit) :=
  Script.afterSample q.2.1 (some (pcsOpeningScript n t q.1 c claim))

/-- **The opening after `λ`, with tracked queries**: two reads, the six lane rounds, level 1's tree (one step),
then `postC` (level 1's root, its samples, three reads, the proof of work, the query squeezes). -/
def tailAfterC (n : ℕ) (t : Array K) (c : Commitment) (claim : Claim) (q : List E × E × Sponge) :
    CProg A (List E × Coins.CoinTail) :=
  (readsC 2 q.2.2 (tailS0 n t c claim q)).bind fun r2 ↦
  (laneRoundsC 6 r2.1 r2.2).bind fun r3 ↦
  .step (step1 n (Script.wordOf r3.2.2)) fun r ↦
  postC n (q.1, (q.2.1, q.2.2, tailS0 n t c claim q), r3, r.1) r.2

/-- **`tailAfterC` run for real is `tailAfter`** over the lazily sampled permutation. -/
theorem interpR_tailAfterC (t : Array K) (c : Commitment) (claim : Claim) (q : List E × E × Sponge)
    (hn : 7 ≤ claim.point.length) :
    interpR (tailAfterC (A := A) claim.point.length t c claim q).erase =
      (fun x ↦ (q.1, (⟨q.2.1, x.1, x.2⟩ : Coins.CoinTail))) <$> tailAfter edgePerm t c claim q := by
  obtain ⟨j, hj⟩ : ∃ j, claim.point.length = j + 7 := ⟨claim.point.length - 7, by omega⟩
  unfold tailAfterC tailAfter postC tailC step1
  simp only [hj, show j + 7 - 6 = j + 1 by omega, show j + 7 - 7 = j by omega]
  simp only [Coins.buildTreeM_split, keccak_top, bind_map_left, LawfulMonad.bind_assoc, LawfulMonad.pure_bind,
    map_bind]
  simp only [interpR_step, interpR_bind, interpR_absorbC, interpR_readsC, interpR_laneRoundsC, interpR_samplesC,
    LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  repeat refine bind_congr fun _ ↦ ?_
  rw [interpR_tail]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | nonce
  · simp
  · simp

/-! ### On a stream -/

theorem countC_tailAfterC (n : ℕ) (t : Array K) (c : Commitment) (claim : Claim) (q : List E × E × Sponge) :
    CProg.CountC (tailAfterC (A := A) n t c claim q) (6 + q0 n) := by
  unfold tailAfterC
  refine CountC.bind' (a := 0) (countC_readsC 2 _ _ 0) (b := 6 + q0 n) (fun r2 ↦ ?_) (by omega)
  refine CountC.bind' (a := 6) (countC_laneRoundsC 6 _ _) (b := q0 n) (fun r3 ↦ ?_) (by omega)
  intro r
  unfold postC
  exact countC_absorbC _ _ _ _ _ fun sp ↦ countC_absorbC _ _ _ _ _ fun sp ↦ countC_tailC _ _ _ _ _ _

/-- **`tailAfterC` on a stream**: the lane challenges are the first six states' challenges, the query positions the
chunks of the next ones, unless every proof-of-work trial fails. -/
theorem bnd_tailAfterC (n : ℕ) (hn : 7 ≤ n) (per : ℕ) (hp : 192 / (n - 5) = per) (hper : 0 < per) (t : Array K)
    (c : Commitment) (claim : Claim) (q : List E × E × Sponge) (ys : List KeccakState) :
    Bnd (tailAfterC (A := A) n t c claim q) ys (fun r ↦ r.1 = q.1 ∧ r.2.lam = q.2.1 ∧
      r.2.α = (List.range 6).map (fun i ↦ challengeOf (ys.getD i default)) ∧ ∃ qs, r.2.qs = some qs ∧
      ∀ j < q0 n, qs.getD j 0 = chunk (n - 5) (j % per) (eToNat (challengeOf (ys.getD (6 + j / per) default))))
      δfail := by
  unfold tailAfterC
  refine bnd_bind0 (exactC_readsC 2 _ _) sup_true fun r2 _ ↦ ?_
  refine bnd_bind (exactC_laneRoundsC 6 _ _) (sup_laneRoundsC 6 _ _ _) fun r3 hr3 ↦ ?_
  refine bnd_step fun _ ↦ ?_
  unfold postC
  refine bnd_absorbC fun sp ↦ bnd_absorbC fun sp ↦ ?_
  refine bnd_imp (bnd_tailC n hn per hp hper _ _ _ _ _ _) fun r hr ↦ ?_
  obtain ⟨h1, h2, h3, qs, h4, h5⟩ := hr
  refine ⟨h1, h2, h3.trans hr3, qs, h4, fun j hj ↦ ?_⟩
  rw [h5 j hj, getD_drop']

/-! ### The ideal run's coins after `λ` -/

/-- **The lane challenges and query positions read off a stream** (the stream after `λ`). -/
def afterOf (n nq : ℕ) (ys : List KeccakState) : AfterLam n nq :=
  (fun i ↦ challengeOf (ys.getD i default),
    fun j ↦ ⟨chunk (n - 5) (j % (192 / (n - 5))) (eToNat (challengeOf (ys.getD (6 + j / (192 / (n - 5))) default))) %
      2 ^ (n - 5), Nat.mod_lt _ (by positivity)⟩)

/-- Dropping the first `m` of `m + k` uniform states leaves `k` uniform states. -/
theorem prEvent_iidS_drop (P : List KeccakState → Prop) (k : ℕ) :
    ∀ m : ℕ, Pr{let ys ← iidS (m + k)}[P (ys.drop m)] = Pr{let ys ← iidS k}[P ys]
  | 0 => by simp
  | m + 1 => by
    rw [show m + 1 + k = (m + k) + 1 by omega, iidS_succ, prEvent_bind_eq_tsum]
    have h : ∀ y : KeccakState, Pr{let ys ← (do let ys ← iidS (m + k); pure (y :: ys))}[P (ys.drop (m + 1))] =
        Pr{let ys ← iidS (m + k)}[P (ys.drop m)] := fun y ↦ by
      rw [bind_pure_comp, prEvent_map]
      rfl
    simp only [h, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
    exact prEvent_iidS_drop P k m

open Classical in
/-- **The share of a set of coins after `λ`, on a uniform stream**. -/
theorem prEvent_afterOf (n nq : ℕ) (hper : 0 < 192 / (n - 5)) (hnq : nq ≤ q0 n) (Ba : AfterLam n nq → Prop) :
    Pr{let ys ← iidS (6 + q0 n)}[Ba (afterOf n nq ys)] =
      ((Finset.univ.filter Ba).card : ℝ≥0∞) / Fintype.card (AfterLam n nq) := by
  set B : V5zCore.OpenCoins n 1 nq → Prop := fun co ↦ Ba (co.α, co.Q) with hB
  have h1 := prEvent_coinsOfStream n nq (n - 5) (q0 n) le_rfl hper (le_trans hnq (Nat.le_mul_of_pos_right _ hper)) B
  have h2 : ∀ ys : List KeccakState, B (coinsOfStream n nq (n - 5) ys) = Ba (afterOf n nq (ys.drop (n + 1))) := by
    intro ys
    have e1 : ∀ j, n + 1 + (6 + j) = n + 7 + j := fun j ↦ by omega
    simp only [hB, coinsOfStream, afterOf, getD_drop', e1]
  simp only [h2] at h1
  rw [show n + 7 + q0 n = (n + 1) + (6 + q0 n) by omega,
    prEvent_iidS_drop (fun ys ↦ Ba (afterOf n nq ys)) (6 + q0 n) (n + 1)] at h1
  rw [h1]
  have hc : (Finset.univ.filter B).card = (Fintype.card (Fin 1 → Fin n → E) * Fintype.card E) *
      (Finset.univ.filter Ba).card := by
    rw [← sum_card_slice_nat B]
    simp only [hB, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    ring
  rw [hc, card_openCoins_split, Nat.cast_mul, Nat.cast_mul, ENNReal.mul_div_mul_left _ _ (card_zl_ne_zero n)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _))]

open Classical in
/-- **The ideal run's coins after `λ` have their share**: from any state, `tailAfterC` run ideally gives coins (at
any out-of-domain point `zz`, `λ` the sponge's) in `Bc` with probability at most the share of the coins after `λ`
completing `(zz, λ)` into `Bc`, plus `δfail`. -/
theorem ideal_tailAfterC (n nq : ℕ) (hn : 7 ≤ n) (hper : 0 < 192 / (n - 5)) (hnq : nq ≤ q0 n) (t : Array K)
    (c : Commitment) (claim : Claim) (q : List E × E × Sponge) (s : Edges × A) (zz : List E)
    (Bc : V5zCore.OpenCoins n 1 nq → Prop) :
    Pr{let r ← (interpI (tailAfterC (A := A) n t c claim q).erase).run s}[Bc (Coins.mkCoins n nq zz r.1.2)] ≤
      shareAfter Bc (fun _ i ↦ zz.getD i 0) q.2.1 + δfail := by
  set Ba : AfterLam n nq → Prop := fun a ↦ Bc ⟨fun _ i ↦ zz.getD i 0, q.2.1, a.1, a.2⟩ with hBa
  rw [(streamC _ _ (countC_tailAfterC n t c claim q) s).prEvent_eq, prEvent_bind_eq_tsum]
  calc _ ≤ ∑' ys, Pr{let z ← iidS (6 + q0 n)}[z = ys] *
          ((if Ba (afterOf n nq ys) then 1 else 0) + δfail) := by
        refine ENNReal.tsum_le_tsum fun ys ↦ ?_
        gcongr
        have hb := bnd_tailAfterC (A := A) n hn _ rfl hper t c claim q ys s
        refine (prEvent_mono _ _ (fun r ↦ Ba (afterOf n nq ys) ∨ ¬ (r.1.1 = q.1 ∧ r.1.2.lam = q.2.1 ∧
          r.1.2.α = (List.range 6).map (fun i ↦ challengeOf (ys.getD i default)) ∧ ∃ qs, r.1.2.qs = some qs ∧
          ∀ j < q0 n, qs.getD j 0 = chunk (n - 5) (j % (192 / (n - 5)))
            (eToNat (challengeOf (ys.getD (6 + j / (192 / (n - 5))) default))))) fun r hr ↦ ?_).trans
          ((prEvent_or_le _ _ _).trans (add_le_add ?_ hb))
        · by_cases h : r.1.1 = q.1 ∧ r.1.2.lam = q.2.1 ∧
            r.1.2.α = (List.range 6).map (fun i ↦ challengeOf (ys.getD i default)) ∧ ∃ qs, r.1.2.qs = some qs ∧
            ∀ j < q0 n, qs.getD j 0 = chunk (n - 5) (j % (192 / (n - 5)))
              (eToNat (challengeOf (ys.getD (6 + j / (192 / (n - 5))) default)))
          · left
            obtain ⟨-, hl, hα, qs, hq, hqs⟩ := h
            have he : Coins.mkCoins n nq zz r.1.2 = ⟨fun _ i ↦ zz.getD i 0, q.2.1, (afterOf n nq ys).1,
                (afterOf n nq ys).2⟩ := by
              simp only [Coins.mkCoins, afterOf, hl, hα, hq, Option.getD_some, V5zCore.OpenCoins.mk.injEq,
                true_and]
              refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩
              · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
                rfl
              · ext
                simp only
                rw [hqs j.val (lt_of_lt_of_le j.isLt hnq)]
            rw [he] at hr
            exact hr
          · exact Or.inr h
        · split_ifs with hB
          · exact prEvent_le_one _
          · exact le_of_eq ((prEvent_eq_zero_iff _ _).2 fun _ _ h ↦ hB h)
    _ = Pr{let ys ← iidS (6 + q0 n)}[Ba (afterOf n nq ys)] + δfail := by
        rw [tsum_add_const, tsum_ind]
    _ = _ := by
        rw [prEvent_afterOf n nq hper hnq Ba]
        rfl

/-! ### The cost after `λ` -/

open E2ECompleteness.Pcs.Cost (OWordsLE oWordsLE_afterSend oWordsLE_afterSample) in
/-- The script after `λ` and two reads has rows of at most `48` words. -/
theorem oWordsLE_tail (n : ℕ) (t : Array K) (c : Commitment) (claim : Claim) (q : List E × E × Sponge) :
    OWordsLE 48 (readsOut 2 q.2.2 (tailS0 n t c claim q)).2 :=
  oWordsLE_afterSend (oWordsLE_afterSend (oWordsLE_afterSample _ (wordsLE48_pcsOpeningScript _ _ _ _ _)))

/-- What the reads after `λ` hand on, as `pfxC`'s output. -/
def tailPfx (n : ℕ) (t : Array K) (c : Commitment) (claim : Claim) (q : List E × E × Sponge) : PfxOut :=
  (q.1, (q.2.1, q.2.2, tailS0 n t c claim q), readsOut 2 q.2.2 (tailS0 n t c claim q))

/-- **`tailAfterC` in `coinPrefixC1`'s shape**: the six lane rounds after a pure prefix, level 1's tree, `postC`. -/
theorem tailAfterC_eq (n : ℕ) (t : Array K) (c : Commitment) (claim : Claim) (q : List E × E × Sponge)
    (hq : q.2.2.pending = []) :
    tailAfterC (A := A) n t c claim q =
      ((CProg.ret (tailPfx n t c claim q)).bind fun a ↦ (laneRoundsC 6 a.2.2.1 a.2.2.2).bind fun r3 ↦
        CProg.ret (a.1, a.2.1, r3)).bind fun m ↦ CProg.step (step1 n (Script.wordOf m.2.2.2.2)) fun r ↦
          postC n (m.1, m.2.1, m.2.2, r.1) r.2 := by
  unfold tailAfterC
  rw [readsC_bind_pure _ 2 _ _ (by rw [hq]; decide)]
  simp only [CProg.bind, cbind_assoc]
  rfl

/-- The cost after the first lane challenge. -/
def εaft (n Lb : ℕ) : ℝ≥0∞ := 5 * δq Lb + (((6 + K1 n : ℕ) : ℝ≥0∞) * δI Lb + (Lb * nInv + εrest n Lb))

/-- The first lane challenge's input: the sponge after `λ` with `c₀`, `c₂` waiting. -/
def x0 (n : ℕ) (t : Array K) (c : Commitment) (claim : Claim) (q : List E × E × Sponge) : KeccakState :=
  duplexInput (readsOut 2 q.2.2 (tailS0 n t c claim q)).1

open Classical E2ECompleteness.Pcs.Cost in
/-- **The cost of `tailAfterC`**: the first lane challenge's local cost, then `εaft`: the five later lane
challenges chained, level 1's tree missing the last lane answer's capacity, the tail. -/
theorem badB_tailAfterC (n Lb : ℕ) (hn : 7 ≤ n) (hn28 : n ≤ 28) (hN : 2 * Lb ≤ Fintype.card KeccakState)
    (t : Array K) (c : Commitment) (claim : Claim) (q : List E × E × Sponge) (hq : q.2.2.pending = [])
    (hq0 : q0 n ≤ 256) (s : Edges × A) (hs : s.1.length + 2 ^ 26 ≤ Lb) :
    badB (tailAfterC (A := A) n t c claim q).erase s ≤ εq s (x0 n t c claim q) + εaft n Lb := by
  have hK1 : K1 n ≤ 2 ^ 24 + 1 := by
    unfold K1
    have : 2 ^ (n - 7 + 1) ≤ 2 ^ 22 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hnf : nonceFuel = 2 ^ 25 := rfl
  set a := tailPfx n t c claim q with ha
  have hw0 : OWordsLE 48 a.2.2.2 := oWordsLE_tail n t c claim q
  rw [tailAfterC_eq n t c claim q hq, CProg.erase_bind, Zk5FS.OpeningAlt.badB_bind]
  unfold εaft
  rw [← add_assoc]
  refine add_le_add ?_ ?_
  · -- the six lane rounds
    show badB ((laneRoundsC (A := A) 6 a.2.2.1 a.2.2.2).bind fun r3 ↦ CProg.ret (a.1, a.2.1, r3)).erase s ≤ _
    rw [laneRoundsC_succ_bind, badB_q]
    refine add_le_add le_rfl ?_
    have h := badB_laneRounds (A := A) Lb 0 5
      (fun st ↦ (readsOut 2 ⟨st, []⟩ (Script.afterSample (challengeOf st) a.2.2.2)).1.pending)
      (fun st ↦ (readsOut 2 ⟨st, []⟩ (Script.afterSample (challengeOf st) a.2.2.2)).2)
      (fun st r ↦ CProg.ret (a.1, a.2.1, (challengeOf st :: r.1, r.2.1, r.2.2))) (duplexInput a.2.2.1) s
      (by omega) (fun _ _ _ ↦ by simp [CProg.erase, badB])
    rw [add_zero] at h
    refine le_of_eq_of_le ?_ h
    refine tsum_congr fun st ↦ ?_
    congr 3
  · -- the hit and the tail
    have hP6 : HI ((CProg.ret (A := A) a).bind fun a ↦ (laneRoundsC (A := A) 6 a.2.2.1 a.2.2.2).bind fun r3 ↦
        CProg.ret (a.1, a.2.1, r3)) (0 + (6 + 0)) fun m : Mid0Out ↦
          m.2.2.2.1.pending.length = 2 ∧ OWordsLE 48 m.2.2.2.2 :=
      hI_bind (hI_ret (Q := fun a : PfxOut ↦ OWordsLE 48 a.2.2.2) hw0) fun a ha ↦
        hI_bind (hI_laneRoundsC (OWordsLE 48) (fun _ h ↦ oWordsLE_afterSend h) (fun c _ h ↦ oWordsLE_afterSample c h)
          5 a.2.2.1 a.2.2.2 ha) fun r3 hr3 ↦
            hI_ret (Q := fun m : Mid0Out ↦ m.2.2.2.1.pending.length = 2 ∧ OWordsLE 48 m.2.2.2.2) hr3
    calc ∑' m, Pr{let y ← (interpI ((CProg.ret (A := A) a).bind fun a ↦
            (laneRoundsC (A := A) 6 a.2.2.1 a.2.2.2).bind fun r3 ↦ CProg.ret (a.1, a.2.1, r3)).erase).run s}[y = m] *
          badB (CProg.step (step1 n (Script.wordOf m.1.2.2.2.2)) fun r ↦
            postC (A := A) n (m.1.1, m.1.2.1, m.1.2.2, r.1) r.2).erase m.2
        ≤ ∑' m, Pr{let y ← (interpI ((CProg.ret (A := A) a).bind fun a ↦
            (laneRoundsC (A := A) 6 a.2.2.1 a.2.2.2).bind fun r3 ↦ CProg.ret (a.1, a.2.1, r3)).erase).run s}[y = m] *
            (∑' r, Pr{let y ← (step1 n (Script.wordOf m.1.2.2.2.2)).run m.2}[y = r] *
              (if ∃ e ∈ r.2.1, CapEq 16 m.1.2.2.2.1.state e.1 then 1 else 0) + (Lb * nInv + εrest n Lb)) := by
          refine tsum_le_of_support _ _ _ fun m hm ↦ ?_
          obtain ⟨hlm, hpend, hw48⟩ := hP6 s m hm
          have hw : ∀ i, (Script.wordOf m.1.2.2.2.2 i).length ≤ 48 := fun i ↦
            E2ECompleteness.Pcs.Cost.length_wordOf_le hw48 i
          simp only [CProg.erase, badB]
          rw [← tsum_add_const]
          refine tsum_le_of_support _ _ _ fun r hr ↦ ?_
          have hadd := (nci_step1 (A := A) (B := []) (N := Lb) hN n _ hw).1 m.2 r hr
          refine badB_postC_pt n Lb hn m.1 hpend r.1 r.2 ?_
          unfold K1 at hadd hK1
          omega
      _ ≤ _ := by
          rw [tsum_add_le, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
          exact add_le_add (hit_le_of_pfx n Lb hN (CProg.ret a) 0 (hI_ret hw0) s (by omega)) le_rfl

end

end V5z.StepWT
