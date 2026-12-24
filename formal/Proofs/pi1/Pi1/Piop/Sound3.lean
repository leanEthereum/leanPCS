-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from
-- b928045d:formal/legacy/UniKeccakSound/UniKeccakSound/PiopSoundK3.lean: generic in the statement and round `0`'s relation.
module

public import Pi1.Piop.Model3
public import Pi1.Rounds.PiopSound
public import Pi1.Rounds.Prob

@[expose] public section

/-!
# π1-rec3's rounds on the Keccak verifier are round-by-round sound

**`uniPiopK3 F3 I BR`**: `uniPreK3`, `uniPostK3`, `uniErrK3` form a `RbrPiop` on `rec3Rounds`; `pre_post` from
`main_of_polys` and Flock's `finish` (its zeros and its ring claim). π1-rec4's PIOP uses its rounds' lemmas.
-/

namespace Pi1.Piop

open LeanVM.Parameters UniStatement UniSound UniKeccakSound Finset
open scoped ENNReal

variable {St : Type} {F : KeccakVm.KeccakFlockSpec} {rel : St → Stk → Prop} {κ : ℕ} (F3 : KFlockRbr F κ) {np : ℕ}
  (I : UniIdsK3 F rel F3 np) (BR : PairBatch np)

theorem uniPreK3_ne (s : St) (p : Op Stk) (m : Option Stk × List E) (h0 : p.length ≠ 0)
    (h1 : p.length ≠ F3.prog.rounds.length + 1) : uniPreK3 F3 I BR s p m = uniSK3 F3 I BR s p := by
  unfold uniPreK3
  rw [ite_eq_right h0, ite_eq_right h1]

/-- **Flock's round `j − 1`**: Flock's `step`. -/
theorem uniSoundK3_flock (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ F3.prog.rounds.length) (s : St) (p : Op Stk)
    (hp : p.length = j) (m : Option Stk × List E) :
    Pr{let c ← Compose.draws E ((F3.prog.rounds[j - 1]'(by omega)).ns + 1)}[
      ¬ uniPreK3 F3 I BR s p m ∧ uniPostK3 F3 I BR s p m c] ≤ F3.err (j - 1) := by
  rw [uniPreK3_ne F3 I BR s p m (by omega) (by omega)]
  have hlt : 0 < p.length := by omega
  rcases h0 : (rd p 0).1.1 with _ | c1
  · refine prEvent_le_of_forall_not _ _ _ fun c ⟨_, hpost⟩ => ?_
    obtain ⟨c1, hc1, -⟩ := hpost
    rw [rd_append_lt _ _ 0 hlt, h0] at hc1
    cases hc1
  have hfd : ∀ c : List E, fdOf F3.prog.rounds.length (p ++ [(m, c)]) =
      fdOf F3.prog.rounds.length p ++ [((none, m.2), c)] := fun c =>
    fdOf_append_le _ p _ (by omega) (by omega)
  by_cases hfit : DoneFits (F3.prog.rounds.take (j - 1)) (fdOf F3.prog.rounds.length p) ∧
      UMsg.Fits (F3.prog.rounds[j - 1]'(by omega)) (none, m.2)
  · have hb := F3.step (j - 1) (by omega) (I.qf c1) _ (none, m.2) hfit.1 hfit.2
    refine (prEvent_mono _ _ _ ?_).trans hb
    rintro c ⟨hn, hpost⟩
    obtain ⟨c1', hc1, hpost⟩ := hpost
    rw [rd_append_lt _ _ 0 hlt, h0] at hc1
    cases hc1
    rw [ite_eq_left (by simp; omega)] at hpost
    obtain ⟨hOK, -, hS⟩ := hpost
    rw [rd_append_lt _ _ 0 hlt] at hOK
    rw [hfd] at hS
    refine ⟨fun hS0 => hn ⟨c1, h0, ?_⟩, hS⟩
    rw [ite_eq_left (by omega), hp]
    exact ⟨hOK, hfit.1, hS0⟩
  · refine prEvent_le_of_forall_not _ _ _ fun c ⟨_, hpost⟩ => hfit ?_
    obtain ⟨c1', -, hpost⟩ := hpost
    rw [ite_eq_left (by simp; omega)] at hpost
    obtain ⟨-, hfits, -⟩ := hpost
    rw [hfd, List.length_append, List.length_singleton, hp, Nat.add_sub_cancel,
      show j = (j - 1) + 1 by omega] at hfits
    exact doneFits_take_succ _ (j - 1) (by omega) _ _ hfits

/-- **A round of the batching sumcheck**: a pair's `errPair`, the last plain round's `errLast`. -/
theorem uniSoundK3_batch (j : ℕ) (h1 : F3.prog.rounds.length + 3 ≤ j)
    (h2 : j ≤ F3.prog.rounds.length + 3 + np) (s : St) (p : Op Stk) (hp : p.length = j)
    (m : Option Stk × List E) :
    Pr{let c ← Compose.draws E 1}[¬ uniPreK3 F3 I BR s p m ∧ uniPostK3 F3 I BR s p m c] ≤
      if j < F3.prog.rounds.length + 3 + np then BR.errPair else BR.errLast := by
  rw [uniPreK3_ne F3 I BR s p m (by omega) (by omega)]
  have hlt : 0 < p.length := by omega
  have hlt1 : F3.prog.rounds.length + 1 < p.length := by omega
  have hlt2 : F3.prog.rounds.length + 2 < p.length := by omega
  have hfd : ∀ c : List E, fdOf F3.prog.rounds.length (p ++ [(m, c)]) =
      fdOf F3.prog.rounds.length p := fun c => fdOf_append_gt _ p _ (by omega)
  have hbr : ∀ c : List E, brOf F3.prog.rounds.length (p ++ [(m, c)]) =
      brOf F3.prog.rounds.length p ++ [(m.2, c)] := fun c => brOf_append _ _ _ (by omega)
  rcases h0 : (rd p 0).1.1 with _ | c1
  · refine prEvent_le_of_forall_not _ _ _ fun c ⟨_, hpost⟩ => ?_
    obtain ⟨c1, hc1, -⟩ := hpost
    rw [rd_append_lt _ _ 0 hlt, h0] at hc1
    cases hc1
  rcases hc2' : (rd p (F3.prog.rounds.length + 1)).1.1 with _ | c2
  · refine prEvent_le_of_forall_not _ _ _ fun c ⟨_, hpost⟩ => ?_
    obtain ⟨c1', -, hpost⟩ := hpost
    rw [ite_eq_right (by simp; omega)] at hpost
    obtain ⟨c2', hc2, -⟩ := hpost
    rw [rd_append_lt _ _ _ hlt1, hc2'] at hc2
    cases hc2
  by_cases hzb : (I.zb (fdOf F3.prog.rounds.length p)).eval
      ((rd p (F3.prog.rounds.length + 1)).2.headD 0) = 0
  · refine prEvent_le_of_forall_not _ _ _ fun c ⟨hn, hpost⟩ => hn ?_
    obtain ⟨c1', hc1, hpost⟩ := hpost
    rw [rd_append_lt _ _ 0 hlt, h0] at hc1
    cases hc1
    rw [ite_eq_right (by simp; omega)] at hpost
    obtain ⟨c2', hc2, hDone, hPend, -⟩ := hpost
    rw [rd_append_lt _ _ _ hlt1, hc2'] at hc2
    cases hc2
    refine ⟨c1, h0, ?_⟩
    rw [ite_eq_right (by omega)]
    exact ⟨c2, hc2', by rwa [hfd] at hDone, by rwa [hfd] at hPend, Or.inl hzb⟩
  set P := I.prod s c1 (rd p 0).2 (fdOf F3.prog.rounds.length p) c2
    ((rd p (F3.prog.rounds.length + 1)).2.headD 0) (rd p (F3.prog.rounds.length + 2)).1.2
    ((rd p (F3.prog.rounds.length + 2)).2.headD 0)
    ((rd p (F3.prog.rounds.length + 2)).2.getD 1 0) with hP
  set tg := I.target s c1 (rd p 0).2 (fdOf F3.prog.rounds.length p) c2
    ((rd p (F3.prog.rounds.length + 1)).2.headD 0) (rd p (F3.prog.rounds.length + 2)).1.2
    ((rd p (F3.prog.rounds.length + 2)).2.headD 0)
    ((rd p (F3.prog.rounds.length + 2)).2.getD 1 0) with htg
  have hlen : (brOf F3.prog.rounds.length p).length = j - (F3.prog.rounds.length + 3) := by
    rw [length_brOf, hp]
  have hb := BR.step P tg (brOf F3.prog.rounds.length p) m.2 (I.prod_vars _ _ _ _ _ _ _ _ _)
    (by rw [hlen]; omega)
  have hif : (if (brOf F3.prog.rounds.length p).length < np then BR.errPair else BR.errLast) =
      if j < F3.prog.rounds.length + 3 + np then BR.errPair else BR.errLast := by
    rw [hlen]
    by_cases hj : j < F3.prog.rounds.length + 3 + np
    · rw [ite_eq_left hj, ite_eq_left (by omega)]
    · rw [ite_eq_right hj, ite_eq_right (by omega)]
  rw [hif] at hb
  refine (prEvent_mono _ _ _ ?_).trans hb
  rintro c ⟨hn, hpost⟩
  obtain ⟨c1', hc1, hpost⟩ := hpost
  rw [rd_append_lt _ _ 0 hlt, h0] at hc1
  cases hc1
  rw [ite_eq_right (by simp; omega)] at hpost
  obtain ⟨c2', hc2, hDone, hPend, hrest⟩ := hpost
  rw [rd_append_lt _ _ _ hlt1, hc2'] at hc2
  cases hc2
  rw [ite_eq_right (by simp; omega)] at hrest
  rcases hrest with hz | hrest
  · rw [rd_append_lt _ _ _ hlt1, hfd] at hz
    exact absurd hz hzb
  rw [hbr, rd_append_lt _ _ 0 hlt, rd_append_lt _ _ _ hlt1, rd_append_lt _ _ _ hlt2, hfd] at hrest
  refine ⟨fun hS => hn ⟨c1, h0, ?_⟩, hrest⟩
  rw [ite_eq_right (by omega)]
  refine ⟨c2, hc2', by rwa [hfd] at hDone, by rwa [hfd] at hPend, Or.inr ?_⟩
  rw [ite_eq_right (by omega)]
  exact hS

/-! ## The protocol -/

end Pi1.Piop

end
