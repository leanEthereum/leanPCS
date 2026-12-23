-- New here: membership v5d's completeness, from the honest algebra, the run at a function and the probabilistic
-- bounds of the PCS layer.
module

public import Membership.Completeness.Experiment
public import Membership.Completeness.Cells
public import Membership.Completeness.Quotient
public import PcsUse.Games
public import PcsUse.Complete

/-!
# Membership's completeness

On every run of the traced completeness experiment (`expT`), the honest part is the deployed prover and the frame
check at the function the final edges give (`bridge`), the setup's index commitment that function's too (the edges only
grow, `LeanPcs.Complete.ext_of_support`). There the honest frame is accepted unless its first challenge is degenerate
(`honest_accepts`). So a choice in scope whose honest frame is rejected is one of (**`zero`**: the third has
probability zero):

* no proof was made (the prover refused: a degenerate challenge `α`, `s` or `t`, or an opening's proof of work);
* the frame check drew a degenerate `α` (`alphaBad`);
* neither, which never happens.

**`Needs`**: what the PCS layer must bound (`PcsUse.Complete`'s honest openings, `PcsUse.Fs`'s fresh challenges): the
first two events, their bounds adding up to `Security.Membership.completenessBound`. **`completeness_of_needs`**:
`Security.Membership.Completeness`, given `Needs`, the algebra's `ConsistentHonest` and the evaluated `wiringCheck`
(`SatHonest` is proved, `Cells.lean`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Membership.Completeness

open OracleComp OracleSpec
open LeanVM LeanVM.Parameters LeanVM.Semantics Spec Spec.Membership

/-! ## The parts at a function -/

theorem evalAt_morphism_pure (g : KeccakState → KeccakState) {α : Type} (a : α) :
    evalAt g (pure a : FComp α) = pure a := rfl

/-- **The setup at a function** is the commitment there. -/
theorem evalAt_setupF (g : KeccakState → KeccakState) :
    evalAt g setupF = pure ((Id.run (LeanPcs.Prover.commit (M := Id) g indexShape indexWords)).map (·.commitment)) := by
  unfold setupF
  rw [evalAt, Rpm.Free.interp_map, ← evalAt,
    LeanPcs.Natural.commit_natural (evalAt g) (evalAt_morphism_pure g) (evalAt_bind g)]
  have h1 : (fun y ↦ evalAt g (fwdF y)) = fun y ↦ pure (g y) := funext (evalAt_fwdF g)
  rw [h1, commit_pure]
  rfl

/-- The honest part's value from the prover's. -/
def tailOf (g : KeccakState → KeccakState) (index : LeanPcs.Commitment)
    (choice : Security.Membership.CompletenessChoice) : Option Proof → TOut
  | none => ⟨choice, false, none, false⟩
  | some proof =>
    let r := Id.run (checkTWith (m := Id) g index (frameOf g choice.statement proof))
    ⟨choice, true, r.1, r.2⟩

/-- **The honest part at a function**: the prover there, then `tailOf`. -/
theorem evalAt_honestF (g : KeccakState → KeccakState) (index : LeanPcs.Commitment)
    (choice : Security.Membership.CompletenessChoice) :
    evalAt g (honestF index choice) =
      proveWith (fun x ↦ pure (g x)) (fun s c ↦ evalAt g (drawF s c)) choice.statement choice.witness >>=
        fun o ↦ pure (tailOf g index choice o) := by
  have h1 : (fun y ↦ evalAt g (fwdF y)) = fun y ↦ pure (g y) := funext (evalAt_fwdF g)
  unfold honestF
  rw [evalAt_bind]
  have hp : evalAt g (proveWith fwdF drawF choice.statement choice.witness) =
      proveWith (fun x ↦ pure (g x)) (fun s c ↦ evalAt g (drawF s c)) choice.statement choice.witness := by
    unfold proveWith proveIndexWith
    rw [proveCellsWith_natural (evalAt g) (evalAt_morphism_pure g) (evalAt_bind g), h1]
  rw [hp]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | proof
  · rfl
  · have hs : ∀ claims, evalAt g (Frame.pcsStatementWith fwdF claims) =
        pure (Id.run (Frame.pcsStatementWith (m := Id) g claims)) := fun claims ↦ by
      rw [pcsStatementWith_natural (evalAt g) (evalAt_morphism_pure g) (evalAt_bind g), h1]
      exact (pcsStatementWith_natural (fun {_} x ↦ liftId x) liftId_pure liftId_bind g claims).symm
    have hc : ∀ att, evalAt g (checkTWith fwdF index att) = pure (Id.run (checkTWith (m := Id) g index att)) :=
      fun att ↦ by
        rw [checkTWith_natural (evalAt g) (evalAt_morphism_pure g) (evalAt_bind g), h1]
        exact (checkTWith_natural (fun {_} x ↦ liftId x) liftId_pure liftId_bind g index att).symm
    simp only [evalAt_bind, hs, hc, pure_bind]
    rfl

/-- The index's commitment at two spellings of its shape. -/
theorem commit_shape_congr (g : KeccakState → KeccakState) {n n' : ℕ} (h : n = n') (A : Array K) (r : ℕ) :
    (Id.run (LeanPcs.Prover.commit (M := Id) g ⟨n, r⟩ (toWords n A))).map (·.commitment) =
      (Id.run (LeanPcs.Prover.commit (M := Id) g ⟨n', r⟩ (toWords n' A))).map (·.commitment) := by
  subst h; rfl

/-- **The setup's commitment is the prover's index commitment.** -/
theorem setup_index (g : KeccakState → KeccakState) {index : LeanPcs.Commitment}
    (h : (Id.run (LeanPcs.Prover.commit (M := Id) g indexShape indexWords)).map (·.commitment) = some index) :
    ∃ ic, Id.run (deployedIndex.commitWith (m := Id) g) = some ic ∧ ic.commitment = index := by
  have e := commit_shape_congr g (n := deployedIndex.vars) (n' := indexShape.n)
    (by rw [deployedIndex_vars]; rfl) deployedIndex.table Frame.logInvRate
  have h' : (Id.run (deployedIndex.commitWith (m := Id) g)).map (·.commitment) = some index := e.trans h
  rcases hc : Id.run (deployedIndex.commitWith (m := Id) g) with _ | ic
  · rw [hc] at h'; cases h'
  · rw [hc] at h'
    exact ⟨ic, rfl, Option.some.inj h'⟩

/-! ## The event of probability zero -/

/-- **Rejected for no reason**: a choice in scope, a proof made, no degenerate `α` drawn, and the frame rejected. -/
def Zero (o : TOut) : Prop :=
  o.choice.Valid ∧ o.made = true ∧ (∀ ch, o.chals = some ch → ch.1 ∉ alphaBad) ∧ o.verdict = false

theorem setupF_cost : (embed setupF).QueryCostAtMost Rpm.permutationCallCost (2 ^ 40) := by
  rw [embed_setupF, map_eq_bind_pure_comp]
  exact PcsUse.queryCostAtMost_mono _ (PcsUse.queryCostAtMost_bind _ (b := 0)
    (PcsUse.honestCommitment_cost indexShape indexWords)
    (fun _ ↦ (trivial : Rpm.Free.QueryCostAtMost _ (Rpm.Free.pure _) 0))) (by omega)

theorem mem_support_runFrom_bind {α β : Type} {c : Rpm.Comp α} {f : α → Rpm.Comp β} {E : PcsUse.Edges} {y : β}
    (h : y ∈ support (PcsUse.runFrom (c >>= f) E)) :
    ∃ p ∈ support ((simulateQ Common.lazyRandomPermutationOracles (Rpm.toOracleComp c)).run E),
      y ∈ support (PcsUse.runFrom (f p.1) p.2) := by
  rw [PcsUse.runFrom_bind, mem_support_bind_iff] at h
  exact h

theorem mem_support_runFrom {α : Type} {c : Rpm.Comp α} {E : PcsUse.Edges} {y : α}
    (h : y ∈ support (PcsUse.runFrom c E)) :
    ∃ r ∈ support ((simulateQ Common.lazyRandomPermutationOracles (Rpm.toOracleComp c)).run E), r.1 = y := by
  unfold PcsUse.runFrom at h
  rw [StateT.run'_eq, support_map] at h
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨r, hr, rfl⟩

set_option maxHeartbeats 1000000 in
/-- **The honest frame is never rejected for no reason.** -/
theorem zero (hS : SatHonest) (hC : ConsistentHonest) (hW : wiringCheck = true)
    (adversary : Security.Membership.CompletenessAdversary) (Q : ℕ)
    (hQ : ∀ index, (adversary index).QueryCostAtMost Rpm.permutationCallCost Q) (hQs : Q < 2 ^ 200) :
    Rpm.Pr (Rpm.run (expT adversary)) Zero = 0 := by
  refine le_antisymm ?_ (Rpm.Pr_nonneg _ _)
  have h0 := PcsUse.ofReal_Pr_run_eq (expT adversary) Zero
  suffices hz : Pr{let y ← PcsUse.runFrom (expT adversary) []}[Zero y] = 0 by
    rw [hz] at h0
    exact_mod_cast ENNReal.ofReal_eq_zero.mp h0
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun o ho hZ ↦ ?_
  obtain ⟨hvalid, hmade, hchal, hverdict⟩ := hZ
  obtain ⟨p, hp, ho⟩ := mem_support_runFrom_bind ho
  have hp2 : p.2.length ≤ 2 ^ 40 :=
    by simpa using (LeanPcs.Complete.ext_of_support ((Rpm.queryCostAtMost_permutationCallCost_iff _ _).1
      setupF_cost) [] (by norm_num) p hp).2
  rcases hpi : p.1 with _ | index
  · rw [hpi] at ho
    obtain ⟨q, -, ho⟩ := mem_support_runFrom_bind ho
    rw [PcsUse.runFrom_pure, support_pure, Set.mem_singleton_iff] at ho
    rw [ho] at hmade
    cases hmade
  · rw [hpi] at ho
    obtain ⟨q, hq, ho⟩ := mem_support_runFrom_bind ho
    obtain ⟨hext1, -⟩ := LeanPcs.Complete.ext_of_support ((Rpm.queryCostAtMost_permutationCallCost_iff _ _).1
      (hQ index)) p.2 (by omega) q hq
    obtain ⟨r, hr, rfl⟩ := mem_support_runFrom ho
    set g := LeanPcs.Complete.gOf r.2
    have hg : ∀ x y, Common.forwardLookup r.2 x = some y → g x = y := LeanPcs.Complete.gOf_agrees r.2
    obtain ⟨hext2, hev⟩ := bridge g (honestF index q.1) q.2 r hr
    obtain ⟨t, ht⟩ := hev hg
    obtain ⟨-, hsev⟩ := bridge g setupF [] p hp
    obtain ⟨t', ht'⟩ := hsev fun x y hxy ↦ hg x y (hext2 x y (hext1 x y hxy))
    rw [evalAt_setupF, hpi] at ht'
    obtain ⟨ic, hic, rfl⟩ := setup_index g ht'
    rw [evalAt_honestF] at ht
    have hcq : r.1.choice = q.1 := by
      rw [← ht, StateT.run_bind]
      generalize (proveWith (fun x ↦ pure (g x)) (fun s c ↦ evalAt g (drawF s c)) q.1.statement
        q.1.witness).run t = z
      obtain ⟨o, s⟩ := z
      cases o <;> rfl
    rw [hcq] at hvalid
    obtain ⟨hrel, hkey⟩ := hvalid
    obtain ⟨y, hy⟩ := honest_accepts hS hC hW g hrel hkey hic (fun s c ↦ evalAt g (drawF s c))
    rw [← hy, bind_map_left, StateT.run_bind] at ht
    generalize y.run t = z at ht
    obtain ⟨⟨res, hsat⟩, z2⟩ := z
    have e : r.1 = tailOf g ic.commitment q.1 res := ht.symm
    rcases hres : res with _ | proof
    · rw [e, hres] at hmade
      cases hmade
    · have hacc := hsat proof hres
      rw [e, hres] at hchal hverdict
      simp only [tailOf] at hchal hverdict
      have hgood : GoodAlpha g ic.commitment (frameOf g q.1.statement proof) := fun input chals hin hch ↦
        hchal chals (by rw [check_fst g _ _ hin]; exact hch)
      rw [check_snd, hacc hgood] at hverdict
      cases hverdict

/-! ## Completeness -/

/-- **What the PCS layer must bound** on the traced experiment (`PcsUse.Complete`'s honest openings and leanPCS's
completeness; `PcsUse.Fs`'s fresh challenges at the chain's challenges' degenerate sets):

* `made`: a choice in scope and no proof made (the prover refuses at a degenerate challenge, `α` a root of the `b`
  correction's denominator, `s` or `t` degenerate for the reduction, or at an opening's proof of work);
* `alpha`: a choice in scope, a proof made, and the frame check's `α` in `alphaBad` (`≤ 2^24 + 2` values).

Their bounds add up to `Security.Membership.completenessBound`. -/
structure Needs : Prop where
  made : ∀ (adversary : Security.Membership.CompletenessAdversary) (Q : ℕ),
    (∀ index, (adversary index).QueryCostAtMost Rpm.permutationCallCost Q) →
    Rpm.Pr (Rpm.run (expT adversary)) (fun o ↦ o.choice.Valid ∧ o.made = false) ≤
      ((Q : ℚ) + 1) / 2 ^ 144 + 3 * LeanPcs.completenessBound (Q + 2 ^ 33)
  alpha : ∀ (adversary : Security.Membership.CompletenessAdversary) (Q : ℕ),
    (∀ index, (adversary index).QueryCostAtMost Rpm.permutationCallCost Q) →
    Rpm.Pr (Rpm.run (expT adversary))
        (fun o ↦ o.choice.Valid ∧ o.made = true ∧ ∃ ch, o.chals = some ch ∧ ch.1 ∈ alphaBad) ≤
      ((Q : ℚ) + 1) / 2 ^ 144

theorem Pr_le_one {α : Type} : ∀ (c : Rpm.Coins α) (p : α → Prop), Rpm.Pr c p ≤ 1
  | .pure a, p => by
    rw [Rpm.Pr_pure]
    split_ifs <;> norm_num
  | .query n k, p => by
    rw [Rpm.Pr_query, div_le_one (by positivity)]
    have h := List.sum_le_length_nsmul (List.ofFn fun i ↦ Rpm.Pr (k i) p) 1 fun x hx ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact Pr_le_one (k i) p
    simp only [List.length_ofFn, nsmul_eq_mul, mul_one] at h
    exact_mod_cast h

theorem Pr_run_le_one {α : Type} (c : Rpm.Comp α) (p : α → Prop) : Rpm.Pr (Rpm.run c) p ≤ 1 :=
  Pr_le_one _ p

theorem completenessBound_nonneg (Q : ℕ) : 0 ≤ LeanPcs.completenessBound Q := by
  unfold LeanPcs.completenessBound; positivity

/-- **Membership v5d's completeness**, given the PCS layer's bounds (`Needs`), the algebra's `ConsistentHonest` and the
evaluated `wiringCheck`. -/
theorem completeness_of_needs (hC : ConsistentHonest) (hW : wiringCheck = true) (h : Needs) :
    Security.Membership.Completeness := by
  intro adversary Q hQ
  rw [expT_eq, PcsUse.Pr_run_map]
  by_cases hQs : Q < 2 ^ 200
  · have hev : ∀ o : TOut, (o.choice, o.verdict).1.Valid ∧ (o.choice, o.verdict).2 = false →
        (o.choice.Valid ∧ o.made = false) ∨
          ((o.choice.Valid ∧ o.made = true ∧ ∃ ch, o.chals = some ch ∧ ch.1 ∈ alphaBad) ∨ Zero o) := by
      intro o ⟨hv, hr⟩
      cases hm : o.made
      · exact Or.inl ⟨hv, rfl⟩
      · by_cases ha : ∃ ch, o.chals = some ch ∧ ch.1 ∈ alphaBad
        · exact Or.inr (Or.inl ⟨hv, rfl, ha⟩)
        · refine Or.inr (Or.inr ⟨hv, hm, fun ch hch hb ↦ ha ⟨ch, hch, hb⟩, hr⟩)
    refine (PcsUse.Pr_run_mono _ hev).trans ?_
    refine (PcsUse.Pr_run_or_le _ _ _).trans ?_
    refine (add_le_add le_rfl (PcsUse.Pr_run_or_le _ _ _)).trans ?_
    rw [zero (sat_honest) hC hW adversary Q hQ hQs, add_zero]
    have h1 := h.made adversary Q hQ
    have h2 := h.alpha adversary Q hQ
    unfold Security.Membership.completenessBound
    have e : ((Q : ℚ) + 1) / 2 ^ 143 = ((Q : ℚ) + 1) / 2 ^ 144 + ((Q : ℚ) + 1) / 2 ^ 144 := by ring
    rw [e]
    linarith
  · refine (Pr_run_le_one _ _).trans ?_
    unfold Security.Membership.completenessBound
    have hq : (2 : ℚ) ^ 200 ≤ Q := by exact_mod_cast Nat.le_of_not_lt hQs
    have h3 := completenessBound_nonneg (Q + 2 ^ 33)
    have h4 : (1 : ℚ) ≤ ((Q : ℚ) + 1) / 2 ^ 143 := by
      rw [le_div_iff₀ (by positivity)]
      have : (2 : ℚ) ^ 143 ≤ 2 ^ 200 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      linarith
    calc (1 : ℚ) ≤ ((Q : ℚ) + 1) / 2 ^ 143 := h4
      _ ≤ ((Q : ℚ) + 1) / 2 ^ 143 + 3 * LeanPcs.completenessBound (Q + 2 ^ 33) :=
        le_add_of_nonneg_right (by linarith)

/-- **Membership v5d's completeness**, given the evaluated `wiringCheck` (`lake exe eip-check-wiring`) and the PCS
layer's bounds (`Needs`). -/
theorem completeness (hW : wiringCheck = true) (h : Needs) : Security.Membership.Completeness :=
  completeness_of_needs consistentHonest hW h

end Membership.Completeness

/-- info: 'Membership.Completeness.completeness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.completeness

/-- info: 'Membership.Completeness.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.zero

/-- info: 'Membership.Completeness.completeness_of_needs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.completeness_of_needs

end
