module

public import PcsUse.Multi
public import LeanVM.Pcs.Complete.Theorem

/-!
# Honest openings in a protocol's run

leanPCS's completeness (`LeanPcs.Completeness`, `LeanPcs.Complete.completeness_holds`) is about an
opening verified right after it is made. A protocol's honest prover commits, goes on (other
commitments, Fiat–Shamir), opens, goes on again (other openings, the frame), and the block verifies
the opening later. `honestOpening_accepted`: in such a run (`honestOpeningGame`), the opening is
rejected, or none is made, with probability at most `completenessBound (Qpre + Qmid)`, the calls
before the commitment and between it and the opening. What comes after the opening changes
nothing: an honest opening that is made is accepted by the verifier at every permutation
(`LeanPcs.Complete.verifyFoldsWith_prove`), and the lazily sampled permutation only grows, so the
verification, however late, reads the commitment's and the opening's answers
(`LeanPcs.Complete.lazy_evalK`); the opening fails only when the prover makes none, which the
completeness experiment of the same commitment and point bounds.

For `k` openings, each is matched to `honestOpeningGame` (the run before its commitment as `pre`,
between its commitment and its point as `mid`, …) and the bounds add (`Pr_run_exists_lt_le`).
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace PcsUse

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanPcs.Complete (lazy_bind_le lazy_evalK ext_of_support Ext gOf gOf_agrees evalK
  evalK_commit evalK_proveLog evalK_verifyWith qc_simulate fwdOnly_simulate)

/-! ## Budgets -/

/-- A budget can grow. -/
theorem queryCostAtMost_mono {Q' : Type} {A : Q' → Type} {α : Type} (cost : Q' → ℕ) :
    ∀ {c : Rpm.Free Q' A α} {a b : ℕ}, c.QueryCostAtMost cost a → a ≤ b → c.QueryCostAtMost cost b
  | .pure _, _, _, _, _ => trivial
  | .query _ k, _, _, h, hab => ⟨by have := h.1; omega, fun r ↦
      queryCostAtMost_mono cost (c := k r) (h.2 r) (by omega)⟩

/-- A computation within `Q`, then a value: within `Q + R` before a continuation that is within
any `r ≥ R`. -/
theorem queryCostWithin_bind_pure {Q' : Type} {A : Q' → Type} {α β : Type} (cost : Q' → ℕ)
    {next : β → ℕ → Prop} {R : ℕ} (x : α → β) (hx : ∀ a r, R ≤ r → next (x a) r) :
    ∀ {c : Rpm.Free Q' A α} {Q : ℕ}, c.QueryCostAtMost cost Q →
      (c >>= fun a ↦ pure (x a)).QueryCostWithin cost (Q + R) next
  | .pure a, Q, _ => hx a _ (Nat.le_add_left _ _)
  | .query q k, Q, hc => ⟨by have := hc.1; omega, fun r ↦ by
      have := queryCostWithin_bind_pure cost x hx (hc.2 r)
      rwa [show Q - cost q + R = Q + R - cost q by have := hc.1; omega] at this⟩

/-! ## An honest opening in a protocol's run -/

section Opening

variable {β γ δ ε : Type} (shape : LeanPcs.Shape) (pre : Rpm.Comp β)
  (words : β → Vector K (2 ^ shape.n))
  (mid : β → LeanPcs.Commitment → Rpm.Comp (γ × Vector E shape.n))
  (post : β → γ → Option (List UInt8) → Rpm.Comp δ)
  (after : β → γ → δ → Bool → Rpm.Comp ε)

/-- The verifier on the honest opening, if one was made. -/
def honestVerdict (c : LeanPcs.Prover.Committed shape) (z : Vector E shape.n) :
    Option (List UInt8) → Rpm.Comp Bool
  | none => pure false
  | some proof => LeanPcs.verifyWith Rpm.queryPermutation shape c.commitment (c.claimAt z) proof

/-- **An honest opening in a protocol's run**: `pre`; the honest commitment to `words b`; `mid`, from
the commitment, gives a value and the point; the honest opening there; `post`, from the opening;
the verifier on it; `after`. The outcome is `none` if no commitment was made, else the values and
the verdict. -/
def honestOpeningGame : Rpm.Comp (Option (γ × δ × Bool × ε)) :=
  pre >>= fun b ↦ LeanPcs.Prover.commit Rpm.queryPermutation shape (words b) >>= fun cm ↦
    match cm with
    | none => pure none
    | some c =>
      mid b c.commitment >>= fun p ↦ LeanPcs.Prover.prove Rpm.queryPermutation c p.2 >>= fun pf ↦
        post b p.1 pf >>= fun d ↦ honestVerdict shape c p.2 pf >>= fun v ↦
          after b p.1 d v >>= fun e ↦ pure (some (p.1, d, v, e))

/-- **The opening is rejected**, or none was made. -/
def OpeningRejected : Option (γ × δ × Bool × ε) → Prop
  | none => True
  | some (_, _, v, _) => v = false

/-- **The completeness adversary of the opening**: `pre`, then the words and, from the
commitment, `mid`'s point. -/
def completenessAdversary : LeanPcs.CompletenessAdversary :=
  pre >>= fun b ↦ pure ⟨shape, words b, fun c ↦ Prod.snd <$> mid b c⟩

theorem completenessExperiment_adversary :
    LeanPcs.completenessExperiment (completenessAdversary shape pre words mid) =
      pre >>= fun b ↦ LeanPcs.honestOpening shape (words b) (fun c ↦ Prod.snd <$> mid b c) >>=
        fun o ↦ match o with
          | none => pure (decide shape.Valid, false)
          | some (commitment, claim, proof) =>
            LeanPcs.verifyWith Rpm.queryPermutation shape commitment claim proof >>= fun acc ↦
              pure (decide shape.Valid, acc) := by
  simp only [LeanPcs.completenessExperiment, completenessAdversary, bind_assoc, pure_bind]
  refine bind_congr fun _ ↦ bind_congr fun o ↦ ?_
  rcases o with _ | ⟨_, _, _⟩ <;> rfl

/-- **An honest opening is rejected at most as often as in leanPCS's completeness experiment.** -/
theorem honestOpening_le (hv : shape.Valid) {Qpre Qmid Qpost : ℕ}
    (hpre : pre.QueryCostAtMost Rpm.permutationCallCost Qpre)
    (hmid : ∀ b c, (mid b c).QueryCostAtMost Rpm.permutationCallCost Qmid)
    (hpost : ∀ b g pf, (post b g pf).QueryCostAtMost Rpm.permutationCallCost Qpost)
    (hQ : Qpre + Qmid + Qpost < 2 ^ 250) :
    Rpm.Pr (Rpm.run (honestOpeningGame shape pre words mid post after)) OpeningRejected ≤
      Rpm.Pr (Rpm.run (LeanPcs.completenessExperiment (completenessAdversary shape pre words mid)))
        (fun o ↦ o.1 = true ∧ o.2 = false) := by
  rw [Pr_run_le_Pr_run_iff, completenessExperiment_adversary]
  unfold honestOpeningGame Common.runWithRandomPermutation
  simp only [Rpm.toOracleComp_bind]
  refine lazy_bind_le _ _ _ _ _ [] fun r1 hr1 ↦ ?_
  obtain ⟨-, hl1⟩ := ext_of_support ((Rpm.queryCostAtMost_permutationCallCost_iff _ _).1 hpre) []
    (by simp; omega) r1 hr1
  simp only [LeanPcs.honestOpening, Rpm.toOracleComp_bind, bind_assoc,
    LeanPcs.Complete.toOracleComp_commit]
  refine lazy_bind_le _ _ _ _ _ _ fun r2 hr2 ↦ ?_
  simp only [List.length_nil, Nat.zero_add] at hl1
  obtain ⟨hx2, hl2⟩ := ext_of_support (qc_simulate (LeanPcs.Complete.qc_commit shape (words r1.1)))
    _ (by omega) r2 hr2
  rcases r2 with ⟨_ | c, E2⟩
  · -- no commitment: the completeness experiment rejects too
    refine (prEvent_le_one _).trans (le_of_eq ?_)
    simp [hv, LeanPcs.Complete.toOracleComp_free_pure]
  dsimp only at hx2 hl2 ⊢
  simp only [Rpm.toOracleComp_bind, bind_map_left, bind_assoc]
  refine lazy_bind_le _ _ _ _ _ _ fun r3 hr3 ↦ ?_
  obtain ⟨hx3, hl3⟩ := ext_of_support
    ((Rpm.queryCostAtMost_permutationCallCost_iff _ _).1 (hmid r1.1 c.commitment)) _ (by omega)
    r3 hr3
  rw [← LeanPcs.Complete.fst_proveLog, Rpm.toOracleComp_map, LeanPcs.Complete.toOracleComp_proveLog]
  simp only [bind_map_left]
  refine lazy_bind_le _ _ _ _ _ _ fun r4 hr4 ↦ ?_
  obtain ⟨hx4, hl4⟩ := ext_of_support (qc_simulate (LeanPcs.Complete.qc_proveLog c r3.1.2
    (by norm_num [LeanVM.Prover.grindTries]))) _ (by omega) r4 hr4
  rcases hpf : r4.1.1 with _ | pf
  · -- no opening: the completeness experiment rejects too
    refine (prEvent_le_one _).trans (le_of_eq ?_)
    simp [hv, LeanPcs.Complete.toOracleComp_free_pure]
  -- an opening: it is accepted, however late the verifier reads it
  refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun y hy ↦ ?_) zero_le
  simp only [StateT.run'_eq, support_map, Set.mem_image] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨r5, hr5, r6, hr6, r7, -, hz⟩ := hz
  simp only [Rpm.toOracleComp_pure, simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hz
  have hz' : z.1 = some (r3.1.1, r5.1, r6.1, r7.1) := by rw [hz]
  rw [hz']
  show ¬ r6.1 = false
  have hr6' : r6 ∈ support ((simulateQ Common.lazyRandomPermutationOracles
      (simulateQ keccakCallsOverQueryPermutation (LeanPcs.verifyWith callKeccakF1600 shape
        c.commitment (c.claimAt r3.1.2) pf))).run r5.2) := by
    simpa only [honestVerdict, LeanPcs.Complete.toOracleComp_verifyWith] using hr6
  have hx5 := (ext_of_support ((Rpm.queryCostAtMost_permutationCallCost_iff _ _).1
    (hpost _ _ _)) _ (by omega) r5 hr5).1
  have hx6 := LeanPcs.Complete.fwdOnly_ext (fwdOnly_simulate _) _ r6 hr6'
  have hg2 : ∀ x y, Common.forwardLookup E2 x = some y → gOf r6.2 x = y := fun x y h ↦
    gOf_agrees _ x y (hx6 x y (hx5 x y (hx4 x y (hx3 x y h))))
  have hg4 : ∀ x y, Common.forwardLookup r4.2 x = some y → gOf r6.2 x = y := fun x y h ↦
    gOf_agrees _ x y (hx6 x y (hx5 x y h))
  have hc := lazy_evalK _ (gOf r6.2) r1.2 (some c, E2) hr2 hg2
  rw [evalK_commit] at hc
  have hp := lazy_evalK _ (gOf r6.2) r3.2 r4 hr4 hg4
  rw [evalK_proveLog] at hp
  have hprove : LeanPcs.Prover.prove (M := Id) (gOf r6.2) c r3.1.2 = some pf := by
    rw [← LeanPcs.Complete.fst_proveLog]
    change (LeanPcs.Complete.proveLog (M := Id) (gOf r6.2) c r3.1.2
      LeanVM.Prover.grindTries).1 = some pf
    rw [hp]
    exact hpf
  obtain ⟨folds, hfolds⟩ :=
    LeanPcs.Complete.verifyFoldsWith_prove (gOf r6.2) hv (words r1.1) hc r3.1.2 hprove
  have hv6 := lazy_evalK _ (gOf r6.2) r5.2 r6 hr6' (gOf_agrees _)
  rw [evalK_verifyWith] at hv6
  rw [← hv6]
  change ¬ (LeanPcs.verifyFoldsWith (M := Id) (gOf r6.2) shape c.commitment (c.claimAt r3.1.2)
    pf).isSome = false
  rw [hfolds]
  simp

/-- The completeness adversary makes `pre`'s calls, then `mid`'s. -/
theorem completenessAdversary_callsAtMost {Qpre Qmid : ℕ}
    (hpre : pre.QueryCostAtMost Rpm.permutationCallCost Qpre)
    (hmid : ∀ b c, (mid b c).QueryCostAtMost Rpm.permutationCallCost Qmid) :
    (completenessAdversary shape pre words mid).CallsAtMost (Qpre + Qmid) :=
  queryCostWithin_bind_pure _ _ (fun b _ hr c ↦
    queryCostAtMost_mono _ ((LeanPcs.queryCostAtMost_map _ _ _ _).2 (hmid b c)) hr) hpre

/-- **An honest opening in a protocol's run is accepted**, however late the verifier reads it: at
a valid shape, with at most `Qpre` calls before the commitment, `Qmid` between the commitment and
the point, and `Qpost` between the opening and its verification, it is rejected, or none is made,
with probability at most leanPCS's `completenessBound (Qpre + Qmid)`. -/
theorem honestOpening_accepted (hv : shape.Valid) {Qpre Qmid Qpost : ℕ}
    (hpre : pre.QueryCostAtMost Rpm.permutationCallCost Qpre)
    (hmid : ∀ b c, (mid b c).QueryCostAtMost Rpm.permutationCallCost Qmid)
    (hpost : ∀ b g pf, (post b g pf).QueryCostAtMost Rpm.permutationCallCost Qpost)
    (hQ : Qpre + Qmid + Qpost < 2 ^ 250) :
    Rpm.Pr (Rpm.run (honestOpeningGame shape pre words mid post after)) OpeningRejected ≤
      LeanPcs.completenessBound (Qpre + Qmid) :=
  (honestOpening_le shape pre words mid post after hv hpre hmid hpost hQ).trans
    (LeanPcs.Complete.completeness_holds _ _
      (completenessAdversary_callsAtMost shape pre words mid hpre hmid))

end Opening

end PcsUse

/-- info: 'PcsUse.honestOpening_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsUse.honestOpening_accepted

end
