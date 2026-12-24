module

public import Recursion.Complete.Needs.End
public import Recursion.Complete.Needs.ChainBlockRuns

/-!
# The chain's degenerate events at the block fold, bounded

As at D8t (`ChainProb`): before π2's prover the record starts with π1's setup commitment's facts and the claim is
π2's (`alwaysR_pre0`); after it, the chain's degenerate events are hits (`alwaysR_after0_block`, the honest witness's
polynomial not zero by `WitnessNonzero`), and a hit is a capacity collision or a fresh answer in `rBadB`
(`hitVB_hit`, `hit_bad_block`): `always_chain_block`. With at most `2^159 + (3N + 2) · 2^64` bad answers at
`N = Q + 2^35` calls (`card_rBadB_le`), **`chainNeeds_block`**: `ChainNeedsF .block` from `Pi1Honest`, `Deployed` and
`WitnessNonzero` at the block fold.
-/

@[expose] public section

namespace Recursion.Complete

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Semantics
open PcsUse (Always FreshBad)
open Security.Frame (recorded)
open Security.Recursion
open LeanVM (PermutationTranscript)
open Membership.Completeness (AlwaysR alwaysR_bind mergeE)

variable (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)

/-- **The staged run's witness has `2^n` words.** -/
theorem wOf_size (b : B0) : (wOf d b).size = 2 ^ (instOf d b).circuit.logN :=
  Pi2.Complete.witness_size _ _

/-- **The staged run's witness polynomial is not zero** for a choice in scope with π1's run not failing, at the
block fold. -/
theorem wOf_nonzero (hnz : WitnessNonzero .block) (hdd : d ∈ deployments .block) (b : B0)
    (hP : Spec.Pi2.publicInputOf (claimOf b.2.1).bytes = some b.2.2.2) (hv : b.2.1.Valid d program)
    (hf : pi1FailsOf d b.1 b.2.1 b.2.2.1 = false) :
    Pi2.Complete.wPoly (instOf d b).circuit.logN (wOf d b) ≠ 0 := by
  obtain ⟨hpi, -, -, haddr, hz⟩ := hv
  obtain ⟨-, -, -, -, hpo⟩ := claimOf_facts hpi haddr hz
  have e : b.2.2.2 = b.2.1.publicInput := Option.some.inj (hP.symm.trans hpo)
  have hgraph : (Spec.Pi1.record d.pi1Shape b.1.pi1).run (Spec.Pi1.contractIv d.pi1Shape programIv b.1.pi1)
      b.2.1.publicInput b.2.2.1.stream = some (b.2.2.1.openings.map Prod.fst) := by
    unfold pi1FailsOf at hf
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hf
    exact hf.2
  have h := hnz rfl d hdd b.1.pi1 b.2.1.publicInput b.2.2.1.stream _ hpi hgraph
  rw [← e] at h
  exact h

/-- **The staged experiment's chain events at the block fold are capacity collisions or fresh bad answers of its
record.** -/
theorem alwaysR_chain_block (hd : Deployed .block) (hnz : WitnessNonzero .block) (hdd : d ∈ deployments .block)
    (adversary : Setup → Rpm.Comp CompletenessChoice) :
    AlwaysR (expN d program adversary) fun r T ↦
      ChainEv d program (mergeE r) → PcsUse.CapBad T ∨ FreshBad (rBadB d program) T := by
  unfold expN
  refine alwaysR_bind (alwaysR_pre0 d program adversary) (fun e T h hc ↦ absurd hc (h.1 e rfl))
    fun b T hb ↦ ?_
  obtain ⟨hP, Tc, hpre, hc⟩ := hb.2 b rfl
  have hfacts := hd.facts d hdd b.1
  have hr : (instOf d b).spec.reads = [.hash, .hash, .hash] := hd.reads d hdd b.1.pi1
  have hf : (instOf d b).spec.fold = .block := hd.fold d hdd b.1.pi1
  have hl : (instOf d b).spec.logRow = 5 := hd.logRow d hdd b.1.pi1
  have hdg : (VerifierSpec.of (instOf d b).circuit).blockDiagonal = true := hd.blockDiag d hdd b.1.pi1
  have hreads : (readsOf d b).length = 120 := plan_reads_length _ _ (hd.reads d hdd b.1.pi1)
  have hcirc : (instOf d b).circuit = Security.Recursion.circuitAt d b.1.pi1 := rfl
  have h16 : minLogStack ≤ (instOf d b).circuit.logN := hfacts.logN_ge
  have h24 : (instOf d b).circuit.logN ≤ 24 := hfacts.logN_le
  have h36 : (instOf d b).circuit.logN ≤ extBasis := by unfold extBasis; omega
  have hv := (pi2Shapes_valid hfacts).1
  refine (alwaysR_after0_block d program b hr hf hl hreads (wOf_size d b) hP
    (wOf_nonzero d program hnz hdd b hP)).mono fun r T' h hch ↦ ?_
  by_contra hno
  rw [not_or] at hno
  have sub : ∀ e ∈ T', e ∈ T ++ T' := fun _ he ↦ List.mem_append_right _ he
  have hit : HitA (T ++ T') (instOf d b).circuit ∨ HitTB (T ++ T') (instOf d b).circuit ∨
      HitXB (T ++ T') (instOf d b).circuit := by
    rcases h hch with hV | hA
    · exact hitVB_hit hfacts hr hl hdg hno.1 hno.2 (hV.mono sub)
    · exact Or.inl (hA.mono sub)
  rw [hcirc] at hit h16 h36 hv
  rcases hit_bad_block (program := program) hc (hpre.trans (List.prefix_append _ _)) h16 h36 hv hit with h' | h'
  · exact hno.1 h'
  · exact hno.2 h'

/-- **The staged experiment's chain events at the block fold, recorded.** -/
theorem always_chain_block (hd : Deployed .block) (hnz : WitnessNonzero .block) (hdd : d ∈ deployments .block)
    (adversary : Setup → Rpm.Comp CompletenessChoice) :
    Always (recorded (gameN d program adversary)) fun p ↦ ChainEv d program p.1 →
      PcsUse.CapBad (LeanPcs.commitQueries p.2) ∨ FreshBad (rBadB d program) (LeanPcs.commitQueries p.2) := by
  rw [PcsUse.recorded_map]
  exact PcsUse.always_map (alwaysR_chain_block d program hd hnz hdd adversary)

set_option exponentiation.threshold 1024 in
/-- The chain's arithmetic at the block fold. -/
theorem chainArithB (q : ℚ) (hq : 0 ≤ q) :
    q * (2 * q) / 2 ^ 512 + q ^ 2 / 2 ^ 508 + (q * (2 ^ 159 + (3 * q + 2) * 2 ^ 64) / 2 ^ 320 + q ^ 2 / 2 ^ 508) ≤
      q / 2 ^ 160 + q ^ 2 / 2 ^ 250 := by
  have e : q * (2 * q) / 2 ^ 512 + q ^ 2 / 2 ^ 508 + (q * (2 ^ 159 + (3 * q + 2) * 2 ^ 64) / 2 ^ 320 +
      q ^ 2 / 2 ^ 508) = q * (1 / 2 ^ 161 + 2 / 2 ^ 256) + q ^ 2 * (2 / 2 ^ 512 + 2 / 2 ^ 508 + 3 / 2 ^ 256) := by
    ring
  rw [e]
  have h1 : q * (1 / 2 ^ 161 + 2 / 2 ^ 256) ≤ q / 2 ^ 160 := by
    rw [div_eq_mul_one_div q (2 ^ 160)]
    exact mul_le_mul_of_nonneg_left (by norm_num) hq
  have h2 : q ^ 2 * (2 / 2 ^ 512 + 2 / 2 ^ 508 + 3 / 2 ^ 256) ≤ q ^ 2 / 2 ^ 250 := by
    rw [div_eq_mul_one_div (q ^ 2) (2 ^ 250)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (sq_nonneg q)
  linarith

set_option exponentiation.threshold 1024 in
/-- **`ChainNeedsF .block`**, from `Pi1Honest`, `Deployed` and `WitnessNonzero` at the block fold: capacity
collisions (`PcsUse.capBad_le`) and fresh answers in `rBadB` (`PcsUse.fresh_le`). -/
theorem chainNeeds_block (hp : Pi1Honest) (hd : Deployed .block) (hnz : WitnessNonzero .block) :
    ChainNeedsF .block := by
  intro d hdd program adversary Q hb
  have hA : ∀ s, (Pi2.Complete.alphaBad (Security.Recursion.circuitAt d s)).card ≤ 2 ^ 26 := fun s ↦
    have hf := hd.facts d hdd ⟨s, default, default⟩
    card_alphaBad_le hf.logN_le hf.pubJ_le
  have hc := costNF hp hd d hdd program adversary Q hb
  rw [PcsUse.Pr_run_recorded]
  refine (PcsUse.Pr_run_le_of_always (always_chain_block d program hd hnz hdd adversary)
    (q := fun p ↦ PcsUse.CapBad (LeanPcs.commitQueries p.2) ∨
      FreshBad (rBadB d program) (LeanPcs.commitQueries p.2))
    fun p hp hm ↦ hp hm).trans ?_
  refine (PcsUse.Pr_run_or_le _ _ _).trans ((add_le_add (PcsUse.capBad_le _ hc)
    (PcsUse.fresh_le _ hc (rBadB d program) (b := 2 ^ 159 + (3 * (Q + 2 ^ 35) + 2) * 2 ^ 64)
      fun L m hL ↦ ?_)).trans ?_)
  · refine (card_rBadB_le d program hA L m).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _)
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 3 hL.le) 2
  · refine le_of_eq_of_le ?_ (chainArithB ((Q : ℚ) + 2 ^ 35) (by positivity))
    push_cast
    ring

end Recursion.Complete

/-- info: 'Recursion.Complete.chainNeeds_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.chainNeeds_block

end
