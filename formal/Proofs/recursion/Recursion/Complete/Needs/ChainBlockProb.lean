module

public import Recursion.Complete.Needs.ChainProb
public import Recursion.Complete.Needs.ChainBlockRuns
import Recursion.Complete.Needs.Never

/-!
# The chain's degenerate events at the block fold

**`chainBlock`**: the block fold's `ChainFold` (`Needs.ChainProb`), with `rBadB` (`2^159 + 6N + 1`,
`card_rBadB_le`): after π1's proof its degenerate events are hits (`alwaysR_after0_block`, the honest witness's
polynomial not zero by `WitnessNonzero`), a hit a capacity collision or a fresh answer in `rBadB` (`hitVB_hit`,
`hit_bad_block`).
-/

@[expose] public section

namespace Recursion.Complete

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization
open PcsUse (Always FreshBad)
open Security.Frame (recorded)
open Security.Recursion
open LeanVM (PermutationTranscript)
open PcsUse.Honest (AlwaysR alwaysR_bind mergeE)

variable (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)

/-- **The staged run's witness has `2^n` words.** -/
theorem wOf_size (b : B0) : (wOf d b).size = 2 ^ (instOf d b).circuit.logN :=
  Pi2.Complete.witness_size _ _

/-- **The staged run's witness polynomial is not zero** for a choice in scope with π1's run not failing, at the
fold's deployment. -/
theorem wOf_nonzero {F : Fold} (hnz : WitnessNonzero F) (hdd : d ∈ deployments F) (b : B0)
    (hP : Spec.Pi2.publicInputOf (claimOf b.choice).bytes = some b.publicInput) (hv : b.choice.Valid d program)
    (hf : pi1FailsOf d b.setup b.choice b.pi1 = false) :
    Pi2.Complete.wPoly (instOf d b).circuit.logN (wOf d b) ≠ 0 := by
  obtain ⟨hpi, -, -, haddr, hz⟩ := hv
  have hpo := (claimOf_facts hpi haddr hz).publicInput
  have e : b.publicInput = b.choice.publicInput := Option.some.inj (hP.symm.trans hpo)
  have hgraph : (Spec.Pi1.record d.pi1Shape b.setup.pi1).run (Spec.Pi1.contractIv d.pi1Shape programIv b.setup.pi1)
      b.choice.publicInput b.pi1.stream = some (b.pi1.openings.map Prod.fst) := by
    unfold pi1FailsOf at hf
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hf
    exact hf.2
  have h := hnz d hdd b.setup.pi1 b.choice.publicInput b.pi1.stream _ hpi hgraph
  rw [← e] at h
  exact h

/-- **The block fold's chain after π1's proof**: a chain event is a capacity collision or a fresh bad answer of the
record. -/
theorem alwaysR_after0_chain_block (hd : Deployed .block) (hnz : WitnessNonzero .block)
    (hdd : d ∈ deployments .block) (b : B0) (T : LeanVM.PermutationTranscript) (hb : PreR d program (.ok b) T) :
    AlwaysR (after0 d b) fun r T' ↦
      ChainEv d program (mergeE r) → PcsUse.CapBad (T ++ T') ∨ FreshBad (rBadB d program) (T ++ T') := by
  obtain ⟨hP, Tc, hpre, hc⟩ := hb.2 b rfl
  have hfacts := hd.facts d hdd b.setup
  have hr : (instOf d b).spec.reads = [.hash, .hash, .hash] := hd.reads d hdd b.setup.pi1
  have hf : (instOf d b).spec.fold = .block := hd.fold d hdd b.setup.pi1
  have hl : (instOf d b).spec.logRow = 5 := hd.logRow d hdd b.setup.pi1
  have hdg : (VerifierSpec.of (instOf d b).circuit).blockDiagonal = true := hd.blockDiag d hdd b.setup.pi1
  have hreads : (readsOf d b).length = 120 := plan_reads_length _ _ (hd.reads d hdd b.setup.pi1)
  have hcirc : (instOf d b).circuit = Security.Recursion.circuitAt d b.setup.pi1 := rfl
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

/-- **The block fold's chain**: `rBadB`, at most `2^159 + 6 |H| + 1`. -/
def chainBlock : ChainFold .block where
  rBad := rBadB
  exp := 159
  mul := 6
  add := 1
  exp_le := le_rfl
  mul_le := le_rfl
  add_le := by norm_num
  card := card_rBadB_le
  after hd hnz d hdd program := alwaysR_after0_chain_block d program hd hnz hdd

end Recursion.Complete

end
