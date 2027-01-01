module

public import Chain.Complete.Needs.ChainProb
public import Chain.Complete.Needs.ChainBlockHit
public import Chain.Complete.Needs.ChainBlockRuns

/-!
# The chain's degenerate events at the block fold and a target

`chainBlock` is the block fold's `ChainFold`.
-/

open LeanPCS

@[expose] public section

namespace Chain.Complete

open Spec Spec.Pi2
open PcsUse (Always FreshBad)
open LeanPcs (PermutationTranscript)
open PcsUse.Honest (AlwaysR alwaysR_bind mergeE)

variable (T : Target)

/-- The staged run's witness has `2^n` words. -/
theorem wOf_size (b : B0) : (wOf T b).size = 2 ^ (instOf T b).circuit.logN :=
  Pi2.Complete.witness_size _ _

/-- The block fold's chain after π1's proof. A chain event is a
capacity collision or a fresh bad answer of the record. -/
theorem alwaysR_after0_chain_block (hF : T.fold = .block) (hd : Deployed T) (hnz : WitnessNonzero T) (b : B0)
    (R : LeanPcs.PermutationTranscript) (hb : PreR T (.ok b) R) :
    AlwaysR (after0 T b) fun r R' ↦
      ChainEv (mergeE r) → PcsUse.CapBad (R ++ R') ∨ FreshBad (rBadB T) (R ++ R') := by
  obtain ⟨hP, hcf, Rc, hpre, hc⟩ := hb.2 b rfl
  have hfacts := hd.facts b.setup
  have hr : (instOf T b).spec.reads = [.hash, .hash, .hash] := hd.reads b.setup.fixed
  have hf : (instOf T b).spec.fold = .block := (hd.fold b.setup.fixed).trans hF
  have hl : (instOf T b).spec.logRow = 5 := (hd.logRow b.setup.fixed).trans (by rw [hF]; rfl)
  have hdg : (VerifierSpec.of (instOf T b).circuit).blockDiagonal = true := by
    have h := hd.blockDiag b.setup.fixed
    rw [hF] at h
    exact h
  have hreads : (readsOf T b).length = 120 := plan_reads_length _ _ (hd.reads b.setup.fixed)
  have hcirc : (instOf T b).circuit = T.circuitAt b.setup.fixed := rfl
  have h16 : minLogStack ≤ (instOf T b).circuit.logN := hfacts.logN_ge
  have h24 : (instOf T b).circuit.logN ≤ 24 := hfacts.logN_le
  have h36 : (instOf T b).circuit.logN ≤ extBasis := by unfold extBasis; omega
  have hv := (pi2Shapes_valid hfacts).1
  refine (alwaysR_after0_block T b hr hf hl hreads (wOf_size T b) hP hcf
    (hnz b.setup.fixed b.publicInput b.proof.stream)).mono fun r R' h hch ↦ ?_
  by_contra hno
  rw [not_or] at hno
  have sub : ∀ e ∈ R', e ∈ R ++ R' := fun _ he ↦ List.mem_append_right _ he
  have hit : HitA (R ++ R') (instOf T b).circuit ∨ HitTB (R ++ R') (instOf T b).circuit ∨
      HitXB (R ++ R') (instOf T b).circuit := by
    rcases h hch with hV | hA
    · exact hitVB_hit hfacts hr hl hdg hno.1 hno.2 (hV.mono sub)
    · exact Or.inl (hA.mono sub)
  rw [hcirc] at hit h16 h36 hv
  rcases hit_bad_block hc (hpre.trans (List.prefix_append _ _)) h16 h36 hv hit with h' | h'
  · exact hno.1 h'
  · exact hno.2 h'

/-- The block fold's chain, `rBadB`, at most `2^159 + 6 |H| + 1`. -/
def chainBlock : ChainFold .block where
  rBad := rBadB
  exp := 159
  mul := 6
  add := 1
  exp_le := le_rfl
  mul_le := le_rfl
  add_le := by norm_num
  card := card_rBadB_le
  after T hF hd hnz := alwaysR_after0_chain_block T hF hd hnz

end Chain.Complete

end
