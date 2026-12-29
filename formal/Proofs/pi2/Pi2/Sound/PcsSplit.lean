module

public import Pi2.Sound.Claims
public import Pi2.Sound.Bound
public import Pi2.Sound.Core
public import PcsUse.Multi
import LeanPcs.OpenPruned
public import LeanPcs.Sound.PcsExtractor

/-!
# leanPCS's break, split

A leanPCS break (`PcsBreak`) is an accepted frame with one of its last three openings (π2's own claims) whose claim
is not extracted (`OpeningsBroken`) or a setup whose honest words are not extracted (`SetupNotExtracted`)
(`pcsBreak_imp`): π2's three declared claims are the last three openings, leanPCS's claims (`claimBytesOf_eq`) of
their stacks' variables (`verifyCore_facts`).
-/

@[expose] public section

namespace Pi2.Sound

open Spec Spec.Field Spec.Pi2 Pi2.Piop
open Security.Recursion (Setup Adversary StreamCells deployments instanceAt)

/-- **The claims of a reduction the verifier read off a chain**: `W`'s and `Q`'s roots of `40` bytes, the points of
their stacks' variables. -/
theorem verifyCore_facts {fold : Fold} {spec : VerifierSpec} (hn : spec.logN = foldLogN fold)
    (hr : spec.logRow = foldLogRow fold) {statement : List E} {s : Bytes} {sts : List Bytes} {R : Reduced}
    (h : verifyCore fold spec statement s sts = some R) :
    R.witnessRoot.length = 40 ∧ R.quotientRoot.length = 40 ∧ R.witness.1.length = spec.logN ∧
      R.setup.1.length = spec.logN ∧ R.quotient.1.length = spec.logN + 4 := by
  unfold verifyCore at h
  split_ifs at h with hlen
  cases fold with
  | values =>
    obtain ⟨vv, hvv, hhead, -⟩ := viewValues_results statement s sts
    simp only [coreOf, coreValues, blocksOf, hvv, Option.bind_some] at h
    split_ifs at h
    cases h
    have hl : s.length = 464 := hlen.symm
    have HF := headFacts statement (s := s) (by omega) vv.head.alpha vv.head.gamma vv.head.t
    rw [← hhead] at HF
    obtain ⟨h1, h2, h3⟩ := valuesReduced_lengths spec vv.head vv.a vv.sigmaT vv.rho
      (by rw [hn, hr]; decide) (by rw [hn]; decide)
    refine ⟨?_, ?_, h1, h2, h3⟩
    · simp only [valuesReduced, HF.wRoot, List.length_append]
      rw [length_slice (by omega) (by omega), length_slice (by omega) (by omega)]
    · simp only [valuesReduced, HF.qRoot, List.length_append]
      rw [length_slice (by omega) (by omega), length_slice (by omega) (by omega)]
  | block =>
    obtain ⟨bv, hbv, hhead⟩ := viewBlock_results statement s sts
    simp only [coreOf, coreBlock, blocksOf, hbv, Option.bind_some] at h
    have hl : s.length = 728 := hlen.symm
    have HF := headFacts statement (s := s) (by omega) bv.head.alpha bv.head.gamma bv.head.t
    rw [← hhead] at HF
    obtain ⟨-, hwr, -, hqr, -⟩ := blockTail_head h
    obtain ⟨h1, h2, h3⟩ := blockTail_lengths h (by rw [hn, hr]; decide) (by rw [hn]; decide)
    refine ⟨?_, ?_, h1, h2, h3⟩
    · rw [hwr, HF.wRoot, List.length_append, length_slice (by omega) (by omega),
        length_slice (by omega) (by omega)]
    · rw [hqr, HF.qRoot, List.length_append, length_slice (by omega) (by omega),
        length_slice (by omega) (by omega)]

/-- An accepted frame with one of its last three openings whose claim leanPCS's extractor does not extract. -/
def OpeningsBroken (d : Spec.Recursion.Deployment) (o : OutcomeF) : Prop :=
  o.coarse.accepted d = true ∧ ∃ op ∈ o.attempt.openings.drop (o.attempt.openings.length - 3),
    ¬ PcsUse.ClaimExtracted LeanPcs.pcsExtractor o.log op.1

/-- The setup's honest words are not what leanPCS's extractor reads under its commitment. -/
def SetupNotExtracted (d : Spec.Recursion.Deployment) (o : OutcomeF) : Prop :=
  ∃ st, o.setup = some st ∧ LeanPcs.pcsExtractor (instanceAt d st).circuit.setupShape (instanceAt d st).setup o.log ≠
    some (setupWords (instanceAt d st).circuit)

/-- The shapes of `W`'s and `Q`'s commitments are valid at either fold. -/
theorem valid_fold (fold : Fold) : (⟨foldLogN fold, Spec.Frame.logInvRate⟩ : Spec.LeanPcs.Shape).Valid ∧
    (⟨foldLogN fold + 4, Spec.Frame.logInvRate⟩ : Spec.LeanPcs.Shape).Valid := by
  cases fold <;> decide

/-- **A leanPCS break is one of the two events.** -/
theorem pcsBreak_imp {fold : Fold} {cells : StreamCells} {bad : BadSets} (alg : Algebra fold cells bad)
    {d : Spec.Recursion.Deployment} (hd : d ∈ deployments fold) {o : OutcomeF}
    (h : PcsBreak LeanPcs.pcsExtractor fold d o) : OpeningsBroken d o ∨ SetupNotExtracted d o := by
  obtain ⟨hacc, v, hv, hdecl, hnc⟩ := h
  by_contra hno
  simp only [not_or] at hno
  obtain ⟨hA, hB⟩ := hno
  have hv' := hv
  obtain ⟨hs, -, -, -, -, -, -, hcore, -, -⟩ := hv'
  have hn : (instanceAt d v.st).spec.logN = foldLogN fold := alg.hLogN d hd v.st
  obtain ⟨hwr, hqr, hlw, hls, hlq⟩ := verifyCore_facts hn (alg.shaped hd v.st).hLogRow hcore
  have hcl : (instanceAt d v.st).claims v.reduced =
      [claimBytesOf v.reduced.witnessRoot v.reduced.witnessOod v.reduced.witness,
        claimBytesOf (Spec.LeanPcs.digestBytes (instanceAt d v.st).setup.root) (instanceAt d v.st).setup.oodValue
          v.reduced.setup,
        claimBytesOf v.reduced.quotientRoot v.reduced.quotientOod v.reduced.quotient] := by
    simp [Instance.claims, alg.hCalls d hd v.st]
  have hext : ∀ c ∈ (instanceAt d v.st).claims v.reduced, PcsUse.ClaimExtracted LeanPcs.pcsExtractor o.log c := by
    intro c hc
    have h3 : ((instanceAt d v.st).claims v.reduced).length = 3 := by rw [hcl]; rfl
    rw [← hdecl, h3] at hc
    change c ∈ (o.attempt.openings.map Prod.fst).drop ((o.attempt.openings.map Prod.fst).length - 3) at hc
    rw [List.length_map, ← List.map_drop] at hc
    obtain ⟨op, hop, rfl⟩ := List.mem_map.mp hc
    by_contra hne
    exact hA ⟨hacc, op, hop, hne⟩
  have hN : (instanceAt d v.st).circuit.logN = foldLogN fold := hn
  have hvW := (valid_fold fold).1
  have hvQ := (valid_fold fold).2
  have hshW : (instanceAt d v.st).circuit.witnessShape = ⟨foldLogN fold, Spec.Frame.logInvRate⟩ := by
    simp only [Circuit.witnessShape, stackVars, hN, minLogStack]
    cases fold <;> rfl
  have hshS : (instanceAt d v.st).circuit.setupShape = ⟨foldLogN fold, Spec.Frame.logInvRate⟩ := by
    simp only [Circuit.setupShape, stackVars, hN, minLogStack]
    cases fold <;> rfl
  have hshQ : quotientShape (instanceAt d v.st).circuit = ⟨foldLogN fold + 4, Spec.Frame.logInvRate⟩ := by
    simp only [quotientShape, stackVars, hN, minLogStack]
    cases fold <;> rfl
  have hlW : v.reduced.witness.1.length = (instanceAt d v.st).circuit.witnessShape.n := by
    rw [hlw, hn, hshW]
  have hlS : v.reduced.setup.1.length = (instanceAt d v.st).circuit.setupShape.n := by
    rw [hls, hn, hshS]
  have hlQ : v.reduced.quotient.1.length = (quotientShape (instanceAt d v.st).circuit).n := by
    rw [hlq, hn, hshQ]
  have vW : (⟨(instanceAt d v.st).circuit.witnessShape.n, Spec.Frame.logInvRate⟩ : Spec.LeanPcs.Shape).Valid := by
    rw [hshW]; exact hvW
  have vS : (⟨(instanceAt d v.st).circuit.setupShape.n, Spec.Frame.logInvRate⟩ : Spec.LeanPcs.Shape).Valid := by
    rw [hshS]; exact hvW
  have vQ : (⟨(quotientShape (instanceAt d v.st).circuit).n, Spec.Frame.logInvRate⟩ : Spec.LeanPcs.Shape).Valid := by
    rw [hshQ]; exact hvQ
  obtain ⟨W, hW, hhW⟩ := extracted_of hwr v.reduced.witnessOod hlW vW (hext _ (by rw [hcl]; simp))
  obtain ⟨S, hS, hhS⟩ :=
      extracted_of (LeanPcs.digestBytes_length (instanceAt d v.st).setup.root) (instanceAt d v.st).setup.oodValue hlS vS
      (hext _ (by rw [hcl]; simp))
  obtain ⟨Q, hQ, hhQ⟩ := extracted_of hqr v.reduced.quotientOod hlQ vQ (hext _ (by rw [hcl]; simp))
  rw [LeanPcs.digestOfBytes_digestBytes] at hS
  have hSw : LeanPcs.pcsExtractor (instanceAt d v.st).circuit.setupShape (instanceAt d v.st).setup o.log =
      some (setupWords (instanceAt d v.st).circuit) := by
    by_contra hne
    exact hB ⟨v.st, hs, hne⟩
  have hSe : S = setupWords (instanceAt d v.st).circuit := Option.some.inj (hS.symm.trans hSw)
  subst hSe
  exact hnc ⟨W, Q, hW, hQ, hhW, hhS, hhQ⟩

end Pi2.Sound

end
