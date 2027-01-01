module

public import Chain.Sound.Bound
public import Pi2.Sound.PcsSplit

/-!
# leanPCS's break on a target, split

This file generalizes `Pi2.Sound.PcsSplit` to a target. A leanPCS break is an accepted frame with one of its last three
openings not extracted (`OpeningsBroken`) or a setup whose honest words are not extracted (`SetupNotExtracted`)
(`pcsBreak_imp`).
-/

open LeanPCS

@[expose] public section

namespace Chain.Target

open Spec Spec.Field Spec.Pi2 Pi2.Piop Pi2.Sound

variable (T : Target)

/-- An accepted frame has one of its last three openings whose claim leanPCS's extractor does not extract. -/
def OpeningsBroken (o : OutcomeF) : Prop :=
  T.accepted o.coarse = true ∧ ∃ op ∈ o.attempt.openings.drop (o.attempt.openings.length - 3),
    ¬ PcsUse.ClaimExtracted LeanPcs.pcsExtractor o.log op.1

/-- The setup's honest words are not what leanPCS's extractor reads under its commitment. -/
def SetupNotExtracted (o : OutcomeF) : Prop :=
  ∃ st, o.setup = some st ∧ LeanPcs.pcsExtractor (T.instanceAt st).circuit.setupShape (T.instanceAt st).setup o.log ≠
    some (setupWords (T.instanceAt st).circuit)

variable {T}

/-- A leanPCS break is one of the two events. -/
theorem pcsBreak_imp {bad : BadSets} (alg : T.Algebra bad) {o : OutcomeF} (h : T.PcsBreak LeanPcs.pcsExtractor o) :
    T.OpeningsBroken o ∨ T.SetupNotExtracted o := by
  obtain ⟨hacc, v, hv, hdecl, hnc⟩ := h
  by_contra hno
  simp only [not_or] at hno
  obtain ⟨hA, hB⟩ := hno
  have hv' := hv
  obtain ⟨hs, -, -, -, -, -, -, hcore, -, -⟩ := hv'
  have hn : (T.instanceAt v.st).spec.logN = foldLogN T.fold := alg.hLogN v.st
  obtain ⟨hwr, hqr, hlw, hls, hlq⟩ := verifyCore_facts hn (alg.shaped v.st).hLogRow hcore
  have hcl : (T.instanceAt v.st).claims v.reduced =
      [claimBytesOf v.reduced.witnessRoot v.reduced.witness,
        claimBytesOf (Spec.LeanPcs.digestBytes (T.instanceAt v.st).setup.root) v.reduced.setup,
        claimBytesOf v.reduced.quotientRoot v.reduced.quotient] := by
    simp [Instance.claims, alg.hCalls v.st]
  have hext : ∀ c ∈ (T.instanceAt v.st).claims v.reduced, PcsUse.ClaimExtracted LeanPcs.pcsExtractor o.log c := by
    intro c hc
    have h3 : ((T.instanceAt v.st).claims v.reduced).length = 3 := by rw [hcl]; rfl
    rw [← hdecl, h3] at hc
    change c ∈ (o.attempt.openings.map Prod.fst).drop ((o.attempt.openings.map Prod.fst).length - 3) at hc
    rw [List.length_map, ← List.map_drop] at hc
    obtain ⟨op, hop, rfl⟩ := List.mem_map.mp hc
    by_contra hne
    exact hA ⟨hacc, op, hop, hne⟩
  have hN : (T.instanceAt v.st).circuit.logN = foldLogN T.fold := hn
  have hvW := (valid_fold T.fold).1
  have hvQ := (valid_fold T.fold).2
  have hshW : (T.instanceAt v.st).circuit.witnessShape = ⟨foldLogN T.fold, Spec.Frame.logInvRate⟩ := by
    simp only [Circuit.witnessShape, stackVars, hN, minLogStack]
    cases T.fold <;> rfl
  have hshS : (T.instanceAt v.st).circuit.setupShape = ⟨foldLogN T.fold, Spec.Frame.logInvRate⟩ := by
    simp only [Circuit.setupShape, stackVars, hN, minLogStack]
    cases T.fold <;> rfl
  have hshQ : quotientShape (T.instanceAt v.st).circuit = ⟨foldLogN T.fold + 4, Spec.Frame.logInvRate⟩ := by
    simp only [quotientShape, stackVars, hN, minLogStack]
    cases T.fold <;> rfl
  have hlW : v.reduced.witness.1.length = (T.instanceAt v.st).circuit.witnessShape.n := by
    rw [hlw, hn, hshW]
  have hlS : v.reduced.setup.1.length = (T.instanceAt v.st).circuit.setupShape.n := by
    rw [hls, hn, hshS]
  have hlQ : v.reduced.quotient.1.length = (quotientShape (T.instanceAt v.st).circuit).n := by
    rw [hlq, hn, hshQ]
  have vW : (⟨(T.instanceAt v.st).circuit.witnessShape.n, Spec.Frame.logInvRate⟩ : Spec.LeanPcs.Shape).Valid := by
    rw [hshW]; exact hvW
  have vS : (⟨(T.instanceAt v.st).circuit.setupShape.n, Spec.Frame.logInvRate⟩ : Spec.LeanPcs.Shape).Valid := by
    rw [hshS]; exact hvW
  have vQ : (⟨(quotientShape (T.instanceAt v.st).circuit).n, Spec.Frame.logInvRate⟩ : Spec.LeanPcs.Shape).Valid := by
    rw [hshQ]; exact hvQ
  obtain ⟨W, hW, hhW⟩ := extracted_of hwr hlW vW (hext _ (by rw [hcl]; simp))
  obtain ⟨S, hS, hhS⟩ :=
      extracted_of (LeanPcs.digestBytes_length (T.instanceAt v.st).setup.root) hlS vS (hext _ (by rw [hcl]; simp))
  obtain ⟨Q, hQ, hhQ⟩ := extracted_of hqr hlQ vQ (hext _ (by rw [hcl]; simp))
  rw [LeanPcs.digestOfBytes_digestBytes] at hS
  have hSw : LeanPcs.pcsExtractor (T.instanceAt v.st).circuit.setupShape (T.instanceAt v.st).setup o.log =
      some (setupWords (T.instanceAt v.st).circuit) := by
    by_contra hne
    exact hB ⟨v.st, hs, hne⟩
  have hSe : S = setupWords (T.instanceAt v.st).circuit := Option.some.inj (hS.symm.trans hSw)
  subst hSe
  exact hnc ⟨W, Q, hW, hQ, hhW, hhS, hhQ⟩

end Chain.Target

end
