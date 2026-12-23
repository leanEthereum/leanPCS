module

public import Pi2.Sound.Claims
public import Pi2.Sound.Bound

/-!
# leanPCS's break, split

A leanPCS break (`PcsBreak`) is an accepted frame with an opening whose claim is not extracted (`OpeningsBroken`) or
a setup whose honest words are not extracted (`SetupNotExtracted`) (`pcsBreak_imp`): π2's declared claims are among
the openings, leanPCS's claims (`claimBytesOf_eq`) of their stacks' variables (`verifyCore_facts`).
-/

@[expose] public section

namespace Pi2.Sound

open Spec LeanVM.Parameters LeanVM.Semantics Spec.Pi2 Pi2.Piop
open Security.Recursion (Setup Adversary StreamCells deployments instanceAt)

theorem roundStep_size (vars round : Nat) (st : RoundState) (msg : E × E) (x : E) :
    (roundStep vars round st msg x).2.2.size = st.2.2.size := by
  simp [roundStep]

theorem roundsPure_size (vars : Nat) (first : List E) (msgs : List (E × E)) (xs : List E) :
    (roundsPure vars first msgs xs).2.2.size = vars := by
  unfold roundsPure
  suffices h : ∀ (l : List Nat) (st : RoundState), st.2.2.size = vars →
      (l.foldl (fun st round ↦ roundStep vars round st
        (if round > 0 then msgs.getD (round - 1) (0, 0) else (0, 0)) (xs.getD round 0)) st).2.2.size = vars from
    h _ _ (by simp [initState])
  intro l
  induction l with
  | nil => exact fun _ h ↦ h
  | cons a l ih => exact fun st h ↦ ih _ (by rw [roundStep_size, h])

/-- **The claims of a reduction the verifier read off a chain**: `W`'s and `Q`'s roots of `40` bytes, the points of
their stacks' variables. -/
theorem verifyCore_facts {fold : Fold} {spec : VerifierSpec} (hn : spec.logN = foldLogN fold)
    (hr : spec.logRow = foldLogRow fold) {statement : List E} {s : Bytes} {sts : List Bytes} {R : Reduced}
    (h : verifyCore fold spec statement s sts = some R) :
    R.witnessRoot.length = 40 ∧ R.quotientRoot.length = 40 ∧ R.witness.1.length = spec.logN ∧
      (∀ c, R.witness2 = some c → c.1.length = spec.logN) ∧ R.setup.1.length = spec.logN ∧
      R.quotient.1.length = spec.logN + 4 := by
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
    refine ⟨?_, ?_, h1, fun c hc ↦ by simp [valuesReduced] at hc, h2, h3⟩
    · simp only [valuesReduced, HF.wRoot, List.length_append]
      rw [length_slice (by omega) (by omega), length_slice (by omega) (by omega)]
    · simp only [valuesReduced, HF.qRoot, List.length_append]
      rw [length_slice (by omega) (by omega), length_slice (by omega) (by omega)]
  | sumcheck =>
    obtain ⟨sv, hsv, hhead, -, -, -⟩ := viewSumcheck_results statement s sts
    simp only [coreOf, coreSumcheck, blocksOf, tailOf, hsv, Option.bind_some] at h
    have hl : s.length = 800 := hlen.symm
    have HF := headFacts statement (s := s) (by omega) sv.head.alpha sv.head.gamma sv.head.t
    rw [← hhead] at HF
    obtain ⟨-, hwr, -, hqr, -⟩ := sumcheckTail_head h
    obtain ⟨h1, h2, h3, h4⟩ := sumcheckTail_lengths h (by rw [hn, hr]; decide) (by rw [hn]; decide)
      (by rw [roundsPure_size, hr]; rfl)
    refine ⟨?_, ?_, h1, h2, h3, h4⟩
    · rw [hwr, HF.wRoot, List.length_append, length_slice (by omega) (by omega),
        length_slice (by omega) (by omega)]
    · rw [hqr, HF.qRoot, List.length_append, length_slice (by omega) (by omega),
        length_slice (by omega) (by omega)]

/-- An accepted frame with an opening whose claim leanPCS's extractor does not extract. -/
def OpeningsBroken (d : Spec.Recursion.Deployment) (o : OutcomeF) : Prop :=
  o.coarse.accepted d = true ∧ ∃ op ∈ o.attempt.openings, ¬ PcsUse.ClaimExtracted LeanPcs.pcsExtractor o.log op.1

/-- The setup's honest words are not what leanPCS's extractor reads under its commitment. -/
def SetupNotExtracted (d : Spec.Recursion.Deployment) (o : OutcomeF) : Prop :=
  ∃ st, o.setup = some st ∧ LeanPcs.pcsExtractor (instanceAt d st).circuit.setupShape (instanceAt d st).setup o.log ≠
    some (setupWords (instanceAt d st).circuit)

theorem valid_fold (fold : Fold) : (⟨foldLogN fold, Spec.Frame.logInvRate⟩ : LeanPcs.Shape).Valid ∧
    (⟨foldLogN fold + 4, Spec.Frame.logInvRate⟩ : LeanPcs.Shape).Valid := by
  cases fold <;> decide

/-- **A leanPCS break is one of the two events.** -/
theorem pcsBreak_imp {fold : Fold} {cells : StreamCells} {bad : BadSets} (alg : Algebra fold cells bad)
    {d : Spec.Recursion.Deployment} (hd : d ∈ deployments fold) {o : OutcomeF}
    (h : PcsBreak LeanPcs.pcsExtractor fold d o) : OpeningsBroken d o ∨ SetupNotExtracted d o := by
  obtain ⟨hacc, v, hv, hdecl, hnc⟩ := h
  by_contra hno
  simp only [not_or] at hno
  obtain ⟨hA, hB⟩ := hno
  have hext : ∀ c ∈ (instanceAt d v.st).claims v.reduced, PcsUse.ClaimExtracted LeanPcs.pcsExtractor o.log c := by
    intro c hc
    rw [← hdecl] at hc
    obtain ⟨op, hop, rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop hc)
    by_contra hne
    exact hA ⟨hacc, op, hop, hne⟩
  have hv' := hv
  obtain ⟨hs, -, -, -, -, -, -, hcore, -, -⟩ := hv'
  have hn : (instanceAt d v.st).spec.logN = foldLogN fold := alg.hLogN d hd v.st
  obtain ⟨hwr, hqr, hlw, hlw2, hls, hlq⟩ := verifyCore_facts hn (alg.shaped hd v.st).hLogRow hcore
  have hcl : (instanceAt d v.st).claims v.reduced =
      [claimBytesOf v.reduced.witnessRoot v.reduced.witnessOod v.reduced.witness,
        claimBytesOf (LeanPcs.digestBytes (instanceAt d v.st).setup.root) (instanceAt d v.st).setup.oodValue
          v.reduced.setup,
        claimBytesOf v.reduced.quotientRoot v.reduced.quotientOod v.reduced.quotient] ++
      (v.reduced.witness2.map fun c ↦ claimBytesOf v.reduced.witnessRoot v.reduced.witnessOod c).toList := by
    simp [Instance.claims, alg.hCalls d hd v.st]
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
  have vW : (⟨(instanceAt d v.st).circuit.witnessShape.n, Spec.Frame.logInvRate⟩ : LeanPcs.Shape).Valid := by
    rw [hshW]; exact hvW
  have vS : (⟨(instanceAt d v.st).circuit.setupShape.n, Spec.Frame.logInvRate⟩ : LeanPcs.Shape).Valid := by
    rw [hshS]; exact hvW
  have vQ : (⟨(quotientShape (instanceAt d v.st).circuit).n, Spec.Frame.logInvRate⟩ : LeanPcs.Shape).Valid := by
    rw [hshQ]; exact hvQ
  obtain ⟨W, hW, hhW⟩ := extracted_of hwr v.reduced.witnessOod hlW vW (hext _ (by rw [hcl]; simp))
  obtain ⟨S, hS, hhS⟩ := extracted_of (LeanPcs.digestBytes_length (instanceAt d v.st).setup.root) (instanceAt d v.st).setup.oodValue hlS vS (hext _ (by rw [hcl]; simp))
  obtain ⟨Q, hQ, hhQ⟩ := extracted_of hqr v.reduced.quotientOod hlQ vQ (hext _ (by rw [hcl]; simp))
  rw [LeanPcs.digestOfBytes_digestBytes] at hS
  have hSw : LeanPcs.pcsExtractor (instanceAt d v.st).circuit.setupShape (instanceAt d v.st).setup o.log =
      some (setupWords (instanceAt d v.st).circuit) := by
    by_contra hne
    exact hB ⟨v.st, hs, hne⟩
  have hSe : S = setupWords (instanceAt d v.st).circuit := Option.some.inj (hS.symm.trans hSw)
  subst hSe
  refine hnc ⟨W, Q, hW, hQ, hhW, fun c hc ↦ ?_, hhS, hhQ⟩
  obtain ⟨W', hW', hhW'⟩ := extracted_of hwr v.reduced.witnessOod (by rw [hlw2 c hc, hn, hshW]) vW
    (hext _ (by rw [hcl, hc]; simp))
  have : W' = W := Option.some.inj (hW'.symm.trans hW)
  rw [← this]
  exact hhW' 

end Pi2.Sound

end
