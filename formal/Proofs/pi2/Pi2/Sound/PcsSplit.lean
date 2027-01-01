module

public import Pi2.Sound.Claims
public import Pi2.Sound.Bound
public import Pi2.Sound.Core
public import PcsUse.Multi
import LeanPcs.OpenPruned
public import LeanPcs.Sound.PcsExtractor

/-!
# The claims a verified reduction declares

π2's three declared claims are leanPCS's claims (`claimBytesOf_eq`) of `W`'s and `Q`'s roots of `40` bytes at their
stacks' variables (`verifyCore_facts`); the fold's shapes are valid (`valid_fold`).
-/

@[expose] public section

namespace Pi2.Sound

open Spec LeanVM.Parameters Spec.Pi2 Pi2.Piop
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Security.Recursion (Setup Adversary)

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
    have hl : s.length = 416 := hlen.symm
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
    have hl : s.length = 680 := hlen.symm
    have HF := headFacts statement (s := s) (by omega) bv.head.alpha bv.head.gamma bv.head.t
    rw [← hhead] at HF
    obtain ⟨-, hwr, hqr⟩ := blockTail_head h
    obtain ⟨h1, h2, h3⟩ := blockTail_lengths h (by rw [hn, hr]; decide) (by rw [hn]; decide)
    refine ⟨?_, ?_, h1, h2, h3⟩
    · rw [hwr, HF.wRoot, List.length_append, length_slice (by omega) (by omega),
        length_slice (by omega) (by omega)]
    · rw [hqr, HF.qRoot, List.length_append, length_slice (by omega) (by omega),
        length_slice (by omega) (by omega)]

/-- The shapes of `W`'s and `Q`'s commitments are valid at either fold. -/
theorem valid_fold (fold : Fold) : (⟨foldLogN fold⟩ : Spec.LeanPcs.Shape).Valid ∧
    (⟨foldLogN fold + 4⟩ : Spec.LeanPcs.Shape).Valid := by
  cases fold <;> decide

end Pi2.Sound

end
