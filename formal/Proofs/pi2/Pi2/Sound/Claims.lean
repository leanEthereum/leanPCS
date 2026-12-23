module

public import Pi2.Sound.Core
public import Base.Evm.Words

/-!
# π2's claims as leanPCS's

π2's contract encodes its claims (`Spec.Pi2.claimBytesOf`) as leanPCS's claim bytes (`LeanPcs.claimBytes`) on the
commitment of the root's `40` bytes (`claimBytesOf_eq`); the claims π2's verifier returns have the points of their
stacks' variables (`ValuesFacts`, `SumcheckFacts`), so a declared claim extracted by leanPCS's extractor holds of
words of its stack (`extracted_of`).
-/

@[expose] public section

namespace Pi2.Sound

open Spec LeanVM.Parameters LeanVM.Semantics Spec.Pi2 Pi2.Piop
open Security.Recursion (Setup deployments instanceAt)

theorem length_padded {p : List E} {v : Nat} (h : p.length ≤ v) : (padded p v).length = v := by
  unfold padded
  simp only [List.length_append, List.length_replicate]
  omega

/-- **π2's claim bytes are leanPCS's**, on the commitment of the root's `40` bytes. -/
theorem claimBytesOf_eq {root : Bytes} (hr : root.length = 40) (ood : E) (c : Spec.Pi2.Claim) :
    claimBytesOf root ood c = LeanPcs.claimBytes ⟨c.1.length, Spec.Frame.logInvRate⟩
      ⟨LeanPcs.digestOfBytes root, ood⟩ ⟨⟨c.1.toArray, by simp⟩, c.2⟩ := by
  obtain ⟨pt, v⟩ := c
  simp only [claimBytesOf, LeanPcs.claimBytes, LeanPcs.Commitment.bytes, Base.Evm.digestBytes_digestOfBytes hr,
    List.append_assoc]
  rfl

/-- **A claim's bytes extracted**, its point of a valid stack's variables: words of the stack of which it holds. -/
theorem extracted_of {root : Bytes} (hr : root.length = 40) (ood : E) {c : Spec.Pi2.Claim} {n : Nat}
    (hn : c.1.length = n) (hv : (⟨n, Spec.Frame.logInvRate⟩ : LeanPcs.Shape).Valid) {log : Rpm.Log}
    (h : PcsUse.ClaimExtracted LeanPcs.pcsExtractor log (claimBytesOf root ood c)) :
    ∃ words, LeanPcs.pcsExtractor ⟨n, Spec.Frame.logInvRate⟩ ⟨LeanPcs.digestOfBytes root, ood⟩ log = some words ∧
      Holds words c := by
  obtain ⟨pt, v⟩ := c
  simp only at hn
  subst hn
  rw [claimBytesOf_eq hr] at h
  exact (PcsUse.claimExtracted_claimBytes_iff _ _ hv rfl _ _).mp h

/-! ## The points' lengths -/

theorem length_padded' (p : List E) (v : Nat) : (padded p v).length = max p.length v := by
  unfold padded
  simp only [List.length_append, List.length_replicate]
  omega

theorem quotientPure_length (w : Array E) (alpha t sigmaT den cDen : E) (num1 : E → E → E → E → E) :
    (quotientPure w alpha t sigmaT den cDen num1).1.length = max (w.size - 1 + 4) 16 := by
  unfold quotientPure stackVars
  simp only [length_padded', List.length_append, List.length_map, List.length_range, List.length_cons,
    List.length_nil, minLogStack]
  omega

theorem size_take_le (a : Array E) (n : Nat) : (a.take n).size ≤ n := by simp

theorem witnessByValues_length (a : Array E) (rho : E) (w : Array E) (r mm : Nat) (hr : r ≤ mm)
    (hw : mm ≤ w.size) (h16 : 16 ≤ mm) : (witnessByValues a rho w r mm).1.length = mm := by
  unfold witnessByValues stackVars
  simp only [length_padded', List.length_append, Array.length_toList, List.length_take, List.length_drop,
    minLogStack]
  have := size_take_le ((List.range r).foldl (fun (out : Array E) _ ↦ out.push (out.back! * out.back!)) #[rho]) r
  omega

/-- **D8t's claims have their stacks' variables**: `W`'s and the setup's `m`, `Q`'s `m + 4`. -/
theorem valuesReduced_lengths (spec : VerifierSpec) (head : Head) (a : Array E) (sigmaT rho : E)
    (hr : spec.logRow ≤ spec.logN) (h16 : 16 ≤ spec.logN) :
    (valuesReduced spec head a sigmaT rho).witness.1.length = spec.logN ∧
      (valuesReduced spec head a sigmaT rho).setup.1.length = spec.logN ∧
      (valuesReduced spec head a sigmaT rho).quotient.1.length = spec.logN + 4 := by
  refine ⟨?_, ?_, ?_⟩
  · exact witnessByValues_length _ _ _ _ _ hr (by rw [digits_size]; omega) h16
  · simp only [valuesReduced, stackVars, length_padded', Array.length_toList, List.length_take, digits_size,
      minLogStack]
    omega
  · simp only [valuesReduced, quotientPure_length, digits_size]
    omega

/-- **S32's claims have their stacks' variables.** -/
theorem sumcheckTail_lengths {spec : VerifierSpec} {head : Head} {theta : E} {pointX : Array E} {last g1 g2 : E}
    {red : Reduced} (h : sumcheckTail spec head theta pointX last g1 g2 = some red)
    (hr : 2 * spec.logRow ≤ spec.logN) (h16 : 16 ≤ spec.logN) (hp : pointX.size ≤ 2 * spec.logRow) :
    red.witness.1.length = spec.logN ∧ (∀ c, red.witness2 = some c → c.1.length = spec.logN) ∧
      red.setup.1.length = spec.logN ∧ red.quotient.1.length = spec.logN + 4 := by
  unfold sumcheckTail sumcheckFinish at h
  by_cases hz : (Tail.of spec head pointX g1 g2).solve head.t = 0
  · simp only [hz, ↓reduceIte, reduceCtorEq] at h
  · simp only [hz, ↓reduceIte] at h
    obtain ⟨q, hq, hred⟩ := Option.map_eq_some_iff.mp h
    subst hred
    have hw : (Tail.of spec head pointX g1 g2).at_.w = digits head.t spec.logN := rfl
    have hq' : q = quotientPure (Tail.of spec head pointX g1 g2).at_.w head.alpha head.t
        ((Tail.of spec head pointX g1 g2).solved head.t last) (Tail.of spec head pointX g1 g2).den
        (Tail.of spec head pointX g1 g2).at_.cDen
        (fun z _ _ cH ↦ z * cH * (Tail.of spec head pointX g1 g2).at_.cNum * (Tail.of spec head pointX g1 g2).den +
          theta) := by
      unfold quotientOpt at hq
      split at hq
      · cases hq
      · exact (Option.some.inj hq).symm
    simp only [stackVars, minLogStack]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [length_padded', List.length_append, Tail.of, List.length_take, Array.length_toList,
        List.length_drop]
      omega
    · rintro c hc
      cases hc
      simp only [length_padded', List.length_append, Tail.of, List.length_take, Array.length_toList,
        List.length_drop]
      omega
    · simp only [length_padded', List.length_take, Array.length_toList, hw, digits_size]
      omega
    · rw [hq', quotientPure_length, hw, digits_size]
      omega

end Pi2.Sound

end
