-- New here: π1-rec4's three honest openings, each refused at most with leanPCS's completeness bound.
module

public import Pi1.Complete.Games
public import Pi1.Complete.Shapes

/-!
# The three openings

**`openingBounds_of`**: given what the run needs of its phases (`PhaseFacts Cf Cb Cs Cc`: the writer's calls before
and after `C2`'s commitment, the seed's, and `C2`'s commitment's and opening's, together at most `2^40`), each of
`C1`'s, `C2`'s and the setup's openings is refused with probability at most leanPCS's
`completenessBound (Q + proverCalls Cf Cb Cs Cc)` (`Pr_refused0_le`, `Pr_refused1_le`, `Pr_refused2_le`), the calls
of the setup's and `C1`'s commitments and `C1`'s opening evaluated at the reference shapes (`shapes_facts`).
-/

@[expose] public section

namespace Pi1.Complete

open Spec Spec.Pi1 Spec.Pi1.Prover Security.Pi1 LeanPcs.Zk.Masked.Calls

/-- **The honest run's calls before an opening**: the setup's and `C1`'s commitments (`2^25` each; the setup's twice,
by the setup and by the prover), the seed's, the writer's, `C2`'s commitment and opening (`Cc` each), `C1`'s opening
(`2^31`). -/
def proverCalls (Cf Cb Cs Cc : Nat) : Nat := 3 * 2 ^ 25 + Cs + Cf + 2 * Cc + Cb + 2 ^ 31

/-- `completenessBound` is monotone. -/
theorem completenessBound_mono {a b : Nat} (h : a ≤ b) : LeanPcs.completenessBound a ≤ LeanPcs.completenessBound b := by
  unfold LeanPcs.completenessBound
  have h' : (a : ℚ) ≤ b := by exact_mod_cast h
  gcongr

/-- **Each opening is refused with probability at most leanPCS's completeness bound** at the adversary's calls and
`proverCalls`. -/
theorem openingBounds_of {Cf Cb Cs Cc : Nat} (hF : PhaseFacts Cf Cb Cs Cc) (hC : Cf + Cb + Cs + Cc ≤ 2 ^ 40) :
    OpeningBounds (proverCalls Cf Cb Cs Cc) := by
  intro deployment hd adversary Q hQ hQs k
  obtain ⟨hv1, hvf, hcs, hc1, ho1⟩ := shapes_facts _ hd
  unfold proverCalls
  fin_cases k
  · exact (Pr_refused0_le hF deployment hd hv1 adversary Q hQ (by omega)).trans (completenessBound_mono (by omega))
  · exact (Pr_refused1_le hF deployment hd hv1 adversary Q hQ (by omega)).trans (completenessBound_mono (by omega))
  · exact (Pr_refused2_le hF deployment hd hv1 hvf adversary Q hQ (by omega)).trans
      (completenessBound_mono (by omega))

end Pi1.Complete

/-- info: 'Pi1.Complete.openingBounds_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.openingBounds_of

end
