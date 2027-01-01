module

public import Chain.Sound.Core

/-!
# π2 failing on a target, off two events

This file generalizes `Pi2.Sound.Bound` to a target. π2 failing is a leanPCS break or a challenge in its bad set
(`fails_imp`).
-/

open LeanPCS

@[expose] public section

namespace Chain.Target

open Spec Spec.Pi2 Pi2.Sound

variable {T : Target}

/-- On an outcome whose reads are the verifier's, π2 failing is one of the two events. -/
theorem fails_imp {bad : BadSets} (alg : T.Algebra bad) {o : OutcomeF} (hok : T.ReadsOk o)
    (h : T.Pi2Fails LeanPcs.pcsExtractor o.coarse) :
    T.PcsBreak LeanPcs.pcsExtractor o ∨ T.ChainHit LeanPcs.pcsExtractor bad o := by
  obtain ⟨hacc, ⟨st, R, hst, hR, hdecl⟩, hng⟩ := h
  obtain ⟨v, hv⟩ := viewed_of_accepted hacc hok
  have hv' := hv
  obtain ⟨hs, -, -, -, hreads, -⟩ := hv'
  have hst' : st = v.st := by
    have : o.coarse.setup = some v.st := hs
    rw [hst] at this
    exact Option.some.inj this
  have hR' : R = v.reduced := by
    have : o.coarse.reduced = some v.reduced := by
      simp [OutcomeF.coarse, TraceOutcome.reduced, hreads, ReadsF.coarse]
    rw [hR] at this
    exact Option.some.inj this
  subst hst' hR'
  by_cases hc : T.ClaimsHold LeanPcs.pcsExtractor o.log v
  · right
    by_contra hnc
    refine hng (good_of alg hv hc fun W Q hW hQ hb ↦ hnc ⟨hacc, v, W, Q, hv, hW, hQ, hb⟩)
  · exact Or.inl ⟨hacc, v, hv, hdecl, hc⟩

end Chain.Target

end
