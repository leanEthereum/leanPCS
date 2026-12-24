-- New here: the honest combined claims' terms are read as the prover writes them (WP-π1c, core fork D4).
module

public import Pi1.Complete.Core.Batch.Good.Combine
public import Pi1.Complete.Core.Batch.Good.Twist
public import Pi1.Complete.Core.Batch.Weights
public import Pi1.Ids.EvalShapes

/-!
# `TermGood` for the combined claims of the relations at `t`

Fork D2's `WeightsOnCube` takes every combined claim's terms `TermGood`. For the claims `combineE` makes of the
relations at `t` (`Pi1.Ids.relsAt`) at a deployment in scope, Flock's point long (`FlockGood`) and `t` off `Z_bad`'s
roots (`(zb D fd).eval t ≠ 0`):

* the only twisted term is Flock's ring-switch term, on `C1`'s `q_flock` at its merged point, which extends Flock's
  point of `11 + h_SHA3` coordinates, `q_flock`'s variables (`relsAt_twist_slots`, `mergedPoint_take`, `qfBlock`);
* a `q_flock` slot term is the constraint relation's, on `C1`, at `y(t)`, its own merged point, of `h_SHA3`
  coordinates, its slot a `SHA3` lane's, below `2^11` (`relsAt_kinds`, `merged_y`, `slotsCheck`):

**`termGood_relsAt`**, and with D2's `weightsOnCube_layoutsOf`, **`weightsOnCube_relsAt`**.
-/

@[expose] public section

namespace Pi1.Complete.Good

open LeanVM.Parameters UniSound Spec Spec.Pi1 Spec.KeccakVm Pi1.Ids Pi1.Sound.Code Pi1.Complete.Weights

/-- **Every term of the relations' combined claims is read as written**, at a deployment whose `SHA3` height is
positive, Flock's point long, `t` off `Z_bad`'s roots. -/
theorem termGood_relsAt (hc : slotsCheck = true) (D : Dep) (hκ : 1 ≤ D.κ) (s : St4) (ch : List E) (fd : Done)
    (t : E) (vals : List E) (ρ : E) (hf : FlockGood D.κ fd) (hz : (zb D fd).eval t ≠ 0) :
    ∀ x ∈ commitments.filterMap (fun c ↦ (combineE (relsAt D s ch fd t vals) c ρ).map (c, ·)),
      ∀ tm ∈ x.2.terms, TermGood x.2 (Pi1.Complete.layoutOf (layoutsOf D.shape) x.1) tm := by
  intro x hx
  obtain ⟨c, -, hcx⟩ := List.mem_filterMap.mp hx
  rcases hcb : combineE (relsAt D s ch fd t vals) c ρ with _ | cb
  · rw [hcb] at hcx; exact absurd hcx (by simp)
  rw [hcb] at hcx
  simp only [Option.map_some, Option.some.injEq] at hcx
  subst hcx
  intro tm htm
  obtain ⟨r, hr, t', ht', hcol, htw, hpt⟩ := combineE_originT _ c ρ cb hcb tm htm
  obtain ⟨hrel, hrc⟩ := List.mem_filter.mp hr
  have hrc' : r.commitment = c := by simpa using hrc
  have hlv : lv (Pi1.Ids.layoutOf D.shape .c1) .qflock = _root_.KeccakVm.kWords + D.κ := by
    simp [lv, (qfBlock D).limbs]
  refine ⟨fun hns htwr ↦ ?_, fun j hj ↦ ?_⟩
  · -- Flock's ring-switch term.
    rcases relsAt_twist_slots hc D s ch fd t vals r hrel with rfl | hts
    · simp only [ringRel, List.mem_singleton] at ht'
      subst ht'
      have hc1 : c = .c1 := hrc'.symm
      subst hc1
      show lv (Pi1.Ids.layoutOf D.shape .c1) tm.1 ≤ _
      rw [hcol, hlv, hpt]
      show _root_.KeccakVm.kWords + D.κ ≤
        (mergedPoint (mine (relsAt D s ch fd t vals) .c1) (flockPointAt D.κ fd)).length
      have htake : (mergedPoint (mine (relsAt D s ch fd t vals) .c1) (flockPointAt D.κ fd)).take
          (flockPointAt D.κ fd).length = flockPointAt D.κ fd := mergedPoint_take (mine (relsAt D s ch fd t vals) .c1) (ringRel D fd) hr
        ⟨.qflock, flockPointAt D.κ fd, ringTwist, 1⟩ (by simp [ringRel])
      have hlen : (flockPointAt D.κ fd).length = _root_.KeccakVm.kWords + D.κ := hf.1
      have := congrArg List.length htake
      rw [List.length_take] at this
      omega
    · have h0 := (hts t' ht').1
      rw [← htw, htwr] at h0
      exact absurd h0 (by decide)
  · -- A `q_flock` slot term.
    rw [hcol] at hj
    obtain ⟨hy, hrc1⟩ := (relsAt_kinds D s ch fd t vals r hrel).2 t' ht' j hj
    have hc1 : c = .c1 := hrc'.symm.trans hrc1
    subst hc1
    have hjlt : j < 2 ^ 11 := by
      rcases relsAt_twist_slots hc D s ch fd t vals r hrel with rfl | hts
      · simp only [ringRel, List.mem_singleton] at ht'
        subst ht'
        cases hj
      · exact (hts t' ht').2 j hj
    have hmy : mergedPoint (mine (relsAt D s ch fd t vals) .c1) t'.point = yOf D.shape t := by
      rw [hy]
      exact merged_y D s ch fd t vals hκ hz ⟨r, hrel, hrc1, t', ht', hy⟩
    have hyl : (yOf D.shape t).length = D.κ := yOf_length D.shape t
    refine ⟨qfOff D.shape, ?_, ?_, ?_⟩
    · show (Pi1.Ids.layoutOf D.shape .c1).limbs .qflock =
        [(0, lv (Pi1.Ids.layoutOf D.shape .c1) .qflock, qfOff D.shape)]
      rw [(qfBlock D).limbs, hlv]
    · show _ ≤ lv (Pi1.Ids.layoutOf D.shape .c1) .qflock
      rw [hpt, hmy, hyl, hlv]
      omega
    · show j < 2 ^ (lv (Pi1.Ids.layoutOf D.shape .c1) .qflock - _)
      rw [hpt, hmy, hyl, hlv, show _root_.KeccakVm.kWords + D.κ - D.κ = 11 by
        simp [_root_.KeccakVm.kWords]]
      exact hjlt

/-- **The weights on the cube**, for the relations' combined claims at a deployment in scope (fork D2's
`WeightsOnCube`, its `TermGood` discharged). -/
theorem weightsOnCube_relsAt (hc : slotsCheck = true) (D : Dep) (hs : D.shape ∈ Security.Pi1.shapes) (s : St4)
    (ch : List E) (fd : Done) (t : E) (vals : List E) (ρ : E) (hf : FlockGood D.κ fd) (hz : (zb D fd).eval t ≠ 0)
    (ringMap : List E) (lambda : E) (stk : Commitment → Array K) :
    WeightsOnCube (commitments.filterMap (fun c ↦ (combineE (relsAt D s ch fd t vals) c ρ).map (c, ·)))
      (layoutsOf D.shape) ringMap lambda stk :=
  weightsOnCube_layoutsOf D.shape hs _ ringMap lambda stk
    (termGood_relsAt hc D (evalShape_of D hs).kappa s ch fd t vals ρ hf hz)

end Pi1.Complete.Good

end

/-- info: 'Pi1.Complete.Good.termGood_relsAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Good.termGood_relsAt

/-- info: 'Pi1.Complete.Good.weightsOnCube_relsAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Good.weightsOnCube_relsAt
