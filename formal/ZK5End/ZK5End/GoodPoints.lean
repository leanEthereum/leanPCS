-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s middle step C1 ≈ C2): the deployed good claim points of `W` and `T` (the layouts'
-- points at data points meeting (N2), `formal/N2Claims`), where the masks are invisible (WP-C's, WP-D's
-- `MasksInvisible`).
import ZK5End.AdaptCutStatic
import PlainZkTable.Theorems
import N2Claims

/-!
# The good claim points and `MasksInvisibleAt`

`AdaptiveSimT`, `AdaptiveSimW2` and `AdaptOne` take a predicate `good` on claim points (the claims the hiding
theorems open); `BadOpen` flags the others. **The deployed ones** are the layouts' claim points at data points meeting
(N2), Theorems 1 and 5's hypothesis:

* **`goodW`** `= LayoutGood wLayout N2W`: `pt = List.ofFn (wLayout.point p)` with `N2W p` (WP-C's (N2));
* **`goodT`** `= LayoutGood tLayout N2T`: `pt = List.ofFn (tLayout.point p)` with `N2T p` (`MaskBad.N2At`).

Every good point is a layout point, where the masks vanish (`MaskHA.wLayout_masksInvisible`,
`MaskKer.masksInvisible`), so **`masksInvisibleAt_W`**, **`masksInvisibleAt_T`** (`masksInvisibleAt_of`, by
`tableEval_ofFn`). **`claims_good`**: the verifier's witness and copy claims (`claimsAt5` at the deployed `logRows`)
are `goodW`, `goodT` for `s ∉ K` (`N2Claims.wN2`, `tN2`, `witness_point`, `copy_point`): `FlagW2`, `FlagT` at these
predicates pay only `s ∈ K` (`2^-128`, `N2Claims.card_s_inK`) and the claim's value or commitment.
-/

open LeanVM.Parameters LeanVM.Protocol PcsQuotient PcsQuotient5 V5zCore
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

/-- **The layout's claim points at data points meeting `N2`.** -/
def LayoutGood (L : V5zCore.Layout) (N2 : (Fin L.dv → E) → Prop) (pt : List E) : Prop :=
  ∃ p : Fin L.dv → E, N2 p ∧ pt = List.ofFn (L.point p)

/-- **The masks are invisible at every layout point** (`MasksInvisible`), so at every good point. -/
theorem masksInvisibleAt_of (L : V5zCore.Layout) (hL : L.MasksInvisible) (N2 : (Fin L.dv → E) → Prop) :
    MasksInvisibleAt L (LayoutGood L N2) := by
  rintro pt r ⟨p, -, rfl⟩
  rw [V5z.MaskUniform.tableEval_ofFn]
  exact hL r p

/-- **`W`'s good claim points**: `wLayout`'s points at data points meeting WP-C's (N2). -/
def goodW : List E → Prop := LayoutGood wLayout PlainZkTable.N2W

/-- **`T`'s good claim points**: `tLayout`'s points at data points meeting `MaskBad.N2At`. -/
def goodT : List E → Prop := LayoutGood tLayout PlainZkTable.N2T

/-- **`W`'s masks are invisible at `W`'s good points.** -/
theorem masksInvisibleAt_W : MasksInvisibleAt wLayout goodW :=
  masksInvisibleAt_of wLayout MaskHA.wLayout_masksInvisible _

/-- **`T`'s masks are invisible at `T`'s good points.** -/
theorem masksInvisibleAt_T : MasksInvisibleAt tLayout goodT :=
  masksInvisibleAt_of tLayout V5zCore.MaskKer.masksInvisible _

open MaskBad in
/-- **The verifier's claims are good for `s ∉ K`**: the witness claim's point is `goodW`, the copy claim's
`goodT` (`claimsAt5` at the deployed `logRows`). -/
theorem claims_good {stmt α s t r vals nU nV claims}
    (h : claimsAt5 PcsQuotient.logRows stmt α s t r vals nU nV = some claims) (hs : ¬ InK K s) :
    goodW claims.witness.point ∧ goodT claims.copy.point := by
  have e2 : cellVars PcsQuotient.logRows = 24 := rfl
  unfold claimsAt5 at h
  dsimp only at h
  simp only [e2, Nat.reduceSub] at h
  split_ifs at h with hd
  obtain rfl := Option.some.inj h
  exact ⟨⟨N2Claims.wData s (conicC05 t s) t, N2Claims.wN2 hs _ _, N2Claims.witness_point s _ _⟩,
    ⟨_, N2Claims.tN2 hs _ _, N2Claims.copy_point s _ _⟩⟩

/-- **The reduction's claims exist only at `1 + t + s ≠ 0`** (v5c: the witness claim's conic point
`c₀ = (t + s)/(1 + t + s)`; `degenerate5` lists `1 + t + s`). -/
theorem claimsAt5_one_add_ne {lr : ℕ} {stmt : Statement} {α s t r : E} {vals : Fin 3 → E} {nU nV : E}
    {claims : Claims} (h : claimsAt5 lr stmt α s t r vals nU nV = some claims) : 1 + t + s ≠ 0 := by
  unfold claimsAt5 at h
  dsimp only at h
  split_ifs at h with hd
  intro h0
  apply hd
  unfold degenerate5
  simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
  left; left
  exact ⟨1 + t + s, by simp, h0⟩

/-- **At `1 + t + s = 0` the reduction has no claims** (`degenerate5`). -/
theorem claimsAt5_eq_none_of {lr : ℕ} {stmt : Statement} {α s t r : E} {vals : Fin 3 → E} {nU nV : E}
    (h : 1 + t + s = 0) : claimsAt5 lr stmt α s t r vals nU nV = none := by
  unfold claimsAt5
  dsimp only
  rw [if_pos]
  unfold degenerate5
  simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
  left; left
  exact ⟨1 + t + s, by simp, h⟩

end

end V5z.StepWT

/-- info: 'V5z.StepWT.masksInvisibleAt_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.masksInvisibleAt_W

/-- info: 'V5z.StepWT.masksInvisibleAt_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.masksInvisibleAt_T

/-- info: 'V5z.StepWT.claimsAt5_one_add_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.claimsAt5_one_add_ne

/-- info: 'V5z.StepWT.claims_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.claims_good
