-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Complete.Glue.Prefix.Form
public import Pi1.Sound.Code.Link

/-!
# The verifier's prefix as a chain program

The prefix before the merges (`nfRels`) reads and draws π1-rec4's first rounds (`preRounds`: `C1`'s, Flock's,
`C2`'s, the values at `t`; `Pi1.Sound.Code.rounds` without the batch's). **`preProg shape pw`** is that chain
program (`π1`'s zeros, no tail), its result what the merge hazard reads: `t` (`C2`'s round's first challenge) and
Flock's point, read off the rounds before `C2`'s with their roots dropped (`hazardOut`). **`nfRels_obsEq`**: the
prefix, read through `tf` (its `t` and Flock's point), is observationally equal to `runW (preProg shape pw)
(layout shape)`, by the front it shares with `Pi1.Sound.Code.reduce_obsEq_of` (`Pi1.Sound.Code.front_obsEq`).
-/

@[expose] public section

namespace Pi1.Hazard

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Semantics UniSound Pi1.Sound.Code Pi1.Flock

/-- **The prefix's rounds**: π1-rec4's up to the values at `t`. -/
def preRounds (shape : Shape) : List Compose.RoundSpec :=
  [⟨true, shape.heights.length + 1, 3⟩] ++ flockRounds shape ++ [⟨true, Spec.Pi1.kBits + 1, 4⟩, ⟨false, valuesCount, 3⟩]

/-- π1-rec4's rounds are `preRounds` followed by the batch's. -/
theorem rounds_eq_pre (shape : Shape) : rounds shape = preRounds shape ++ batchRounds (batchVars shape) := rfl

/-- `preRounds` has `c2Round shape + 2` rounds. -/
theorem length_preRounds (shape : Shape) : (preRounds shape).length = c2Round shape + 2 := by
  simp [preRounds, c2Round]
  omega

/-- A transcript with its roots dropped. -/
def clearRoots (done : Done) : Done := done.map fun x ↦ ((none, x.1.2), x.2)

/-- **What the merge hazard reads of a transcript**: `t`, and Flock's point of the rounds before `C2`'s. -/
def hazardOut (shape : Shape) (done : Done) : E × List E :=
  ((roundAt done (c2Round shape)).2[0]!, flockPointE (kappa shape) (clearRoots (done.take (c2Round shape))))

/-- **The prefix as a chain program**: π1-rec4's rounds up to the values at `t` and their zeros, no tail;
its result `hazardOut`. -/
def preProg (shape : Shape) (pw : List E) : ChainProg (E × List E) where
  rounds := preRounds shape
  zeros := (prog shape pw).zeros
  tail := 0
  tailZeros _ _ := []
  out done _ := hazardOut shape done

/-- **What the merge hazard reads of the prefix's output**: its `t` and Flock's point. -/
def tf (out : RelsOut E) : E × List E := (out.t, out.flockPoint)

/-- The layout fits the prefix's rounds. -/
theorem layout_fits_pre (shape : Shape) : (layout shape).Fits (preRounds shape) := fun j hj ↦ by
  have h := layout_fits shape j (by rw [rounds_eq_pre, List.length_append]; omega)
  simp only [rounds_eq_pre, List.getElem_append_left hj] at h
  exact h

variable {m : Type → Type} [Monad m] [LawfulMonad m]

omit [LawfulMonad m] in
/-- `runRoundsW` reads a chain program only through its zeros. -/
theorem runRoundsW_zeros {α β : Type} (P : ChainProg α) (P' : ChainProg β) (L : Layout) (h : P.zeros = P'.zeros) :
    ∀ (rs : List Compose.RoundSpec) (done : Done), runRoundsW (m := m) P L rs done = runRoundsW P' L rs done
  | [], _ => rfl
  | s :: rs, done => by
    rw [runRoundsW_cons, runRoundsW_cons, h]
    simp only [runRoundsW_zeros P P' L h rs]

/-- The prefix's rounds are the front's, then the values' at `t`. -/
theorem preRounds_eq_front (shape : Shape) : preRounds shape = frontRounds shape ++ [⟨false, valuesCount, 3⟩] := by
  simp [preRounds, frontRounds]

/-- Dropping the roots of the front's transcript leaves the front without `C1`'s root. -/
theorem clearRoots_frontDone (ints : List E) (root1 : Option (E × E)) (ood1 : E) (bus coset : List E) (z : E)
    (zc : List (List E × E)) (vab : List E) (alpha : E) (lc : List (List E × E)) :
    clearRoots (frontDone ints root1 ood1 bus coset z zc vab alpha lc) =
      frontDone ints none ood1 bus coset z zc vab alpha lc := by
  simp [clearRoots, frontDone, Function.comp_def]

/-- **The prefix runs as its chain program**, read through `tf`: observationally equal to `runW (preProg shape pw)
(layout shape)`, for every lawful monad and permutation. -/
theorem nfRels_obsEq (shape : Shape) (pw : List E) :
    ObsEq (tf <$> nfRels (m := m) shape pw) (runW (preProg shape pw) (layout shape)) := by
  unfold nfRels Pi1.Complete.Glue.prefixReads
  simp only [verifyWalked_eq, bind_assoc, map_bind, map_pure, pure_bind]
  unfold runW
  rw [show (preProg shape pw).rounds = preRounds shape from rfl, preRounds_eq_front,
    runRoundsW_zeros (preProg shape pw) (prog shape pw) _ rfl]
  -- The row counts, `C1`, Flock, `C2`.
  apply front_obsEq
  intro ints root1 ood1 bus coset z zc vab alpha lc slices root2 ood2 pointDraw _ hzc hlc _
  have hl1 : (frontDone ints (some root1) ood1 bus coset z zc vab alpha lc).length = c2Round shape :=
    length_frontDone shape hzc hlc
  -- The values at `t`, the wide draw of four; no tail.
  rw [runRoundsW_vals shape pw _ _ (by simp [hl1])]
  simp only [bind_assoc, runRoundsW_nil, pure_bind, show (preProg shape pw).tail = 0 from rfl, nextScalars_zero,
    show ∀ d tl, (preProg shape pw).tailZeros d tl = [] from fun _ _ ↦ rfl, requireZeros_nil]
  refine ObsEq.bind_right _ fun vals ↦ ObsEq.bind_right _ fun late ↦ ObsEq.of_eq ?_
  -- The result: `t` from `C2`'s round, Flock's point from the front.
  show pure (tf _) = pure (hazardOut shape _)
  unfold hazardOut
  rw [List.append_assoc, List.singleton_append, roundAt_frontDone shape hzc hlc, take_frontDone shape hzc hlc,
    clearRoots_frontDone, ← List.append_nil (frontDone ints none ..), flockPointE_frontDone shape hzc hlc]
  rfl
end Pi1.Hazard

end

/-- info: 'Pi1.Hazard.nfRels_obsEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Hazard.nfRels_obsEq
