-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Hazard.Nf
public import Pi1.Sound.Code.Link

/-!
# The verifier's prefix as a chain program

The prefix before the merges (`nfRels`) reads and draws π1-rec4's first rounds (`preRounds`: `C1`'s, Flock's,
`C2`'s, the values at `t`; `Pi1.Sound.Code.rounds` without the batch's). **`preProg shape pw`** is that chain
program (`π1`'s zeros, no tail), its result what the merge hazard reads: `t` (`C2`'s round's first challenge) and
Flock's point, read off the rounds before `C2`'s with their roots dropped (`hazardOut`). **`nfRels_obsEq`**: the
prefix, read through `tf` (its `t` and Flock's point), is observationally equal to `runW (preProg shape pw)
(layout shape)` (the first part of `Pi1.Sound.Code.reduce_obsEq_of`).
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

theorem preRounds_eq (shape : Shape) : preRounds shape = ⟨true, shape.heights.length + 1, 3⟩ :: (⟨false, 8, 0⟩ ::
    (List.replicate (14 + kappa shape) ⟨false, 2, 0⟩ ++ ⟨false, 2, 0⟩ :: (List.replicate 11 ⟨false, 2, 0⟩ ++
      ⟨true, Spec.Pi1.kBits + 1, 4⟩ :: ⟨false, valuesCount, 3⟩ :: []))) := by
  rw [preRounds, flockRounds_eq]
  simp

set_option linter.unusedSimpArgs false in
/-- **The prefix runs as its chain program**, read through `tf`: observationally equal to `runW (preProg shape pw)
(layout shape)`, for every lawful monad and permutation. -/
theorem nfRels_obsEq (shape : Shape) (pw : List E) :
    ObsEq (tf <$> nfRels (m := m) shape pw) (runW (preProg shape pw) (layout shape)) := by
  have hc2 := c2Round_eq shape
  unfold nfRels
  simp only [verifyWalked_eq, bind_assoc, map_bind, bind_map_left, map_pure, pure_bind]
  unfold runW
  rw [show (preProg shape pw).rounds = preRounds shape from rfl, preRounds_eq,
    runRoundsW_zeros (preProg shape pw) (prog shape pw) _ rfl, runRoundsW_cons]
  simp only [List.length_nil, bind_assoc]
  -- Round 0: the row counts, `C1`'s root and out-of-domain answer, the wide draw of four.
  refine (countBits_obsEq shape.heights _).trans ?_
  have hr0 : readRound (m := m) (layout shape) 0 ⟨true, shape.heights.length + 1, 3⟩ = (do
      let ints ← shape.heights.mapM fun _ ↦ Channel.nextInteger (S := E) (M := ChannelM m) 4
      let root ← Channel.nextRoot (S := E) (M := ChannelM m)
      let ood ← Channel.nextScalar (S := E) (M := ChannelM m)
      pure ((some root, ints ++ [ood]) : UMsg)) := by
    unfold readRound
    simp [layout, show (0 : Nat) ≠ c2Round shape by omega, nextScalars_zero, nextScalars_succ,
      ← mapM_const_range, map_eq_bind_pure_comp]
  rw [hr0]
  simp only [bind_assoc, pure_bind]
  refine ObsEq.mapM_bind _ _ fun ints hints ↦ ?_
  refine (obsEq_requireZeros_read _ _ zeroBlind_nextRoot _).trans (ObsEq.bind_right _ fun root1 ↦ ?_)
  refine (obsEq_requireZeros_read _ _ zeroBlind_nextScalar _).trans (ObsEq.bind_right _ fun ood1 ↦ ?_)
  have hz0 : (prog shape pw).zeros [] (some root1, ints ++ [ood1]) = countZerosE shape.heights ints := by
    simp [prog, List.take_left' hints]
  rw [hz0]
  refine ObsEq.bind_right _ fun _ ↦ ?_
  rw [layout_draw_zero]
  refine ObsEq.bind_right _ fun bus ↦ ?_
  -- Flock: the skip's round, the zerocheck's, `v_a, v_b`, the lincheck's.
  rw [runRoundsW_cons]
  simp only [List.nil_append, List.length_singleton]
  have hz1 : ∀ msg, (prog shape pw).zeros [((some root1, ints ++ [ood1]), bus)] msg = [] :=
    fun msg ↦ prog_zeros_mid shape pw _ msg (by simp) (by simp; omega)
  rw [readRound_noRoot _ 1 8 0 (layout_plain shape 1 le_rfl (by omega)).1 (layout_plain shape 1 le_rfl (by omega)).2.1]
  simp only [hz1, (layout_plain shape 1 le_rfl (by omega)).2.2, requireZeros_nil]
  simp only [bind_map_left, pure_bind, Draw.run, bind_assoc]
  refine ObsEq.bind_right _ fun coset ↦ ObsEq.bind_right _ fun z ↦ ?_
  rw [runRoundsW_append, runRoundsW_flock shape pw _ _ (by simp) (by simp; omega)]
  simp only [bind_map_left, bind_assoc]
  refine ObsEq.mapM_bind _ _ fun zc hzc ↦ ?_
  simp only [List.length_range] at hzc
  replace hzc : zc.length = 14 + kappa shape := hzc
  rw [runRoundsW_cons]
  have hl4 : ([((some root1, ints ++ [ood1]), bus)] ++ [(((none, coset) : UMsg), [z])] ++
      List.map (fun p ↦ (((none, p.1) : UMsg), [p.2])) zc).length = 16 + kappa shape := by
    simp [hzc]; omega
  have hz4 : ∀ msg, (prog shape pw).zeros ([((some root1, ints ++ [ood1]), bus)] ++ [(((none, coset) : UMsg), [z])] ++
      List.map (fun p ↦ (((none, p.1) : UMsg), [p.2])) zc) msg = [] :=
    fun msg ↦ prog_zeros_mid shape pw _ msg (by omega) (by omega)
  rw [hl4, readRound_noRoot _ _ 2 0 (layout_plain shape _ (by omega) (by omega)).1
    (layout_plain shape _ (by omega) (by omega)).2.1]
  simp only [hz4, (layout_plain shape (16 + kappa shape) (by omega) (by omega)).2.2, requireZeros_nil,
    bind_map_left, pure_bind, Draw.run, bind_assoc]
  refine ObsEq.bind_right _ fun vab ↦ ObsEq.bind_right _ fun alpha ↦ ?_
  rw [runRoundsW_append, runRoundsW_flock shape pw _ _ (by simp) (by simp [hzc]; omega)]
  simp only [bind_map_left, bind_assoc]
  refine ObsEq.mapM_bind _ _ fun lc hlc ↦ ?_
  simp only [List.length_range] at hlc
  -- `C2`'s round: the slices, `C2`'s root and out-of-domain answer, Flock's zero, the wide draw of five.
  rw [runRoundsW_cons]
  have hl1 : ([((some root1, ints ++ [ood1]), bus)] ++ [(((none, coset) : UMsg), [z])] ++
      List.map (fun p ↦ (((none, p.1) : UMsg), [p.2])) zc ++ [(((none, vab) : UMsg), [alpha])] ++
      List.map (fun p ↦ (((none, p.1) : UMsg), [p.2])) lc).length = c2Round shape := by
    simp [hzc, hlc]; omega
  rw [hl1, readRound_root _ _ _ _ (layout_c2 shape).1]
  simp only [(layout_c2 shape).2.1, (layout_c2 shape).2.2, show Spec.Pi1.kBits + 1 - Spec.Pi1.kBits = 1 from rfl,
    show Spec.Pi1.kBits = 64 from rfl, show (64 : Nat) + 1 - 64 = 1 from rfl, nextScalars_one, bind_map_left,
    bind_assoc, pure_bind, Draw.run]
  refine ObsEq.nextScalars_bind 64 fun slices hsl ↦ ?_
  rw [requireZero_bind]
  refine (obsEq_requireZeros_read _ _ zeroBlind_nextRoot _).trans (ObsEq.bind_right _ fun root2 ↦ ?_)
  refine (obsEq_requireZeros_read _ _ zeroBlind_nextScalar _).trans (ObsEq.bind_right _ fun ood2 ↦ ?_)
  have hzf : (prog shape pw).zeros ([((some root1, ints ++ [ood1]), bus)] ++ [(((none, coset) : UMsg), [z])] ++
      List.map (fun p ↦ (((none, p.1) : UMsg), [p.2])) zc ++ [(((none, vab) : UMsg), [alpha])] ++
      List.map (fun p ↦ (((none, p.1) : UMsg), [p.2])) lc) (some root2, slices ++ [ood2]) =
      [flockTermE (shape.heights.getD KeccakVm.opSha3 0) bus[3]! coset z zc vab alpha lc slices] := by
    have hne : c2Round shape ≠ 0 := by omega
    simp only [prog, hl1, hne, ↓reduceIte, List.cons.injEq, and_true]
    rw [List.take_left' (by simpa [Spec.Pi1.kBits] using hsl)]
    have hD : [((some root1, ints ++ [ood1]), bus)] ++ [(((none, coset) : UMsg), [z])] ++
        List.map (fun p ↦ (((none, p.1) : UMsg), [p.2])) zc ++ [(((none, vab) : UMsg), [alpha])] ++
        List.map (fun p ↦ (((none, p.1) : UMsg), [p.2])) lc =
        ((some root1, ints ++ [ood1]), bus) :: (((none, coset) : UMsg), [z]) ::
          (List.map (fun p ↦ (((none, p.1) : UMsg), [p.2])) zc ++ (((none, vab) : UMsg), [alpha]) ::
            (List.map (fun p ↦ (((none, p.1) : UMsg), [p.2])) lc ++ [])) := by simp
    rw [hD, flockZeroE_eq _ _ _ _ _ _ _ (by simpa using hzc) (by simpa using hlc)]
    simp [valsChal, kappa, Function.comp_def]
    rfl
  rw [hzf]
  refine ObsEq.bind_right _ fun _ ↦ ObsEq.bind_right _ fun pointDraw ↦ ?_
  -- The values at `t`, the wide draw of four.
  rw [runRoundsW_cons]
  have hl2 : ([((some root1, ints ++ [ood1]), bus)] ++ [(((none, coset) : UMsg), [z])] ++
      List.map (fun p ↦ (((none, p.1) : UMsg), [p.2])) zc ++ [(((none, vab) : UMsg), [alpha])] ++
      List.map (fun p ↦ (((none, p.1) : UMsg), [p.2])) lc ++ [((some root2, slices ++ [ood2]), pointDraw)]).length =
      c2Round shape + 1 := by
    simp [hzc, hlc]; omega
  rw [hl2, readRound_noRoot _ _ _ _ (layout_vals shape).1 (layout_vals shape).2.1]
  have hz2 : ∀ msg, (prog shape pw).zeros ([((some root1, ints ++ [ood1]), bus)] ++ [(((none, coset) : UMsg), [z])] ++
      List.map (fun p ↦ (((none, p.1) : UMsg), [p.2])) zc ++ [(((none, vab) : UMsg), [alpha])] ++
      List.map (fun p ↦ (((none, p.1) : UMsg), [p.2])) lc ++ [((some root2, slices ++ [ood2]), pointDraw)]) msg = [] :=
    fun msg ↦ prog_zeros_mid shape pw _ msg (by omega) (by omega)
  simp only [hz2, (layout_vals shape).2.2, requireZeros_nil, bind_map_left, pure_bind, Draw.run, bind_assoc]
  refine ObsEq.bind_right _ fun vals ↦ ObsEq.bind_right _ fun late ↦ ?_
  -- No tail; the result.
  simp only [runRoundsW_nil, pure_bind, show (preProg shape pw).tail = 0 from rfl, nextScalars_zero,
    show ∀ d tl, (preProg shape pw).tailZeros d tl = [] from fun _ _ ↦ rfl, requireZeros_nil]
  refine ObsEq.of_eq ?_
  show pure (tf _) = pure (hazardOut shape _)
  congr 1
  set front := [((some root1, ints ++ [ood1]), bus)] ++ [(((none, coset) : UMsg), [z])] ++
      List.map (fun p ↦ (((none, p.1) : UMsg), [p.2])) zc ++ [(((none, vab) : UMsg), [alpha])] ++
      List.map (fun p ↦ (((none, p.1) : UMsg), [p.2])) lc with hfront
  have hfl : front.length = c2Round shape := hl1
  have hd : front ++ [((some root2, slices ++ [ood2]), pointDraw)] ++ [(((none, vals) : UMsg), late)] =
      front ++ (((some root2, slices ++ [ood2]), pointDraw) :: [(((none, vals) : UMsg), late)]) := by simp
  have ht : roundAt (front ++ [((some root2, slices ++ [ood2]), pointDraw)] ++ [(((none, vals) : UMsg), late)])
      (c2Round shape) = ((some root2, slices ++ [ood2]), pointDraw) := by
    rw [hd, roundAt, ← hfl, List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]; rfl
  have htk : (front ++ [((some root2, slices ++ [ood2]), pointDraw)] ++ [(((none, vals) : UMsg), late)]).take
      (c2Round shape) = front := by
    rw [hd, ← hfl, List.take_left]
  have hcl : clearRoots front = ((none, ints ++ [ood1]), bus) :: (((none, coset) : UMsg), [z]) ::
      (List.map (fun p ↦ (((none, p.1) : UMsg), [p.2])) zc ++ (((none, vab) : UMsg), [alpha]) ::
        (List.map (fun p ↦ (((none, p.1) : UMsg), [p.2])) lc ++ [])) := by
    simp [hfront, clearRoots, Function.comp_def]
  have hfp : flockPointE (kappa shape) (clearRoots front) =
      flockOutE (shape.heights.getD KeccakVm.opSha3 0) bus[3]! coset z zc vab alpha lc := by
    rw [hcl, flockPointE_eq _ _ _ _ _ _ _ (by simpa using hzc) (by simpa using hlc)]
    simp [valsChal, Function.comp_def]
    rfl
  unfold hazardOut
  rw [ht, htk, hfp]
  rfl

end Pi1.Hazard

end

/-- info: 'Pi1.Hazard.nfRels_obsEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Hazard.nfRels_obsEq
