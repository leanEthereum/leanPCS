-- New here: the block witness `z` (`Spec.Pi1.FlockBlock.blockWords`) read word by word.
module

public import Pi1.Complete.Core.Flock.Witness.AB
public import Pi1.Complete.Core.Trace.Copies.Block

/-!
# The block witness, word by word

`blockWords input` (`build_block_witness`'s `z`): round `j`'s products `t_j` at `tWord j l` (`blockWords_t`), the state
`A_{j-1}` before round `j` (`stateAt input j`, `A_{-1}` the input) at `stateWord (j − 1) l` (`blockWords_state`),
and `0` at every word neither a port word of a constant or lin-id row nor a round's (`blockWords_zero`).
-/

@[expose] public section

namespace Pi1.Complete.FlockWitness

open LeanVM.Parameters LeanVM.Semantics Spec.Pi1.FlockBlock Spec.Pi1.Keccak Pi1.Complete.Core.Trace.Copies

/-- **The state before round `j`**: the input after `j` rounds. -/
def stateAt (input : Array UInt64) (j : ℕ) : Array UInt64 := (List.range j).foldl (fun s k ↦ (round s k).2.2) input

/-- `stateAt` at `j + 1` is round `j`'s output. -/
theorem stateAt_succ (input : Array UInt64) (j : ℕ) : stateAt input (j + 1) = (round (stateAt input j) j).2.2 := by
  simp only [stateAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-! ## The writes -/

theorem write2_size' (f1 : ℕ → ℕ) (g1 : ℕ → UInt64) (f2 : ℕ → ℕ) (g2 : ℕ → UInt64) (z : Array UInt64) (i : ℕ) :
    (write2 f1 g1 f2 g2 z i).size = z.size := by
  simp [write2]

theorem write1_ne (f : ℕ → ℕ) (g : ℕ → UInt64) (z : Array UInt64) (i w : ℕ) (h : f i ≠ w) :
    (write1 f g z i)[w]? = z[w]? := set!_other _ _ h

theorem write2_ne (f1 : ℕ → ℕ) (g1 : ℕ → UInt64) (f2 : ℕ → ℕ) (g2 : ℕ → UInt64) (z : Array UInt64) (i w : ℕ)
    (h : ¬ (f1 i = w ∨ f2 i = w)) : (write2 f1 g1 f2 g2 z i)[w]? = z[w]? := by
  unfold write2
  rw [set!_other _ _ (fun e ↦ h (Or.inr e)), set!_other _ _ (fun e ↦ h (Or.inl e))]

/-- One round keeps a word it does not write. -/
theorem roundStep_keep (w j : ℕ) (zs : Array UInt64 × Array UInt64)
    (h : ∀ l < lanes, tWord j l ≠ w ∧ stateWord (j : Int) l ≠ w) : (roundStep zs j).1[w]? = zs.1[w]? := by
  rw [roundStep_eq]
  dsimp only
  refine fold_other _ (fun l w ↦ tWord j l = w ∨ stateWord (j : Int) l = w) w ?_ _ _ ?_
  · intro z i hi
    exact write2_ne _ _ _ _ z i w hi
  · intro l hl hW
    obtain ⟨h1, h2⟩ := h l (List.mem_range.mp hl)
    exact hW.elim h1 h2

/-- The rounds keep a word none of them writes. -/
theorem roundSteps_keep (w : ℕ) (L : List ℕ) :
    ∀ (zs : Array UInt64 × Array UInt64),
      (∀ j ∈ L, ∀ l < lanes, tWord j l ≠ w ∧ stateWord (j : Int) l ≠ w) → (L.foldl roundStep zs).1[w]? = zs.1[w]? := by
  induction L with
  | nil => intro _ _; rfl
  | cons j L ih =>
    intro zs h
    rw [List.foldl_cons, ih _ (fun k hk ↦ h k (List.mem_cons_of_mem _ hk))]
    exact roundStep_keep w j zs (h j List.mem_cons_self)

/-- Round `j` writes its products at `tWord j l`. -/
theorem roundStep_t (j l : ℕ) (hj : j < rounds) (hl : l < lanes) (zs : Array UInt64 × Array UInt64)
    (hz : zs.1.size = 2048) : (roundStep zs j).1[tWord j l]? = some (round zs.2 j).2.1[l]! := by
  have hlt := Pi1.Complete.FlockWitness.tWord_lt hj hl
  rw [roundStep_eq]
  dsimp only
  refine fold_hit _ (fun i w ↦ tWord j i = w ∨ stateWord (j : Int) i = w) _ 2048 ?_ ?_ l _ ?_ _ _ hz
    (List.mem_range.mpr hl) ?_
  · intro z i; exact write2_size' _ _ _ _ z i
  · intro z i hi; exact write2_ne _ _ _ _ z i _ hi
  · intro z hz
    unfold write2
    rw [set!_other _ _ (by rw [stateWord_nat]; split_ifs <;> (unfold tWord; unfold lanes at hl; omega)),
      set!_self _ _ (by omega)]
  · intro i hi hW
    have := List.mem_range.mp hi
    rcases hW with e | e
    · unfold tWord at e; unfold lanes at hl this; omega
    · rw [stateWord_nat] at e; split_ifs at e <;> (unfold tWord at e; unfold lanes at hl this; omega)

/-- Round `i` writes its output at its lin-id words, before the last round. -/
theorem roundStep_out (i l : ℕ) (hi : i + 1 < rounds) (hl : l < lanes) (zs : Array UInt64 × Array UInt64)
    (hz : zs.1.size = 2048) : (roundStep zs i).1[tWord i l + 32]? = some (round zs.2 i).2.2[l]! := by
  have hlt : tWord i l + 32 < 2048 := by unfold tWord; unfold rounds lanes at *; omega
  have e : ∀ k, stateWord (i : Int) k = tWord i k + 32 := by
    intro k; rw [stateWord_nat]; split_ifs with h23
    · unfold rounds at hi; omega
    · unfold tWord; omega
  rw [roundStep_eq]
  dsimp only
  rw [← e l]
  refine fold_hit _ (fun k w ↦ tWord i k = w ∨ stateWord (i : Int) k = w) _ 2048 ?_ ?_ l _ ?_ _ _ hz
    (List.mem_range.mpr hl) ?_
  · intro z k; exact write2_size' _ _ _ _ z k
  · intro z k hk; exact write2_ne _ _ _ _ z k _ hk
  · intro z hz
    unfold write2
    rw [set!_self _ _ (by simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; rw [e]; omega)]
  · intro k hk hW
    have := List.mem_range.mp hk
    rw [e, e] at hW
    rcases hW with h | h
    · unfold tWord at h; unfold lanes at hl this; omega
    · unfold tWord at h; omega

theorem preWords_size' (input : Array UInt64) : (preWords input).size = 2048 := preWords_size input

theorem roundSteps_size' (L : List ℕ) (input : Array UInt64) :
    (L.foldl roundStep (preWords input, input)).1.size = 2048 := by
  rw [roundSteps_size, preWords_size']

/-! ## The words -/

/-- **A zero word**: no port word of a constant or lin-id row and no round's word is written. -/
theorem blockWords_zero (input : Array UInt64) {w : ℕ} (hw : w < 2048)
    (h1 : ¬ (w < 128 ∧ (ConstRow w ∨ w / 4 < lanes))) (h2 : ¬ ∃ j < rounds, ∃ l < lanes, LaneW j l w) :
    (blockWords input)[w]? = some 0 := by
  rw [blockWords_eq_bw]
  unfold bw
  rw [fold_other _ (fun l w ↦ portWord l roleV = w) w (fun z i hi ↦ write1_ne _ _ z i w hi) _ _ (fun l hl hW ↦ by
      have := List.mem_range.mp hl
      subst hW
      exact h1 ⟨by unfold portWord roleV lanes at *; omega, Or.inr (by unfold portWord roleV lanes at *; omega)⟩)]
  rw [roundSteps_keep w _ _ (fun j hj l hl ↦ by
    have hj := List.mem_range.mp hj
    constructor
    · intro e; exact h2 ⟨j, hj, l, hl, Or.inl e.symm⟩
    · intro e
      rw [stateWord_nat] at e
      split_ifs at e with h23
      · subst e; exact h1 ⟨by unfold lanes at hl; omega, Or.inr (by unfold lanes at hl ⊢; omega)⟩
      · exact h2 ⟨j, hj, l, hl, Or.inr ⟨by unfold rounds at hj ⊢; omega, by unfold tWord; omega⟩⟩)]
  unfold preWords
  simp only
  rw [fold_other _ (fun l w ↦ portWord l roleC = w) w (fun z i hi ↦ write1_ne _ _ z i w hi) _ _ (fun l hl hW ↦ by
      have := List.mem_range.mp hl
      subst hW
      exact h1 ⟨by unfold portWord roleC lanes at *; omega, Or.inr (by unfold portWord roleC lanes at *; omega)⟩)]
  have hX : portWord xQuad roleV ≠ w := fun e ↦ h1 ⟨by subst e; decide, Or.inl (by subst e; decide)⟩
  have hX' : portWord xQuad roleX ≠ w := fun e ↦ h1 ⟨by subst e; decide, Or.inl (by subst e; decide)⟩
  rw [set!_other _ _ hX, set!_other _ _ hX']
  rw [fold_other _ (fun q w ↦ portWord q roleY = w) w (fun z i hi ↦ write1_ne _ _ z i w hi) _ _ (fun q hq hW ↦ by
      have := List.mem_range.mp hq
      subst hW
      exact h1 ⟨by unfold portWord roleY quads at *; omega, Or.inl (by unfold ConstRow portWord roleY; omega)⟩)]
  simp [hw, words_eq']

/-- The rounds `0 … j + k` split at round `j`. -/
theorem range_split (j k : ℕ) :
    List.range (j + 1 + k) = List.range j ++ j :: (List.range k).map (j + 1 + ·) := by
  rw [List.range_add, List.range_succ]
  simp

/-- The rounds' first component: before round `j`, round `j`, the later ones. -/
theorem roundSteps_at (input : Array UInt64) {j : ℕ} (hj : j < rounds) :
    ((List.range rounds).foldl roundStep (preWords input, input)).1 =
      (((List.range (rounds - (j + 1))).map (j + 1 + ·)).foldl roundStep
        (roundStep ((List.range j).foldl roundStep (preWords input, input)) j)).1 := by
  rw [show List.range rounds = List.range (j + 1 + (rounds - (j + 1))) by
    congr 1; unfold rounds at hj ⊢; omega, range_split, List.foldl_append, List.foldl_cons]

/-- The state after `j` round steps is `stateAt input j`. -/
theorem roundSteps_state (input : Array UInt64) (j : ℕ) :
    ((List.range j).foldl roundStep (preWords input, input)).2 = stateAt input j := by
  rw [roundSteps_snd]; rfl

/-- **Round `j`'s products** at `tWord j l`. -/
theorem blockWords_t (input : Array UInt64) {j l : ℕ} (hj : j < rounds) (hl : l < lanes) :
    (blockWords input)[tWord j l]? = some (round (stateAt input j) j).2.1[l]! := by
  have hlt := Pi1.Complete.FlockWitness.tWord_lt hj hl
  rw [blockWords_eq_bw]
  unfold bw
  rw [fold_other _ (fun l w ↦ portWord l roleV = w) _ (fun z i hi ↦ write1_ne _ _ z i _ hi) _ _ (fun i hi hW ↦ by
      have := List.mem_range.mp hi; unfold portWord roleV tWord lanes at *; omega)]
  rw [roundSteps_at input hj, roundSteps_keep _ _ _ (fun k hk l' hl' ↦ by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hk
    have hm := List.mem_range.mp hm
    constructor
    · unfold tWord; unfold lanes at hl hl'; omega
    · rw [stateWord_nat]; split_ifs <;> (unfold tWord; unfold lanes at hl hl'; omega))]
  rw [roundStep_t j l hj hl _ (roundSteps_size' _ input), roundSteps_state input j]

/-- **Round `i`'s output** at its lin-id word `tWord i l + 32`, before the last round. -/
theorem blockWords_copy (input : Array UInt64) {i l : ℕ} (hi : i + 1 < rounds) (hl : l < lanes) :
    (blockWords input)[tWord i l + 32]? = some (round (stateAt input i) i).2.2[l]! := by
  have hj : i < rounds := by omega
  have hlt : tWord i l + 32 < 2048 := by unfold tWord; unfold rounds lanes at *; omega
  rw [blockWords_eq_bw]
  unfold bw
  rw [fold_other _ (fun l w ↦ portWord l roleV = w) _ (fun z k hk ↦ write1_ne _ _ z k _ hk) _ _ (fun k hk hW ↦ by
      have := List.mem_range.mp hk; unfold portWord roleV tWord lanes at *; omega)]
  rw [roundSteps_at input hj, roundSteps_keep _ _ _ (fun k hk l' hl' ↦ by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hk
    have hm := List.mem_range.mp hm
    constructor
    · unfold tWord; unfold lanes at hl hl'; omega
    · rw [stateWord_nat]; split_ifs <;> (unfold tWord; unfold lanes at hl hl'; omega))]
  rw [roundStep_out i l hi hl _ (roundSteps_size' _ input), roundSteps_state input i]

/-- **The state before round `j`** at `stateWord (j − 1) l`. -/
theorem blockWords_state (input : Array UInt64) {j l : ℕ} (hj : j < rounds) (hl : l < lanes) :
    (blockWords input)[stateWord ((j : Int) - 1) l]?.getD 0 = (stateAt input j)[l]! := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have : stateWord (((0 : ℕ) : Int) - 1) l = 4 * l + 2 := by simp [stateWord, portWord, roleC]
    rw [this, blockWords_in input l hl]; rfl
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hw : stateWord (((i + 1 : ℕ) : Int) - 1) l = tWord i l + 32 := by
    have : (((i + 1 : ℕ) : Int) - 1) = ((i : ℕ) : Int) := by omega
    rw [this, stateWord_nat]
    split_ifs with h23
    · unfold rounds at hj; omega
    · unfold tWord; omega
  rw [hw, blockWords_copy input hj hl, stateAt_succ]
  rfl

end Pi1.Complete.FlockWitness

end

/-- info: 'Pi1.Complete.FlockWitness.blockWords_t' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.FlockWitness.blockWords_t
