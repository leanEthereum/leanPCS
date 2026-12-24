-- New here: what the Keccak-f block's witness holds, word by word.
module

public import Pi1.Complete.Core.Trace.Copies.Block

/-!
# The block's words

`Spec.Pi1.FlockBlock.blockWords input` (`build_block_witness`'s `z`) holds, besides its input port (TR2's
`blockWords_in`):

* each round `j`'s products `t_j` at `tWord j l` (`blockWords_t`) and its output `A_j` at `stateWord j l`
  (`blockWords_st`), the round run on the state `S j` after the first `j` rounds (`stateAt`);
* the output's copy `V` at `4l + 3` (`blockWords_v`);
* the constants: `1` in every quad's `Y` word (`blockWords_y`), `2` in the `x` quad's `X` and `V` words
  (`blockWords_x`, `blockWords_xv`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.FlockCore.RowsProof

open LeanVM.Parameters LeanVM.Semantics Spec.Pi1.FlockBlock Spec.Pi1.Keccak Pi1.Complete.Core.Trace.Copies

/-- **The state after the first `j` rounds** of the block. -/
def stateAt (input : Array UInt64) (j : ℕ) : Array UInt64 :=
  (List.range j).foldl (fun s j ↦ (round s j).2.2) input

theorem stateAt_succ (input : Array UInt64) (j : ℕ) :
    stateAt input (j + 1) = (round (stateAt input j) j).2.2 := by
  unfold stateAt
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-! ## Writes -/

/-- The first write of a loop of two writes is read when nothing later writes its word. -/
theorem write2_hit1 (f1 : ℕ → ℕ) (g1 : ℕ → UInt64) (f2 : ℕ → ℕ) (g2 : ℕ → UInt64) :
    ∀ (L : List ℕ) (z : Array UInt64) (s : ℕ), s ∈ L → L.Nodup → (∀ i ∈ L, f1 i = f1 s → i = s) →
      (∀ i ∈ L, f2 i ≠ f1 s) → f1 s < z.size → (L.foldl (write2 f1 g1 f2 g2) z)[f1 s]?.getD 0 = g1 s
  | [], _, _, h, _, _, _, _ => absurd h List.not_mem_nil
  | i :: L, z, s, hs, hnd, hinj, h2, hlt => by
    rw [List.foldl_cons]
    by_cases hsi : s = i
    · subst hsi
      rw [write2_other f1 g1 f2 g2 (f1 s) L _ (fun k hk ↦ ⟨fun e ↦ (List.nodup_cons.mp hnd).1
          (hinj k (List.mem_cons_of_mem _ hk) e ▸ hk), h2 k (List.mem_cons_of_mem _ hk)⟩), write2,
        getD_set!_ne _ _ (h2 s List.mem_cons_self), getD_set!_eq _ _ hlt]
    · have hs' : s ∈ L := (List.mem_cons.mp hs).resolve_left hsi
      exact write2_hit1 f1 g1 f2 g2 L _ s hs' (List.nodup_cons.mp hnd).2
        (fun k hk e ↦ hinj k (List.mem_cons_of_mem _ hk) e) (fun k hk ↦ h2 k (List.mem_cons_of_mem _ hk))
        (by simpa [write2] using hlt)

/-- Rounds that write neither `t` nor `A` at a word leave it. -/
theorem roundSteps_other (L : List ℕ) (w : ℕ) (hL : ∀ j ∈ L, ∀ l < 25, tWord j l ≠ w ∧ stateWord (j : Int) l ≠ w) :
    ∀ zs : Array UInt64 × Array UInt64, (L.foldl roundStep zs).1[w]?.getD 0 = zs.1[w]?.getD 0 := by
  induction L with
  | nil => intro _; rfl
  | cons j L ih =>
    intro zs
    rw [List.foldl_cons, ih (fun k hk ↦ hL k (List.mem_cons_of_mem _ hk)), roundStep_eq]
    apply write2_other
    intro i hi
    exact hL j List.mem_cons_self i (List.mem_range.mp hi)

theorem range_split (j n : ℕ) (h : j < n) :
    List.range n = List.range j ++ j :: List.range' (j + 1) (n - (j + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = j + 1 + k := ⟨n - (j + 1), by omega⟩
  rw [show j + 1 + k - (j + 1) = k by omega]
  induction k with
  | zero => simp [List.range_succ]
  | succ k ih =>
    rw [show j + 1 + (k + 1) = (j + 1 + k) + 1 by omega, List.range_succ, ih (by omega), List.range'_concat]
    simp [List.append_assoc]

theorem stateWord_ge (j l : ℕ) (hj : j < 23) : stateWord (j : Int) l = 64 * (j + 2) + 32 + l := by
  rw [stateWord_nat, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]

/-! ## The rounds' words -/

set_option maxRecDepth 100000 in
/-- The block as its loops, round `j` cut out. -/
theorem bw_split (input : Array UInt64) (j : ℕ) (hj : j < 24) :
    bw input = (List.range lanes).foldl (write1 (fun l ↦ portWord l roleV)
      fun l ↦ ((List.range rounds).foldl roundStep (preWords input, input)).2[l]!)
      ((List.range' (j + 1) (rounds - (j + 1))).foldl roundStep
        (roundStep ((List.range j).foldl roundStep (preWords input, input)) j)).1 := by
  unfold bw
  rw [range_split j rounds hj]
  simp only [List.foldl_append, List.foldl_cons]

theorem roundSteps_snd_eq (input : Array UInt64) (j : ℕ) :
    ((List.range j).foldl roundStep (preWords input, input)).2 = stateAt input j := by
  rw [roundSteps_snd]; rfl

theorem size_stepped (input : Array UInt64) (j : ℕ) :
    ((List.range j).foldl roundStep (preWords input, input)).1.size = 2048 := by
  rw [roundSteps_size, preWords_size]; rfl

set_option maxRecDepth 100000 in
/-- **Round `j`'s products** at `tWord j l`. -/
theorem blockWords_t (input : Array UInt64) (j l : ℕ) (hj : j < 24) (hl : l < 25) :
    (blockWords input)[tWord j l]?.getD 0 = (round (stateAt input j) j).2.1[l]! := by
  rw [blockWords_eq_bw, bw_split input j hj,
    write1_other _ _ _ _ _ (fun i hi ↦ by
      have := List.mem_range.mp hi; simp only [lanes] at this; simp only [portWord, roleV, tWord]; omega),
    roundSteps_other _ _ (fun k hk i hi ↦ by
      have hk' := List.mem_range'_1.mp hk
      simp only [rounds] at hk'
      refine ⟨by simp only [tWord]; omega, ?_⟩
      rw [stateWord_nat]; split_ifs <;> simp only [tWord] <;> omega), roundStep_eq, roundSteps_snd_eq]
  dsimp only
  exact write2_hit1 (tWord j) (fun l ↦ (round (stateAt input j) j).2.1[l]!) (stateWord (j : Int))
    (fun l ↦ (round (stateAt input j) j).2.2[l]!) (List.range lanes)
    ((List.range j).foldl roundStep (preWords input, input)).1 l (List.mem_range.mpr hl)
    List.nodup_range (fun i _ e ↦ by simp only [tWord] at e; omega)
    (fun i hi ↦ by
      have := List.mem_range.mp hi; simp only [lanes] at this
      rw [stateWord_nat]; split_ifs <;> simp only [tWord] <;> omega)
    (by rw [size_stepped]; simp only [tWord]; omega)

set_option maxRecDepth 100000 in
/-- **Round `j`'s output** at `stateWord j l`. -/
theorem blockWords_st (input : Array UInt64) (j l : ℕ) (hj : j < 24) (hl : l < 25) :
    (blockWords input)[stateWord (j : Int) l]?.getD 0 = (round (stateAt input j) j).2.2[l]! := by
  rw [blockWords_eq_bw, bw_split input j hj,
    write1_other _ _ _ _ _ (fun i hi ↦ by
      have := List.mem_range.mp hi
      simp only [lanes] at this
      rw [stateWord_nat]; split_ifs <;> simp only [portWord, roleV] <;> omega),
    roundSteps_other _ _ (fun k hk i hi ↦ by
      have hk' := List.mem_range'_1.mp hk
      simp only [rounds] at hk'
      refine ⟨by rw [stateWord_nat]; split_ifs <;> simp only [tWord] <;> omega, ?_⟩
      rw [stateWord_nat, stateWord_nat]; split_ifs <;> omega), roundStep_eq, roundSteps_snd_eq]
  dsimp only
  exact write2_hit (tWord j) (fun l ↦ (round (stateAt input j) j).2.1[l]!) (stateWord (j : Int))
    (fun l ↦ (round (stateAt input j) j).2.2[l]!) (List.range lanes)
    ((List.range j).foldl roundStep (preWords input, input)).1 l (List.mem_range.mpr hl)
    List.nodup_range (fun i hi e ↦ by
      have := List.mem_range.mp hi; simp only [lanes] at this
      rw [stateWord_nat, stateWord_nat] at e; split_ifs at e <;> omega)
    (fun i hi ↦ by
      have := List.mem_range.mp hi; simp only [lanes] at this
      rw [stateWord_nat]; split_ifs <;> simp only [tWord] <;> omega)
    (by rw [size_stepped, stateWord_nat]; split_ifs <;> omega)

set_option maxRecDepth 100000 in
/-- **The output's copy** `V` at `4l + 3`. -/
theorem blockWords_v (input : Array UInt64) (l : ℕ) (hl : l < 25) :
    (blockWords input)[4 * l + 3]?.getD 0 = (stateAt input 24)[l]! := by
  rw [blockWords_eq_bw]
  simp only [bw]
  rw [show 4 * l + 3 = portWord l roleV from rfl, write1_hit (fun l ↦ portWord l roleV)
    (fun l ↦ ((List.range rounds).foldl roundStep (preWords input, input)).2[l]!) (List.range lanes)
    ((List.range rounds).foldl roundStep (preWords input, input)).1 l (List.mem_range.mpr hl) List.nodup_range
    (fun i _ e ↦ by simp only [portWord, roleV] at e; omega)
    (by rw [roundSteps_size, preWords_size]; simp only [portWord, roleV, words_eq]; omega), roundSteps_snd_eq]
  rfl

/-! ## The constants -/

theorem preWords_other (input : Array UInt64) (w : ℕ) (h : ∀ l < 25, 4 * l + 2 ≠ w) :
    (preWords input)[w]?.getD 0 =
      (((List.range quads).foldl (write1 (fun q ↦ portWord q roleY) fun _ ↦ 1) (Array.replicate words 0)).set!
        (portWord xQuad roleX) 2 |>.set! (portWord xQuad roleV) 2)[w]?.getD 0 := by
  unfold preWords
  rw [write1_other _ _ _ _ _ (fun i hi ↦ by
    have := List.mem_range.mp hi; simp only [lanes] at this; simp only [portWord, roleC]; exact h i this)]

set_option maxRecDepth 100000 in
/-- Nothing after the constants writes a word that is no input port, no round word and no copy. -/
theorem blockWords_pre (input : Array UInt64) (w : ℕ) (hw : w < 128) (hc : w % 4 = 1 ∨ w = 100 ∨ w = 103) :
    (blockWords input)[w]?.getD 0 = (preWords input)[w]?.getD 0 := by
  rw [blockWords_eq_bw]
  simp only [bw]
  rw [write1_other _ _ _ _ _ (fun i hi ↦ by
      have := List.mem_range.mp hi; simp only [lanes] at this; simp only [portWord, roleV]; omega),
    roundSteps_other _ _ (fun k hk i hi ↦ by
      have hk' := List.mem_range.mp hk
      simp only [rounds] at hk'
      refine ⟨by simp only [tWord]; omega, ?_⟩
      rw [stateWord_nat]; split_ifs <;> omega)]

/-- **Every quad's `Y` word is one.** -/
theorem blockWords_y (input : Array UInt64) (q : ℕ) (hq : q < 32) : (blockWords input)[4 * q + 1]?.getD 0 = 1 := by
  rw [blockWords_pre input _ (by omega) (Or.inl (by omega)), preWords_other _ _ (fun l _ ↦ by omega),
    getD_set!_ne _ _ (by simp only [portWord, xQuad, roleV]; omega),
    getD_set!_ne _ _ (by simp only [portWord, xQuad, roleX]; omega)]
  have h := write1_hit (fun q ↦ portWord q roleY) (fun _ ↦ (1 : UInt64)) (List.range quads)
    (Array.replicate words 0) q (List.mem_range.mpr hq) List.nodup_range
    (fun i _ e ↦ by simp only [portWord, roleY] at e; omega)
    (by simp only [portWord, roleY, Array.size_replicate, words_eq]; omega)
  simpa only [portWord, roleY] using h

/-- **The `x` quad's `X` word is two.** -/
theorem blockWords_x (input : Array UInt64) : (blockWords input)[100]?.getD 0 = 2 := by
  rw [blockWords_pre input _ (by omega) (Or.inr (Or.inl rfl)), preWords_other _ _ (fun l _ ↦ by omega),
    getD_set!_ne _ _ (by simp only [portWord, xQuad, roleV]; omega),
    (show (100 : ℕ) = portWord xQuad roleX from rfl),
    getD_set!_eq _ _ (by rw [size_write1]; simp [words_eq, portWord, xQuad, roleX])]

/-- **The `x` quad's `V` word is two.** -/
theorem blockWords_xv (input : Array UInt64) : (blockWords input)[103]?.getD 0 = 2 := by
  rw [blockWords_pre input _ (by omega) (Or.inr (Or.inr rfl)), preWords_other _ _ (fun l _ ↦ by omega),
    (show (103 : ℕ) = portWord xQuad roleV from rfl),
    getD_set!_eq _ _ (by
      simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
      rw [size_write1]
      simp [words_eq, portWord, xQuad, roleV])]

end Pi1.Complete.FlockCore.RowsProof

end

/-- info: 'Pi1.Complete.FlockCore.RowsProof.blockWords_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.FlockCore.RowsProof.blockWords_t

/-- info: 'Pi1.Complete.FlockCore.RowsProof.blockWords_st' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.FlockCore.RowsProof.blockWords_st
