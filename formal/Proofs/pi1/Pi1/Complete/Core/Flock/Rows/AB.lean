-- New here: what the block's `A₀ z` and `B₀ z` hold, word by word.
module

public import Pi1.Complete.Core.Flock.Rows.ABDefs
public import Pi1.Complete.Core.Flock.Rows.Words

/-!
# The block's `A₀ z` and `B₀ z`, word by word

`Spec.Pi1.FlockBlock.blockAB z` (`derive_block`, as folds `abFold`, `blockAB_eq`):

* below word `128` (the port region): `A` holds `z`'s word where the row reads it, `B` too on the constant rows and
  `!0` on the lin-id ones (`blockAB_port_fst`, `blockAB_port_snd`);
* round `j`'s products `t_j[l]`: `A` holds `!b[x+1]`, `B` holds `b[x+2]`, `b = πρθ` of the state read from `z`
  (`blockAB_t_fst`, `blockAB_t_snd`);
* round `j`'s state `A_j[l]` (`j < 23`): `A` holds `z`'s word, `B` holds `!0` (`blockAB_s_fst`, `blockAB_s_snd`);
* every other word is zero (`blockAB_other_fst`, `blockAB_other_snd`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.FlockCore.RowsProof

open LeanVM.Parameters LeanVM.Semantics Spec.Pi1.FlockBlock Spec.Pi1.Keccak Pi1.Complete.Core.Trace.Copies

/-! ## Folds of pairs -/

theorem foldl_fst {α β γ : Type} (f : α × β → γ → α × β) (g : α → γ → α) (h : ∀ s i, (f s i).1 = g s.1 i) :
    ∀ (L : List γ) (s : α × β), (L.foldl f s).1 = L.foldl g s.1
  | [], _ => rfl
  | i :: L, s => by rw [List.foldl_cons, List.foldl_cons, foldl_fst f g h L, h]

theorem foldl_snd {α β γ : Type} (f : α × β → γ → α × β) (g : β → γ → β) (h : ∀ s i, (f s i).2 = g s.2 i) :
    ∀ (L : List γ) (s : α × β), (L.foldl f s).2 = L.foldl g s.2
  | [], _ => rfl
  | i :: L, s => by rw [List.foldl_cons, List.foldl_cons, foldl_snd f g h L, h]

/-! ## Conditional writes at their own index -/

/-- A loop writing word `i` with `g i` where `c i`. -/
def condWrite (c : ℕ → Prop) [DecidablePred c] (g : ℕ → UInt64) (a : Array UInt64) (i : ℕ) : Array UInt64 :=
  if c i then a.set! i (g i) else a

theorem condWrite_size (c : ℕ → Prop) [DecidablePred c] (g : ℕ → UInt64) :
    ∀ (L : List ℕ) (a : Array UInt64), (L.foldl (condWrite c g) a).size = a.size
  | [], _ => rfl
  | i :: L, a => by
    rw [List.foldl_cons, condWrite_size c g L]
    unfold condWrite; split_ifs <;> simp

theorem condWrite_get (c : ℕ → Prop) [DecidablePred c] (g : ℕ → UInt64) :
    ∀ (n : ℕ) (a : Array UInt64) (w : ℕ), w < a.size →
      ((List.range n).foldl (condWrite c g) a)[w]?.getD 0 = if w < n ∧ c w then g w else a[w]?.getD 0
  | 0, a, w, _ => by simp
  | n + 1, a, w, hw => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hs : ((List.range n).foldl (condWrite c g) a).size = a.size := condWrite_size c g _ a
    have ih := condWrite_get c g n a w hw
    generalize (List.range n).foldl (condWrite c g) a = A at hs ih
    unfold condWrite
    by_cases hwn : w = n
    · subst hwn
      by_cases hc : c w
      · rw [ite_eq_left hc, getD_set!_eq A (g w) (by rw [hs]; exact hw)]
        simp [hc]
      · rw [ite_eq_right hc, ih]
        simp [hc]
    · have e : (if c n then A.set! n (g n) else A)[w]?.getD 0 = A[w]?.getD 0 := by
        split_ifs
        · exact getD_set!_ne _ _ (Ne.symm hwn)
        · rfl
      rw [e, ih]
      by_cases h1 : c w
      · simp only [h1, and_true]
        split_ifs <;> first | rfl | omega
      · simp [h1]

/-! ## The port loop -/

/-- Where the port loop writes `A`. -/
def portA (w : ℕ) : Prop := (w % 4 = roleY ∨ w / 4 = xQuad ∧ w % 4 ≠ roleC) ∨ w / 4 < lanes

/-- Where the port loop writes `B` like `A`. -/
def portB (w : ℕ) : Prop := w % 4 = roleY ∨ w / 4 = xQuad ∧ w % 4 ≠ roleC

instance : DecidablePred portA := fun w ↦ by unfold portA; infer_instance

instance : DecidablePred portB := fun w ↦ by unfold portB; infer_instance

theorem portStep_fst (z : Array UInt64) (s : Array UInt64 × Array UInt64) (w : ℕ) :
    (portStep z s w).1 = condWrite portA (fun w ↦ z[w]!) s.1 w := by
  unfold portStep condWrite portA
  dsimp only
  simp only [roleY, roleC, xQuad, lanes]
  by_cases h1 : (w % 4 = 1 ∨ w / 4 = 25 ∧ w % 4 ≠ 2) <;> by_cases h2 : w / 4 < 25 <;> simp [h1, h2]

theorem portStep_snd (z : Array UInt64) (s : Array UInt64 × Array UInt64) (w : ℕ) :
    (portStep z s w).2 = condWrite portA (fun w ↦ if portB w then z[w]! else ~~~0) s.2 w := by
  unfold portStep condWrite portA portB
  dsimp only
  simp only [roleY, roleC, xQuad, lanes]
  by_cases h1 : (w % 4 = 1 ∨ w / 4 = 25 ∧ w % 4 ≠ 2) <;> by_cases h2 : w / 4 < 25 <;> simp [h1, h2]

/-! ## The round loop -/

/-- Round `j`'s writes to one array: `t_j`'s words with `gT j`, the states' (`j < 23`) with `gS j`. -/
def rStep (gT gS : ℕ → ℕ → UInt64) (a : Array UInt64) (j : ℕ) : Array UInt64 :=
  if j + 1 < rounds then (List.range lanes).foldl (write2 (tWord j) (gT j) (fun l ↦ tWord j l + 32) (gS j)) a
  else (List.range lanes).foldl (write1 (tWord j) (gT j)) a

theorem rStep_size (gT gS : ℕ → ℕ → UInt64) (a : Array UInt64) (j : ℕ) : (rStep gT gS a j).size = a.size := by
  unfold rStep; split_ifs
  · rw [size_write2]
  · rw [size_write1]

theorem rSteps_size (gT gS : ℕ → ℕ → UInt64) :
    ∀ (L : List ℕ) (a : Array UInt64), (L.foldl (rStep gT gS) a).size = a.size
  | [], _ => rfl
  | i :: L, a => by rw [List.foldl_cons, rSteps_size gT gS L, rStep_size]

/-- Rounds writing elsewhere leave a word. -/
theorem rSteps_other (gT gS : ℕ → ℕ → UInt64) (w : ℕ) :
    ∀ (L : List ℕ), (∀ j ∈ L, ∀ l < 25, tWord j l ≠ w ∧ (j + 1 < rounds → tWord j l + 32 ≠ w)) →
      ∀ a : Array UInt64, (L.foldl (rStep gT gS) a)[w]?.getD 0 = a[w]?.getD 0
  | [], _, _ => rfl
  | j :: L, h, a => by
    rw [List.foldl_cons, rSteps_other gT gS w L (fun k hk ↦ h k (List.mem_cons_of_mem _ hk))]
    have hj := h j List.mem_cons_self
    unfold rStep
    split_ifs with hr
    · exact write2_other _ _ _ _ w _ a (fun i hi ↦ ⟨(hj i (List.mem_range.mp hi)).1,
        (hj i (List.mem_range.mp hi)).2 hr⟩)
    · exact write1_other _ _ w _ a (fun i hi ↦ (hj i (List.mem_range.mp hi)).1)

theorem rSteps_t (gT gS : ℕ → ℕ → UInt64) (a : Array UInt64) (ha : a.size = 2048) (j l : ℕ) (hj : j < 24)
    (hl : l < 25) : ((List.range rounds).foldl (rStep gT gS) a)[tWord j l]?.getD 0 = gT j l := by
  rw [range_split j rounds hj, List.foldl_append, List.foldl_cons,
    rSteps_other _ _ _ _ (fun k hk i hi ↦ by
      have hk' := List.mem_range'_1.mp hk
      simp only [rounds] at hk'
      exact ⟨by simp only [tWord]; omega, fun _ ↦ by simp only [tWord]; omega⟩)]
  have hs : ((List.range j).foldl (rStep gT gS) a).size = 2048 := by rw [rSteps_size, ha]
  generalize (List.range j).foldl (rStep gT gS) a = A at hs
  unfold rStep
  split_ifs with hr
  · exact write2_hit1 (tWord j) (gT j) (fun l ↦ tWord j l + 32) (gS j) (List.range lanes) _ l
      (List.mem_range.mpr hl) List.nodup_range (fun i _ e ↦ by simp only [tWord] at e; omega)
      (fun i hi ↦ by have := List.mem_range.mp hi; simp only [lanes] at this; simp only [tWord]; omega)
      (by rw [hs]; simp only [tWord]; omega)
  · exact write1_hit (tWord j) (gT j) (List.range lanes) _ l (List.mem_range.mpr hl) List.nodup_range
      (fun i _ e ↦ by simp only [tWord] at e; omega) (by rw [hs]; simp only [tWord]; omega)

theorem rSteps_s (gT gS : ℕ → ℕ → UInt64) (a : Array UInt64) (ha : a.size = 2048) (j l : ℕ) (hj : j < 23)
    (hl : l < 25) : ((List.range rounds).foldl (rStep gT gS) a)[tWord j l + 32]?.getD 0 = gS j l := by
  rw [range_split j rounds (by simp only [rounds]; omega), List.foldl_append, List.foldl_cons,
    rSteps_other _ _ _ _ (fun k hk i hi ↦ by
      have hk' := List.mem_range'_1.mp hk
      simp only [rounds] at hk'
      exact ⟨by simp only [tWord]; omega, fun _ ↦ by simp only [tWord]; omega⟩)]
  have hs : ((List.range j).foldl (rStep gT gS) a).size = 2048 := by rw [rSteps_size, ha]
  generalize (List.range j).foldl (rStep gT gS) a = A at hs
  unfold rStep
  rw [ite_eq_left (by simp only [rounds]; omega)]
  exact write2_hit (tWord j) (gT j) (fun l ↦ tWord j l + 32) (gS j) (List.range lanes) _ l
    (List.mem_range.mpr hl) List.nodup_range (fun i _ e ↦ by simp only [tWord] at e; omega)
    (fun i hi ↦ by have := List.mem_range.mp hi; simp only [lanes] at this; simp only [tWord]; omega)
    (by rw [hs]; simp only [tWord]; omega)

/-! ## `abFold` as two arrays -/

/-- `A`'s value on `t_j[l]`'s word: `!b[x+1]`. -/
def gTa (z : Array UInt64) (j l : ℕ) : UInt64 := ~~~(piRhoTheta (stateOf z j))[(l % 5 + 1) % 5 + 5 * (l / 5)]!

/-- `B`'s value on `t_j[l]`'s word: `b[x+2]`. -/
def gTb (z : Array UInt64) (j l : ℕ) : UInt64 := (piRhoTheta (stateOf z j))[(l % 5 + 2) % 5 + 5 * (l / 5)]!

theorem laneSteps_fst (z bl : Array UInt64) (j : ℕ) (s : Array UInt64 × Array UInt64) :
    ((List.range lanes).foldl (laneStep z bl j) s).1 =
      if j + 1 < rounds then (List.range lanes).foldl (write2 (tWord j) (fun l ↦ ~~~bl[(l % 5 + 1) % 5 + 5 * (l / 5)]!)
        (fun l ↦ tWord j l + 32) (fun l ↦ z[tWord j l + 32]!)) s.1
      else (List.range lanes).foldl (write1 (tWord j) (fun l ↦ ~~~bl[(l % 5 + 1) % 5 + 5 * (l / 5)]!)) s.1 := by
  split_ifs with hr
  · exact foldl_fst _ _ (fun s i ↦ by unfold laneStep write2; simp only [ite_eq_left hr]) _ _
  · exact foldl_fst _ _ (fun s i ↦ by unfold laneStep write1; simp only [ite_eq_right hr]) _ _

theorem laneSteps_snd (z bl : Array UInt64) (j : ℕ) (s : Array UInt64 × Array UInt64) :
    ((List.range lanes).foldl (laneStep z bl j) s).2 =
      if j + 1 < rounds then (List.range lanes).foldl (write2 (tWord j) (fun l ↦ bl[(l % 5 + 2) % 5 + 5 * (l / 5)]!)
        (fun l ↦ tWord j l + 32) (fun _ ↦ ~~~0)) s.2
      else (List.range lanes).foldl (write1 (tWord j) (fun l ↦ bl[(l % 5 + 2) % 5 + 5 * (l / 5)]!)) s.2 := by
  split_ifs with hr
  · exact foldl_snd _ _ (fun s i ↦ by unfold laneStep write2; simp only [ite_eq_left hr]) _ _
  · exact foldl_snd _ _ (fun s i ↦ by unfold laneStep write1; simp only [ite_eq_right hr]) _ _

/-- The port loop's `A`. -/
def portFst (z : Array UInt64) : Array UInt64 :=
  (List.range (4 * quads)).foldl (condWrite portA (fun w ↦ z[w]!)) (Array.replicate words 0)

/-- The port loop's `B`. -/
def portSnd (z : Array UInt64) : Array UInt64 :=
  (List.range (4 * quads)).foldl (condWrite portA (fun w ↦ if portB w then z[w]! else ~~~0)) (Array.replicate words 0)

theorem abFold_fst (z : Array UInt64) :
    (abFold z).1 = (List.range rounds).foldl (rStep (gTa z) (fun j l ↦ z[tWord j l + 32]!)) (portFst z) := by
  unfold abFold
  rw [foldl_fst _ (rStep (gTa z) (fun j l ↦ z[tWord j l + 32]!)) (fun s j ↦ by
    unfold roundAB rStep
    rw [laneSteps_fst]
    rfl), foldl_fst _ _ (fun s w ↦ portStep_fst z s w)]
  rfl

theorem abFold_snd (z : Array UInt64) :
    (abFold z).2 = (List.range rounds).foldl (rStep (gTb z) (fun _ _ ↦ ~~~0)) (portSnd z) := by
  unfold abFold
  rw [foldl_snd _ (rStep (gTb z) (fun _ _ ↦ ~~~0)) (fun s j ↦ by
    unfold roundAB rStep
    rw [laneSteps_snd]
    rfl), foldl_snd _ _ (fun s w ↦ portStep_snd z s w)]
  rfl

theorem portFst_size (z : Array UInt64) : (portFst z).size = 2048 := by
  unfold portFst; rw [condWrite_size, Array.size_replicate, words_eq]

theorem portSnd_size (z : Array UInt64) : (portSnd z).size = 2048 := by
  unfold portSnd; rw [condWrite_size, Array.size_replicate, words_eq]

/-! ## The words -/

theorem replicate_getD (w : ℕ) : (Array.replicate words (0 : UInt64))[w]?.getD 0 = 0 := by
  by_cases h : w < words
  · simp [h]
  · simp [h]

/-- **The port region of `A`.** -/
theorem blockAB_port_fst (z : Array UInt64) (w : ℕ) (hw : w < 128) :
    (blockAB z).1[w]?.getD 0 = if portA w then z[w]! else 0 := by
  rw [blockAB_eq, abFold_fst, rSteps_other _ _ _ _ (fun j hj l _ ↦ by
    have := List.mem_range.mp hj; simp only [rounds] at this
    exact ⟨by simp only [tWord]; omega, fun _ ↦ by simp only [tWord]; omega⟩)]
  unfold portFst
  rw [condWrite_get _ _ _ _ _ (by simp only [Array.size_replicate, words_eq]; omega), replicate_getD]
  by_cases h : portA w
  · rw [ite_eq_left ⟨by simp only [quads]; omega, h⟩, ite_eq_left h]
  · rw [ite_eq_right (fun h' ↦ h h'.2), ite_eq_right h]

/-- **The port region of `B`.** -/
theorem blockAB_port_snd (z : Array UInt64) (w : ℕ) (hw : w < 128) :
    (blockAB z).2[w]?.getD 0 = if portA w then (if portB w then z[w]! else ~~~0) else 0 := by
  rw [blockAB_eq, abFold_snd, rSteps_other _ _ _ _ (fun j hj l _ ↦ by
    have := List.mem_range.mp hj; simp only [rounds] at this
    exact ⟨by simp only [tWord]; omega, fun _ ↦ by simp only [tWord]; omega⟩)]
  unfold portSnd
  rw [condWrite_get _ _ _ _ _ (by simp only [Array.size_replicate, words_eq]; omega), replicate_getD]
  by_cases h : portA w
  · rw [ite_eq_left ⟨by simp only [quads]; omega, h⟩, ite_eq_left h]
  · rw [ite_eq_right (fun h' ↦ h h'.2), ite_eq_right h]

/-- **`A` on `t_j[l]`'s word.** -/
theorem blockAB_t_fst (z : Array UInt64) (j l : ℕ) (hj : j < 24) (hl : l < 25) :
    (blockAB z).1[tWord j l]?.getD 0 = gTa z j l := by
  rw [blockAB_eq, abFold_fst, rSteps_t _ _ _ (portFst_size z) j l hj hl]

/-- **`B` on `t_j[l]`'s word.** -/
theorem blockAB_t_snd (z : Array UInt64) (j l : ℕ) (hj : j < 24) (hl : l < 25) :
    (blockAB z).2[tWord j l]?.getD 0 = gTb z j l := by
  rw [blockAB_eq, abFold_snd, rSteps_t _ _ _ (portSnd_size z) j l hj hl]

/-- **`A` on `A_j[l]`'s word** (`j < 23`). -/
theorem blockAB_s_fst (z : Array UInt64) (j l : ℕ) (hj : j < 23) (hl : l < 25) :
    (blockAB z).1[tWord j l + 32]?.getD 0 = z[tWord j l + 32]! := by
  rw [blockAB_eq, abFold_fst, rSteps_s _ _ _ (portFst_size z) j l hj hl]

/-- **`B` on `A_j[l]`'s word** (`j < 23`). -/
theorem blockAB_s_snd (z : Array UInt64) (j l : ℕ) (hj : j < 23) (hl : l < 25) :
    (blockAB z).2[tWord j l + 32]?.getD 0 = ~~~0 := by
  rw [blockAB_eq, abFold_snd, rSteps_s _ _ _ (portSnd_size z) j l hj hl]

/-- Words of the round region no round writes. -/
def RoundFree (w : ℕ) : Prop :=
  ∀ j < 24, ∀ l < 25, tWord j l ≠ w ∧ (j + 1 < rounds → tWord j l + 32 ≠ w)

/-- **`A` elsewhere in the round region is zero.** -/
theorem blockAB_other_fst (z : Array UInt64) (w : ℕ) (hw : 128 ≤ w) (hf : RoundFree w) :
    (blockAB z).1[w]?.getD 0 = 0 := by
  rw [blockAB_eq, abFold_fst, rSteps_other _ _ _ (List.range rounds) (fun j hj l hl ↦
    hf j (by have := List.mem_range.mp hj; simpa only [rounds] using this) l hl)]
  unfold portFst
  by_cases hs : w < 2048
  · rw [condWrite_get _ _ _ _ _ (by simp only [Array.size_replicate, words_eq]; omega), replicate_getD,
      ite_eq_right (fun h ↦ by simp only [quads] at h; omega)]
  · rw [Array.getElem?_eq_none (by rw [condWrite_size]; simp only [Array.size_replicate, words_eq]; omega)]; rfl

/-- **`B` elsewhere in the round region is zero.** -/
theorem blockAB_other_snd (z : Array UInt64) (w : ℕ) (hw : 128 ≤ w) (hf : RoundFree w) :
    (blockAB z).2[w]?.getD 0 = 0 := by
  rw [blockAB_eq, abFold_snd, rSteps_other _ _ _ (List.range rounds) (fun j hj l hl ↦
    hf j (by have := List.mem_range.mp hj; simpa only [rounds] using this) l hl)]
  unfold portSnd
  by_cases hs : w < 2048
  · rw [condWrite_get _ _ _ _ _ (by simp only [Array.size_replicate, words_eq]; omega), replicate_getD,
      ite_eq_right (fun h ↦ by simp only [quads] at h; omega)]
  · rw [Array.getElem?_eq_none (by rw [condWrite_size]; simp only [Array.size_replicate, words_eq]; omega)]; rfl

/-- **`A₀ z`, `B₀ z` have `2^11` words.** -/
theorem blockAB_size (z : Array UInt64) : (blockAB z).1.size = 2048 ∧ (blockAB z).2.size = 2048 := by
  rw [blockAB_eq, abFold_fst, abFold_snd, rSteps_size, rSteps_size, portFst_size, portSnd_size]
  exact ⟨rfl, rfl⟩

end Pi1.Complete.FlockCore.RowsProof

end

/-- info: 'Pi1.Complete.FlockCore.RowsProof.blockAB_t_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.FlockCore.RowsProof.blockAB_t_fst
