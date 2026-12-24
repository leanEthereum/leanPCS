-- New here: one block's `A₀ z` and `B₀ z` (`Spec.Pi1.FlockBlock.blockAB`) as folds, read back word by word.
module

public import Pi1.Complete.Core.Flock.Witness.Fold
public import Spec.Pi1.Prover.Flock.Block

/-!
# One block's `A₀ z` and `B₀ z`

`blockAB z` (`derive_block`) is two independent folds (`blockAB_eq`: `abA z`, `abB z`), each a first loop over the
port's `128` words, then one loop a round over the lanes. Read back (`abA_prod`, `abB_prod`, …): a product row
`t_j[l]` holds `!b[x+1, y]` and `b[x+2, y]` of `b = π ρ θ` of the state read from `z` (`blOf`); a lin-id row of a
round's state `z`'s word and `!0`; a port word `z`'s word and `z`'s word (constant rows) or `!0` (lin-id rows); every
other word `0`.
-/

@[expose] public section

namespace Pi1.Complete.FlockWitness

open Spec.Pi1.FlockBlock Spec.Pi1.Keccak

/-! ## Forms -/

/-- `π ρ θ` of the state the block reads for round `j` (`A_{j-1}` at its words). -/
def blOf (z : Array UInt64) (j : ℕ) : Array UInt64 :=
  piRhoTheta (Array.ofFn (n := lanes) fun l ↦ z[stateWord ((j : Int) - 1) l.val]!)

/-- The first loop's step on `A₀`. -/
def a1 (z a : Array UInt64) (w : ℕ) : Array UInt64 :=
  if w % 4 = roleY ∨ w / 4 = xQuad ∧ w % 4 ≠ roleC then a.set! w z[w]!
  else if w / 4 < lanes then a.set! w z[w]! else a

/-- The first loop's step on `B₀`. -/
def b1 (z b : Array UInt64) (w : ℕ) : Array UInt64 :=
  if w % 4 = roleY ∨ w / 4 = xQuad ∧ w % 4 ≠ roleC then b.set! w z[w]!
  else if w / 4 < lanes then b.set! w (~~~0) else b

/-- Round `j`'s step on `A₀` at lane `l`. -/
def a2 (z : Array UInt64) (j : ℕ) (a : Array UInt64) (l : ℕ) : Array UInt64 :=
  if j + 1 < rounds then
    (a.set! (tWord j l) (~~~(blOf z j)[(l % 5 + 1) % 5 + 5 * (l / 5)]!)).set! (tWord j l + 32) z[tWord j l + 32]!
  else a.set! (tWord j l) (~~~(blOf z j)[(l % 5 + 1) % 5 + 5 * (l / 5)]!)

/-- Round `j`'s step on `B₀` at lane `l`. -/
def b2 (z : Array UInt64) (j : ℕ) (b : Array UInt64) (l : ℕ) : Array UInt64 :=
  if j + 1 < rounds then
    (b.set! (tWord j l) (blOf z j)[(l % 5 + 2) % 5 + 5 * (l / 5)]!).set! (tWord j l + 32) (~~~0)
  else b.set! (tWord j l) (blOf z j)[(l % 5 + 2) % 5 + 5 * (l / 5)]!

/-- **`A₀ z`** as folds. -/
def abA (z : Array UInt64) : Array UInt64 :=
  (List.range rounds).foldl (fun a j ↦ (List.range lanes).foldl (a2 z j) a)
    ((List.range (4 * quads)).foldl (a1 z) (Array.replicate words 0))

/-- **`B₀ z`** as folds. -/
def abB (z : Array UInt64) : Array UInt64 :=
  (List.range rounds).foldl (fun b j ↦ (List.range lanes).foldl (b2 z j) b)
    ((List.range (4 * quads)).foldl (b1 z) (Array.replicate words 0))

/-! ## `blockAB` as the folds -/

/-- A loop of `Id` whose every step yields is a fold. -/
theorem forIn_id {σ : Type} (L : List ℕ) (init : σ) (f : ℕ → σ → Id (ForInStep σ)) (g : σ → ℕ → σ)
    (h : f = fun x s ↦ pure (ForInStep.yield (g s x))) : forIn L init f = pure (L.foldl g init) := by
  subst h
  induction L generalizing init with
  | nil => rfl
  | cons x L ih => rw [List.forIn_cons]; exact ih (g init x)

/-- **`derive_block` is the two folds.** -/
theorem blockAB_eq (z : Array UInt64) : blockAB z = (abA z, abB z) := by
  have h1 : (fun (w : ℕ) (s : Array UInt64 × Array UInt64) ↦
      if w % 4 = roleY ∨ w / 4 = xQuad ∧ w % 4 ≠ roleC then
        (pure (ForInStep.yield (s.fst.set! w z[w]!, s.snd.set! w z[w]!)) : Id _)
      else if w / 4 < lanes then pure (ForInStep.yield (s.fst.set! w z[w]!, s.snd.set! w (~~~0)))
      else pure (ForInStep.yield (s.fst, s.snd))) =
      fun w s ↦ pure (ForInStep.yield ((fun s w ↦ (a1 z s.1 w, b1 z s.2 w)) s w)) := by
    funext w s
    simp only [a1, b1]
    split_ifs <;> rfl
  have h3 : ∀ j, (fun (l : ℕ) (s : Array UInt64 × Array UInt64) ↦
      if j + 1 < rounds then
        (pure (ForInStep.yield
          ((s.fst.set! (tWord j l) (~~~(blOf z j)[(l % 5 + 1) % 5 + 5 * (l / 5)]!)).set! (tWord j l + 32)
              z[tWord j l + 32]!,
            (s.snd.set! (tWord j l) (blOf z j)[(l % 5 + 2) % 5 + 5 * (l / 5)]!).set! (tWord j l + 32) (~~~0))) :
          Id _)
      else pure (ForInStep.yield
        (s.fst.set! (tWord j l) (~~~(blOf z j)[(l % 5 + 1) % 5 + 5 * (l / 5)]!),
          s.snd.set! (tWord j l) (blOf z j)[(l % 5 + 2) % 5 + 5 * (l / 5)]!))) =
      fun l s ↦ pure (ForInStep.yield ((fun s l ↦ (a2 z j s.1 l, b2 z j s.2 l)) s l)) := by
    intro j
    funext l s
    simp only [a2, b2]
    split_ifs <;> rfl
  unfold blockAB
  simp only [Id.run]
  unfold blOf at h3
  rw [h1, forIn_id _ _ _ _ rfl, pure_bind]
  simp only [h3]
  rw [forIn_id _ _ _ (fun s j ↦ ((List.range lanes).foldl (a2 z j) s.1, (List.range lanes).foldl (b2 z j) s.2))
    ?h2, pure_bind]
  · rw [foldl_pair (fun a w ↦ a1 z a w) (fun b w ↦ b1 z b w),
      foldl_pair (fun a j ↦ (List.range lanes).foldl (a2 z j) a) (fun b j ↦ (List.range lanes).foldl (b2 z j) b)]
    simp only [abA, abB]
    rfl
  case h2 =>
    funext j s
    rw [forIn_id _ _ _ _ rfl, pure_bind, foldl_pair (fun a l ↦ a2 z j a l) (fun b l ↦ b2 z j b l)]

/-! ## Sizes -/

theorem words_eq' : words = 2048 := rfl

theorem a1_size (z a : Array UInt64) (w : ℕ) : (a1 z a w).size = a.size := by
  unfold a1; split_ifs <;> simp

theorem b1_size (z b : Array UInt64) (w : ℕ) : (b1 z b w).size = b.size := by
  unfold b1; split_ifs <;> simp

theorem a2_size (z : Array UInt64) (j : ℕ) (a : Array UInt64) (l : ℕ) : (a2 z j a l).size = a.size := by
  unfold a2; split_ifs <;> simp

theorem b2_size (z : Array UInt64) (j : ℕ) (b : Array UInt64) (l : ℕ) : (b2 z j b l).size = b.size := by
  unfold b2; split_ifs <;> simp

theorem roundA_size (z : Array UInt64) (a : Array UInt64) (j : ℕ) :
    ((List.range lanes).foldl (a2 z j) a).size = a.size :=
  fold_size (a2 z j) (fun a l ↦ a2_size z j a l) _ a

theorem roundB_size (z : Array UInt64) (b : Array UInt64) (j : ℕ) :
    ((List.range lanes).foldl (b2 z j) b).size = b.size :=
  fold_size (b2 z j) (fun b l ↦ b2_size z j b l) _ b

theorem firstA_size (z : Array UInt64) :
    ((List.range (4 * quads)).foldl (a1 z) (Array.replicate words 0)).size = 2048 := by
  rw [fold_size (a1 z) (fun a w ↦ a1_size z a w), Array.size_replicate, words_eq']

theorem firstB_size (z : Array UInt64) :
    ((List.range (4 * quads)).foldl (b1 z) (Array.replicate words 0)).size = 2048 := by
  rw [fold_size (b1 z) (fun b w ↦ b1_size z b w), Array.size_replicate, words_eq']

/-- `abA z` has size `2048`. -/
theorem abA_size (z : Array UInt64) : (abA z).size = 2048 := by
  unfold abA; rw [fold_size _ (fun a j ↦ roundA_size z a j), firstA_size]

/-- `abB z` has size `2048`. -/
theorem abB_size (z : Array UInt64) : (abB z).size = 2048 := by
  unfold abB; rw [fold_size _ (fun b j ↦ roundB_size z b j), firstB_size]

/-! ## The rounds' words -/

/-- The words round `j` writes at lane `l`: `t_j[l]`, and `A_j[l]`'s lin-id row before the last round. -/
def LaneW (j l w : ℕ) : Prop := w = tWord j l ∨ (j + 1 < rounds ∧ w = tWord j l + 32)

/-- The words round `j` writes. -/
def RoundW (j w : ℕ) : Prop := ∃ l < lanes, LaneW j l w

theorem a2_other (z : Array UInt64) (j : ℕ) (a : Array UInt64) (l w : ℕ) (h : ¬ LaneW j l w) :
    (a2 z j a l)[w]? = a[w]? := by
  unfold LaneW at h
  unfold a2; split_ifs with hj
  · rw [set!_other _ _ (fun e ↦ h (Or.inr ⟨hj, e.symm⟩)), set!_other _ _ (fun e ↦ h (Or.inl e.symm))]
  · rw [set!_other _ _ (fun e ↦ h (Or.inl e.symm))]

theorem b2_other (z : Array UInt64) (j : ℕ) (b : Array UInt64) (l w : ℕ) (h : ¬ LaneW j l w) :
    (b2 z j b l)[w]? = b[w]? := by
  unfold LaneW at h
  unfold b2; split_ifs with hj
  · rw [set!_other _ _ (fun e ↦ h (Or.inr ⟨hj, e.symm⟩)), set!_other _ _ (fun e ↦ h (Or.inl e.symm))]
  · rw [set!_other _ _ (fun e ↦ h (Or.inl e.symm))]

theorem roundA_other (z : Array UInt64) (a : Array UInt64) (j w : ℕ) (h : ¬ RoundW j w) :
    ((List.range lanes).foldl (a2 z j) a)[w]? = a[w]? :=
  fold_other (a2 z j) (fun l w ↦ LaneW j l w) w (fun a l hl ↦ a2_other z j a l w hl) _ a
    (fun l hl hW ↦ h ⟨l, List.mem_range.mp hl, hW⟩)

theorem roundB_other (z : Array UInt64) (b : Array UInt64) (j w : ℕ) (h : ¬ RoundW j w) :
    ((List.range lanes).foldl (b2 z j) b)[w]? = b[w]? :=
  fold_other (b2 z j) (fun l w ↦ LaneW j l w) w (fun b l hl ↦ b2_other z j b l w hl) _ b
    (fun l hl hW ↦ h ⟨l, List.mem_range.mp hl, hW⟩)

/-- Only lane `l` of round `j` writes `t_j[l]`'s word. -/
theorem laneW_tWord {j l i : ℕ} (hl : l < lanes) (hi : i < lanes) (h : LaneW j i (tWord j l)) : i = l := by
  unfold LaneW tWord at h; unfold lanes at hl hi; omega

/-- Only round `j` writes `t_j[l]`'s word. -/
theorem roundW_tWord {j l i : ℕ} (hl : l < lanes) (h : RoundW i (tWord j l)) : i = j := by
  obtain ⟨l', hl', h⟩ := h
  unfold LaneW tWord at h; unfold lanes at hl hl'; omega

/-- Only lane `l` of round `j` writes `A_j[l]`'s lin-id word. -/
theorem laneW_copy {j l i : ℕ} (hl : l < lanes) (hi : i < lanes) (h : LaneW j i (tWord j l + 32)) : i = l := by
  unfold LaneW tWord at h; unfold lanes at hl hi; omega

/-- Only round `j` writes `A_j[l]`'s lin-id word. -/
theorem roundW_copy {j l i : ℕ} (hl : l < lanes) (h : RoundW i (tWord j l + 32)) : i = j := by
  obtain ⟨l', hl', h⟩ := h
  unfold LaneW tWord at h; unfold lanes at hl hl'; omega

/-- `tWord j l < 2048` for a round `j` and a lane `l`. -/
theorem tWord_lt {j l : ℕ} (hj : j < rounds) (hl : l < lanes) : tWord j l < 2048 := by
  unfold tWord; unfold rounds at hj; unfold lanes at hl; omega

/-- **`A₀` on `t_j[l]`'s word**: `!b[x+1, y]`. -/
theorem abA_prod (z : Array UInt64) {j l : ℕ} (hj : j < rounds) (hl : l < lanes) :
    (abA z)[tWord j l]? = some (~~~(blOf z j)[(l % 5 + 1) % 5 + 5 * (l / 5)]!) := by
  unfold abA
  refine fold_hit _ RoundW (tWord j l) 2048 (fun a j ↦ roundA_size z a j)
    (fun a i hi ↦ roundA_other z a i _ hi) j _ (fun a ha ↦ ?_) _ _ (firstA_size z) (List.mem_range.mpr hj)
    (fun i _ hi ↦ roundW_tWord hl hi)
  refine fold_hit (a2 z j) (fun i w ↦ LaneW j i w) (tWord j l) 2048 (fun a i ↦ a2_size z j a i)
    (fun a i hi ↦ a2_other z j a i _ hi) l _ (fun a' ha' ↦ ?_) _ _ ha (List.mem_range.mpr hl)
    (fun i hi hW ↦ laneW_tWord hl (List.mem_range.mp hi) hW)
  have hlt := tWord_lt hj hl
  unfold a2; split_ifs
  · rw [set!_other _ _ (by omega), set!_self _ _ (by omega)]
  · rw [set!_self _ _ (by omega)]

/-- **`B₀` on `t_j[l]`'s word**: `b[x+2, y]`. -/
theorem abB_prod (z : Array UInt64) {j l : ℕ} (hj : j < rounds) (hl : l < lanes) :
    (abB z)[tWord j l]? = some ((blOf z j)[(l % 5 + 2) % 5 + 5 * (l / 5)]!) := by
  unfold abB
  refine fold_hit _ RoundW (tWord j l) 2048 (fun b j ↦ roundB_size z b j)
    (fun b i hi ↦ roundB_other z b i _ hi) j _ (fun b hb ↦ ?_) _ _ (firstB_size z) (List.mem_range.mpr hj)
    (fun i _ hi ↦ roundW_tWord hl hi)
  refine fold_hit (b2 z j) (fun i w ↦ LaneW j i w) (tWord j l) 2048 (fun b i ↦ b2_size z j b i)
    (fun b i hi ↦ b2_other z j b i _ hi) l _ (fun b' hb' ↦ ?_) _ _ hb (List.mem_range.mpr hl)
    (fun i hi hW ↦ laneW_tWord hl (List.mem_range.mp hi) hW)
  have hlt := tWord_lt hj hl
  unfold b2; split_ifs
  · rw [set!_other _ _ (by omega), set!_self _ _ (by omega)]
  · rw [set!_self _ _ (by omega)]

/-- **`A₀` on `A_j[l]`'s lin-id word**: `z`'s word. -/
theorem abA_copy (z : Array UInt64) {j l : ℕ} (hj : j + 1 < rounds) (hl : l < lanes) :
    (abA z)[tWord j l + 32]? = some z[tWord j l + 32]! := by
  unfold abA
  refine fold_hit _ RoundW (tWord j l + 32) 2048 (fun a j ↦ roundA_size z a j)
    (fun a i hi ↦ roundA_other z a i _ hi) j _ (fun a ha ↦ ?_) _ _ (firstA_size z)
    (List.mem_range.mpr (by omega)) (fun i _ hi ↦ roundW_copy hl hi)
  refine fold_hit (a2 z j) (fun i w ↦ LaneW j i w) (tWord j l + 32) 2048 (fun a i ↦ a2_size z j a i)
    (fun a i hi ↦ a2_other z j a i _ hi) l _ (fun a' ha' ↦ ?_) _ _ ha (List.mem_range.mpr hl)
    (fun i hi hW ↦ laneW_copy hl (List.mem_range.mp hi) hW)
  have hlt : tWord j l + 32 < 2048 := by unfold tWord; unfold rounds at hj; unfold lanes at hl; omega
  unfold a2; simp only [hj, ↓reduceIte]; rw [set!_self _ _ (by simp; omega)]

/-- **`B₀` on `A_j[l]`'s lin-id word**: `!0`. -/
theorem abB_copy (z : Array UInt64) {j l : ℕ} (hj : j + 1 < rounds) (hl : l < lanes) :
    (abB z)[tWord j l + 32]? = some (~~~0) := by
  unfold abB
  refine fold_hit _ RoundW (tWord j l + 32) 2048 (fun b j ↦ roundB_size z b j)
    (fun b i hi ↦ roundB_other z b i _ hi) j _ (fun b hb ↦ ?_) _ _ (firstB_size z)
    (List.mem_range.mpr (by omega)) (fun i _ hi ↦ roundW_copy hl hi)
  refine fold_hit (b2 z j) (fun i w ↦ LaneW j i w) (tWord j l + 32) 2048 (fun b i ↦ b2_size z j b i)
    (fun b i hi ↦ b2_other z j b i _ hi) l _ (fun b' hb' ↦ ?_) _ _ hb (List.mem_range.mpr hl)
    (fun i hi hW ↦ laneW_copy hl (List.mem_range.mp hi) hW)
  have hlt : tWord j l + 32 < 2048 := by unfold tWord; unfold rounds at hj; unfold lanes at hl; omega
  unfold b2; simp only [hj, ↓reduceIte]; rw [set!_self _ _ (by simp; omega)]

/-! ## The port's words -/

/-- The rounds write no word below `128`, nor any word outside their products and lin-id rows. -/
theorem not_roundW (w : ℕ) (hw : w < 128 ∨ ¬ ∃ j < rounds, ∃ l < lanes, LaneW j l w) (j : ℕ) (hj : j < rounds) :
    ¬ RoundW j w := by
  rintro ⟨l, hl, h⟩
  rcases hw with hw | hw
  · unfold LaneW tWord at h; omega
  · exact hw ⟨j, hj, l, hl, h⟩

/-- The first loop's steps write only their own word. -/
theorem a1_other (z a : Array UInt64) (i w : ℕ) (h : i ≠ w) : (a1 z a i)[w]? = a[w]? := by
  unfold a1; split_ifs <;> first | rfl | exact set!_other _ _ h

theorem b1_other (z b : Array UInt64) (i w : ℕ) (h : i ≠ w) : (b1 z b i)[w]? = b[w]? := by
  unfold b1; split_ifs <;> first | rfl | exact set!_other _ _ h

/-- A constant row of the port (every quad's `Y`, the `x` quad's `X`, `V`). -/
def ConstRow (w : ℕ) : Prop := w % 4 = roleY ∨ w / 4 = xQuad ∧ w % 4 ≠ roleC

instance (w : ℕ) : Decidable (ConstRow w) := by unfold ConstRow; infer_instance

theorem first_hit (step : Array UInt64 → ℕ → Array UInt64) (hsize : ∀ a w, (step a w).size = a.size)
    (hother : ∀ a i w, i ≠ w → (step a i)[w]? = a[w]?) (w : ℕ) (hw : w < 128) (v : UInt64)
    (hv : ∀ a : Array UInt64, a.size = 2048 → (step a w)[w]? = some v) :
    ((List.range (4 * quads)).foldl step (Array.replicate words 0))[w]? = some v :=
  fold_hit step (fun i w ↦ i = w) w 2048 hsize (fun a i hi ↦ hother a i w hi) w v hv _ _ (by rw [Array.size_replicate, words_eq'])
    (List.mem_range.mpr (by unfold quads; omega)) (fun _ _ h ↦ h)

theorem rounds_keep (step : Array UInt64 → ℕ → Array UInt64)
    (hstep : ∀ a i w, ¬ RoundW i w → (step a i)[w]? = a[w]?) (w : ℕ)
    (hw : w < 128 ∨ ¬ ∃ j < rounds, ∃ l < lanes, LaneW j l w) (a : Array UInt64) :
    ((List.range rounds).foldl step a)[w]? = a[w]? :=
  fold_other step RoundW w (fun a i hi ↦ hstep a i w hi) _ a
    (fun i hi ↦ not_roundW w hw i (List.mem_range.mp hi))

/-- **`A₀` on a port word** of a constant or lin-id row: `z`'s word. -/
theorem abA_port (z : Array UInt64) {w : ℕ} (hw : w < 128) (h : ConstRow w ∨ w / 4 < lanes) :
    (abA z)[w]? = some z[w]! := by
  unfold abA
  rw [rounds_keep _ (fun a i w hi ↦ roundA_other z a i w hi) w (Or.inl hw)]
  refine first_hit (a1 z) (a1_size z) (a1_other z) w hw _ (fun a ha ↦ ?_)
  unfold a1; unfold ConstRow at h
  split_ifs with h1 h2
  · exact set!_self _ _ (by omega)
  · exact set!_self _ _ (by omega)
  · exact absurd (h.resolve_left h1) h2

/-- **`B₀` on a port word** of a constant row: `z`'s word. -/
theorem abB_const (z : Array UInt64) {w : ℕ} (hw : w < 128) (h : ConstRow w) :
    (abB z)[w]? = some z[w]! := by
  unfold abB
  rw [rounds_keep _ (fun b i w hi ↦ roundB_other z b i w hi) w (Or.inl hw)]
  refine first_hit (b1 z) (b1_size z) (b1_other z) w hw _ (fun b hb ↦ ?_)
  unfold b1; unfold ConstRow at h
  simp only [h, ↓reduceIte]; exact set!_self _ _ (by omega)

/-- **`B₀` on a port word** of a lin-id row: `!0`. -/
theorem abB_linId (z : Array UInt64) {w : ℕ} (hw : w < 128) (h1 : ¬ ConstRow w) (h2 : w / 4 < lanes) :
    (abB z)[w]? = some (~~~0) := by
  unfold abB
  rw [rounds_keep _ (fun b i w hi ↦ roundB_other z b i w hi) w (Or.inl hw)]
  refine first_hit (b1 z) (b1_size z) (b1_other z) w hw _ (fun b hb ↦ ?_)
  unfold b1; unfold ConstRow at h1
  simp only [h1, h2, ↓reduceIte]; exact set!_self _ _ (by omega)

/-- **Every other word** of `A₀` is `0`. -/
theorem abA_zero (z : Array UInt64) {w : ℕ} (hw : w < 2048) (h1 : ¬ (w < 128 ∧ (ConstRow w ∨ w / 4 < lanes)))
    (h2 : ¬ ∃ j < rounds, ∃ l < lanes, LaneW j l w) : (abA z)[w]? = some 0 := by
  unfold abA
  rw [rounds_keep _ (fun a i w hi ↦ roundA_other z a i w hi) w (Or.inr h2),
    fold_other (a1 z) (fun i w ↦ i = w ∧ (ConstRow w ∨ w / 4 < lanes)) w ?_ _ _
      (fun i hi hW ↦ h1 ⟨by have := List.mem_range.mp hi; rw [hW.1] at this; unfold quads at this; omega, hW.2⟩)]
  · simp [hw, words_eq']
  · intro a i hi
    by_cases hiw : i = w
    · subst hiw
      have hn := not_and.mp hi rfl
      unfold ConstRow at hn
      unfold a1
      simp only [(not_or.mp hn).1, (not_or.mp hn).2, ↓reduceIte]
    · exact a1_other z a i w hiw

/-- **Every other word** of `B₀` is `0`. -/
theorem abB_zero (z : Array UInt64) {w : ℕ} (hw : w < 2048) (h1 : ¬ (w < 128 ∧ (ConstRow w ∨ w / 4 < lanes)))
    (h2 : ¬ ∃ j < rounds, ∃ l < lanes, LaneW j l w) : (abB z)[w]? = some 0 := by
  unfold abB
  rw [rounds_keep _ (fun b i w hi ↦ roundB_other z b i w hi) w (Or.inr h2),
    fold_other (b1 z) (fun i w ↦ i = w ∧ (ConstRow w ∨ w / 4 < lanes)) w ?_ _ _
      (fun i hi hW ↦ h1 ⟨by have := List.mem_range.mp hi; rw [hW.1] at this; unfold quads at this; omega, hW.2⟩)]
  · simp [hw, words_eq']
  · intro b i hi
    by_cases hiw : i = w
    · subst hiw
      have hn := not_and.mp hi rfl
      unfold ConstRow at hn
      unfold b1
      simp only [(not_or.mp hn).1, (not_or.mp hn).2, ↓reduceIte]
    · exact b1_other z b i w hiw

end Pi1.Complete.FlockWitness

end

/-- info: 'Pi1.Complete.FlockWitness.blockAB_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.FlockWitness.blockAB_eq
