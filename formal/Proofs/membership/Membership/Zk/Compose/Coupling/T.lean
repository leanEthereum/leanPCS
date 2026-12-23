module

public import Membership.Zk.Compose.Coupling.W

/-!
# `T`'s masks: the honest prover's draws and the uniform table

The honest prover (`Spec.Membership.proveCellsWith`, `crates/membership/quotient/src/v5z/layout.rs`'s
`kernel_masks`) draws `T`'s masks chunk by chunk (`tDraws`: for each masked lane and each chunk of `2^14` in-lane
positions with masked positions, `4` words a position at `a = 1`, one, `μ`, at `a = 0`) and stores each in the entry
`lane · chunks + c`; `tMasksWith` is that part of the prover, word for word. The zero-knowledge layout reads them from
one table of `2^28` uniform words, chunk `c` of lane `lane` at its own `2^16` positions (`tMaskWords`,
`PcsUse.Zk.Layouts`). `tTable` reads `μ` three times (slots `0`, `2`, `3`), the same word both ways.

**`tTable_sameLaw`**: at the deployed size (`m = 24`), with fresh uniform words for the prover's draws, `T`'s table
has the same law both ways, for any data: both are `tTable` of the words the table reads (`tRead`), the prover's
chunks uniform on the lists of their lengths and the table's words at the chunks' positions, in distinct blocks of
`2^16`, likewise.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Membership.Zk.Compose

open LeanVM.Parameters LeanPcs LeanPcs.Zk.Masked Spec.Membership

/-- **The honest prover's draws of `T`'s masks** (`proveCellsWith`, word for word): each chunk of `tDraws mv` drawn
and stored at `lane · chunks + c`. -/
def tMasksWith {M : Type → Type} [Monad M] (draw : UInt64 → Nat → M (List K)) (mv : Nat) :
    M (Array (Array K)) := do
  let chunks := 2 ^ kernelBits mv / maskChunk mv
  let mut tMasks : Array (Array K) := Array.replicate (64 * chunks) #[]
  for (lane, c, stream, count) in tDraws mv do
    tMasks := tMasks.set! (lane * chunks + c) (← draw stream count).toArray
  return tMasks

/-- The entry of a chunk's draw in the prover's array. -/
def tKey (mv : Nat) (e : Nat × Nat × UInt64 × Nat) : Nat := e.1 * (2 ^ kernelBits mv / maskChunk mv) + e.2.1

/-- **The prover's draws of `T`'s masks are its chunks drawn in order, then stored.** -/
theorem tMasksWith_eq {M : Type → Type} [Monad M] [LawfulMonad M] (draw : UInt64 → Nat → M (List K))
    (mv : Nat) :
    tMasksWith draw mv =
      (fun ws ↦ setAll (tKey mv) (tDraws mv) ws
          (Array.replicate (64 * (2 ^ kernelBits mv / maskChunk mv)) #[])) <$>
        (tDraws mv).mapM fun e ↦ draw e.2.2.1 e.2.2.2 := by
  unfold tMasksWith
  dsimp only
  rw [forIn_set_eq (tKey mv) (fun e ↦ draw e.2.2.1 e.2.2.2) _ (fun _ _ ↦ by simp [tKey]), bind_pure]

/-! ## At the deployed size -/

theorem chunks_t : 2 ^ kernelBits tKernel / maskChunk tKernel = 64 := rfl

/-- The count of a chunk's draw. -/
abbrev tCount (e : Nat × Nat × UInt64 × Nat) : Nat := e.2.2.2

/-- The positions of chunk `e.2.1` of lane `e.1` in the uniform table (`tMaskWords`). -/
def tAt (e : Nat × Nat × UInt64 × Nat) (k : Nat) : Nat := e.1 * 4194304 + e.2.1 * 65536 + k

/-- A word of the masks of a chunk, read from the uniform table (`tMaskWords`). -/
theorem tMaskWords_getD' (masks : Array K) (L c k : Nat) (hk : k < 65536) :
    (tMaskWords tKernel masks L c).getD k 0 = masks.getD (L * 4194304 + c * 65536 + k) 0 := by
  have hk' : k < 4 * maskChunk tKernel := by rw [show maskChunk tKernel = 16384 from rfl]; omega
  unfold tMaskWords
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hk', Option.getD_some]
  simp only [show kernelBits tKernel = 20 from rfl, show maskChunk tKernel = 16384 from rfl]
  norm_num

/-- **What `T`'s masks read of the uniform table**: the words at each chunk's positions, chunk by chunk. -/
def tRead (v : Vector K (2 ^ (tDataVars + 2))) : List (List K) :=
  (tDraws tKernel).map fun e ↦ runAt v (tAt e) e.2.2.2

/-- The chunks' positions, in order. -/
def tPositions : List Nat := (tDraws tKernel).flatMap fun e ↦ (List.range e.2.2.2).map (tAt e)

/-- **A chunk's draw**: a masked lane, a chunk with masked positions, `4` words a position at `a = 1`. -/
theorem mem_tDraws {e : Nat × Nat × UInt64 × Nat} :
    e ∈ tDraws tKernel ↔ ∃ lane < 64, tLaneMasked (lane % 2) (lane / 2) = true ∧ ∃ c < 64,
      maskedInChunk tKernel (lane / 2) c ≠ 0 ∧
      e = (lane, c, Spec.Chacha.streamT + (lane.toUInt64 <<< 24) + c.toUInt64,
        if lane % 2 = 1 then 4 * maskedInChunk tKernel (lane / 2) c else maskedInChunk tKernel (lane / 2) c) := by
  simp only [tDraws, chunks_t, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_filterMap]
  constructor
  · rintro ⟨lane, ⟨hl, hm⟩, c, hc, h⟩
    by_cases h0 : maskedInChunk tKernel (lane / 2) c = 0
    · simp [h0] at h
    · simp only [h0, ↓reduceIte, Option.some.injEq] at h
      exact ⟨lane, hl, hm, c, hc, h0, h.symm⟩
  · rintro ⟨lane, hl, hm, c, hc, h0, rfl⟩
    exact ⟨lane, ⟨hl, hm⟩, c, hc, by simp only [h0, ↓reduceIte]⟩

theorem maskedInChunk_le (g c : Nat) : maskedInChunk tKernel g c ≤ 16384 := by
  unfold maskedInChunk
  split_ifs
  · exact le_rfl
  · exact min_le_right _ _

theorem tKey_lt {e : Nat × Nat × UInt64 × Nat} (he : e ∈ tDraws tKernel) : tKey tKernel e < 4096 := by
  obtain ⟨lane, hl, -, c, hc, -, rfl⟩ := mem_tDraws.mp he
  simp only [tKey, chunks_t]
  omega

theorem tCount_le {e : Nat × Nat × UInt64 × Nat} (he : e ∈ tDraws tKernel) : tCount e ≤ 65536 := by
  obtain ⟨lane, -, -, c, -, -, rfl⟩ := mem_tDraws.mp he
  have := maskedInChunk_le (lane / 2) c
  simp only [tCount]
  split_ifs <;> omega

/-- **The chunks' entries are distinct.** -/
theorem nodup_tKeys : ((tDraws tKernel).map (tKey tKernel)).Nodup := by
  unfold tDraws
  rw [List.map_flatMap]
  refine nodup_flatMap_div _ id _ 64 (by simpa using List.nodup_range.filter _) (fun lane _ ↦ ?_)
    (fun lane _ p hp ↦ ?_)
  · rw [List.map_filterMap]
    refine List.Nodup.filterMap (fun c c' b hb hb' ↦ ?_) List.nodup_range
    by_cases h0 : maskedInChunk tKernel (lane / 2) c = 0 <;>
      by_cases h0' : maskedInChunk tKernel (lane / 2) c' = 0 <;>
      simp [h0, h0', tKey, chunks_t] at hb hb'
    omega
  · simp only [List.mem_map, List.mem_filterMap, List.mem_range, chunks_t] at hp
    obtain ⟨e, ⟨c, hc, h⟩, rfl⟩ := hp
    by_cases h0 : maskedInChunk tKernel (lane / 2) c = 0
    · simp [h0] at h
    · simp only [h0, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp only [tKey, chunks_t, id]
      omega

/-- The chunks lie in distinct blocks of `2^16` words, block `lane · 64 + c`. -/
theorem tPositions_eq :
    tPositions = (tDraws tKernel).flatMap fun e ↦ (List.range e.2.2.2).map (tKey tKernel e * 65536 + ·) := by
  refine List.flatMap_congr fun e _ ↦ List.map_congr_left fun k _ ↦ ?_
  simp only [tAt, tKey]
  rw [chunks_t]
  ring

/-- **The chunks' positions are distinct.** -/
theorem nodup_tPositions : tPositions.Nodup := by
  rw [tPositions_eq]
  exact nodup_blocks _ (tKey tKernel) tCount 65536 nodup_tKeys fun e he ↦ tCount_le he

/-- **The chunks' positions are in the table.** -/
theorem lt_of_mem_tPositions {p : Nat} (hp : p ∈ tPositions) : p < 2 ^ (tDataVars + 2) := by
  rw [tPositions_eq] at hp
  have h := lt_of_mem_blocks (nb := 4096) (fun e he ↦ tKey_lt he) (fun e he ↦ tCount_le he) hp
  calc p < 4096 * 65536 := h
    _ = 2 ^ (tDataVars + 2) := rfl

/-- **What `T`'s masks read is uniform** on the lists of the chunks' lengths. -/
theorem tRead_zUniformOn : (tRead <$> uniformTable (tDataVars + 2)).ZUniformOn (Shape tCount (tDraws tKernel)) := by
  have hU := mapM_draws_zUniformOn tCount (tDraws tKernel)
  refine read_zUniformOn tRead List.flatten hU.1 hU.2.1 nodup_tPositions (fun _ ↦ lt_of_mem_tPositions)
    (fun v ↦ map_mem_shape tCount _ _ fun e _ ↦ by simp [runAt]) (fun v ↦ flatten_map_runAt v tAt tCount _)
    (flatten_injOn tCount _) fun ws hws ↦ ?_
  rw [length_flatten_of_shape tCount _ ws hws, tPositions]
  simp only [List.length_flatMap, List.length_map, List.length_range]

/-! ## The table both ways -/

/-- **`tTable` reads the masks of a chunk only at its masked positions**: the first `count` words (`μ`) at `a = 0`,
the first `4 · count` at `a = 1`, `count` the chunk's masked positions. -/
theorem tTable_congr (dt : TData) {Mk Mk' : Nat → Nat → Array K}
    (hM : ∀ lane < 64, ∀ c < 64, tLaneMasked (lane % 2) (lane / 2) = true →
      ∀ k < (if lane % 2 = 1 then 4 * maskedInChunk tKernel (lane / 2) c else maskedInChunk tKernel (lane / 2) c),
        (Mk lane c).getD k 0 = (Mk' lane c).getD k 0) :
    tTable tKernel dt Mk = tTable tKernel dt Mk' := by
  unfold tTable
  dsimp only
  congr 1
  funext i
  have hi : i.val < 268435456 := i.isLt
  simp only [show kernelBits tKernel = 20 from rfl, show maskChunk tKernel = 16384 from rfl]
  have hlane : i.val / 2 ^ (20 + 2) < 64 := by norm_num; omega
  have hc : i.val % 2 ^ 20 / 16384 < 64 := by norm_num; omega
  have hf : i.val / 2 ^ 20 % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize i.val / 2 ^ (20 + 2) = lane at hlane ⊢
  generalize i.val % 2 ^ 20 / 16384 = c at hc ⊢
  generalize i.val / 2 ^ 20 % 4 = f at hf ⊢
  generalize i.val % 2 ^ 20 % 16384 = j
  have key : ∀ k, (tLaneMasked (lane % 2) (lane / 2) && decide (j < maskedInChunk tKernel (lane / 2) c)) = true →
      k < (if lane % 2 = 1 then 4 * maskedInChunk tKernel (lane / 2) c else maskedInChunk tKernel (lane / 2) c) →
      (Mk lane c).getD k 0 = (Mk' lane c).getD k 0 := fun k hon hk ↦ by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hon
    exact hM lane hlane c hc hon.1 k hk
  split_ifs with ha hon hf3 hon' hf1 hon''
  · refine key _ hon ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hon
    simp only [ha, ↓reduceIte]
    have h4 : (f + 1) * maskedInChunk tKernel (lane / 2) c ≤ 4 * maskedInChunk tKernel (lane / 2) c :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_one_mul] at h4
    omega
  · rfl
  · refine key _ hon' ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hon'
    simp only [ha, ↓reduceIte]
    exact hon'.2
  · rfl
  · rfl
  · rw [key _ hon'' (by simp only [Bool.and_eq_true, decide_eq_true_eq] at hon''; simp only [ha, ↓reduceIte]; exact hon''.2)]
  · rfl

theorem tRead_eq (v : Vector K (2 ^ (tDataVars + 2))) :
    tRead v = (tDraws tKernel).map fun e ↦ runAt v (tAt e) e.2.2.2 := rfl

/-- **The layout's `T` is `tTable` of what it reads**, stored as the prover stores its chunks. -/
theorem tTable_read (dt : TData) (v : Vector K (2 ^ (tDataVars + 2))) :
    tTable tKernel dt (tMaskWords tKernel v.toArray) =
      tTable tKernel dt fun lane c ↦ (setAll (tKey tKernel) (tDraws tKernel) (tRead v)
        (Array.replicate (64 * (2 ^ kernelBits tKernel / maskChunk tKernel)) #[])).getD
          (lane * (2 ^ kernelBits tKernel / maskChunk tKernel) + c) #[] := by
  refine tTable_congr dt fun lane hlane c hc hm k hk ↦ ?_
  have h0 : maskedInChunk tKernel (lane / 2) c ≠ 0 := by
    intro h0
    rw [h0] at hk
    split_ifs at hk <;> omega
  have hmem := mem_tDraws.mpr ⟨lane, hlane, hm, c, hc, h0, rfl⟩
  have h := getD_setAll_map (tKey tKernel) (fun e ↦ runAt v (tAt e) e.2.2.2)
    (Array.replicate (64 * (2 ^ kernelBits tKernel / maskChunk tKernel)) #[]) nodup_tKeys hmem
    (by simp only [tKey, chunks_t, Array.size_replicate]; omega)
  simp only [tKey] at h
  rw [tRead_eq, h, runAt_getD v _ hk]
  have hk' : k < 65536 := by
    have := maskedInChunk_le (lane / 2) c
    split_ifs at hk <;> omega
  rw [tMaskWords_getD' _ _ _ _ hk']
  rfl

/-- **`T`'s masks: the honest prover's draws and the uniform table have the same law.** At the deployed size, with
fresh uniform words for the prover's draws (`draws count uniformWord`), the table `proveCellsWith` commits, `tTable`
of the data and of its chunks, has the law of `IsTLayout`'s table, `tTable` of the data and of the masks read from a
uniform table (`tMaskWords`), for any data. -/
theorem tTable_sameLaw (dt : TData) :
    Rpm.Coins.ZSameLaw
      ((fun a : Array (Array K) ↦
          tTable tKernel dt fun lane c ↦ a.getD (lane * (2 ^ kernelBits tKernel / maskChunk tKernel) + c) #[]) <$>
        tMasksWith (fun _ count ↦ draws count uniformWord) tKernel)
      ((fun masks : Vector K (2 ^ (tDataVars + 2)) ↦ tTable tKernel dt (tMaskWords tKernel masks.toArray)) <$>
        uniformTable (tDataVars + 2)) := by
  have hsame := Rpm.Coins.ZSameLaw.of_uniformOn (mapM_draws_zUniformOn tCount (tDraws tKernel)) tRead_zUniformOn
  rw [tMasksWith_eq, Functor.map_map]
  have e : (fun masks : Vector K (2 ^ (tDataVars + 2)) ↦ tTable tKernel dt (tMaskWords tKernel masks.toArray)) <$>
      uniformTable (tDataVars + 2) =
      (fun ws : List (List K) ↦ tTable tKernel dt fun lane c ↦ (setAll (tKey tKernel) (tDraws tKernel) ws
        (Array.replicate (64 * (2 ^ kernelBits tKernel / maskChunk tKernel)) #[])).getD
          (lane * (2 ^ kernelBits tKernel / maskChunk tKernel) + c) #[]) <$>
        (tRead <$> uniformTable (tDataVars + 2)) := by
    rw [Functor.map_map]
    exact congrArg (· <$> uniformTable (tDataVars + 2)) (funext fun v ↦ tTable_read dt v)
  rw [e]
  exact zSameLaw_map hsame _

/-- info: 'Membership.Zk.Compose.tTable_sameLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tTable_sameLaw

end Membership.Zk.Compose

end
