module

public import Pi1.Proof.SetupFitsChain
public import Pi1.Proof.SetupFitsColumns
public import Pi1.Proof.CopyLayout
public import Pi1.Proof.Parts.Pi1

/-!
# The setup fits π1's argument

Each column that the bus reads is a column of `C1`, of `C2` or of `F` (`ColumnFrom`), so it lies in its stack and has
at most `max G (m + 1)` variables when the copy blocks have (`layoutOf_fits`). The blocks and the shuffle tags are
aligned and apart, `σ` permutes the positions (`positions_bijOn`) and `F` holds its tags (`polyAt_setupFixed`), so the
layout is a `CopyLayout` (`layoutOf_copy`). Hence **`setupFitsOf`**.
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters Spec.Pi1 Pi1.Statement
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit (Circuit)

variable (c : Circuit) (bytecode : List UInt64) (root : Spec.Bytes)

/-! ## The columns -/

/-- A column of `C1`, of `C2`, or of `F` other than the bytecode. -/
def ColumnFrom (column : Column) : Prop :=
  (∃ k : ℕ, column = (c1Placed c).1[k]!) ∨ (∃ k : ℕ, column = (c2Placed c).1[k]!) ∨
    ∃ k : ℕ, k ≠ 69 ∧ column = (fPlaced c bytecode).1[k]!

theorem c1_columnFrom (k : ℕ) : ColumnFrom c bytecode (c1Placed c).1[k]! := Or.inl ⟨k, rfl⟩

theorem c2_columnFrom (k : ℕ) : ColumnFrom c bytecode (c2Placed c).1[k]! := Or.inr (Or.inl ⟨k, rfl⟩)

theorem limbs_c1_columnFrom {k : ℕ} {column : Column} (h : column ∈ limbsFrom (c1Placed c).1 k) :
    ColumnFrom c bytecode column := by
  obtain ⟨j, -, rfl⟩ := mem_limbsFrom h
  exact c1_columnFrom c bytecode _

theorem limbs_c2_columnFrom {k : ℕ} {column : Column} (h : column ∈ limbsFrom (c2Placed c).1 k) :
    ColumnFrom c bytecode column := by
  obtain ⟨j, -, rfl⟩ := mem_limbsFrom h
  exact c2_columnFrom c bytecode _

/-! ## The fields of the layout -/

theorem layoutOf_operands : (layoutOf c bytecode root).operands =
    (List.range 4).map fun x ↦ limbsFrom (c1Placed c).1 (Spec.Pi1.ports + 3 * x) := by
  unfold layoutOf
  dsimp only

theorem layoutOf_masks :
    (layoutOf c bytecode root).masks = (List.range 4).map fun x ↦ (fPlaced c bytecode).1[64 + x]! := by
  unfold layoutOf
  dsimp only
  rw [blockVars_length]

theorem layoutOf_lanes : (layoutOf c bytecode root).lanes = (c1Placed c).1.take Spec.Pi1.ports := by
  unfold layoutOf
  dsimp only

theorem layoutOf_raw : (layoutOf c bytecode root).raw = rawOf c := by
  unfold layoutOf
  dsimp only

theorem layoutOf_quotient : (layoutOf c bytecode root).quotient = limbsFrom (c2Placed c).1 372 := by
  unfold layoutOf
  dsimp only
  rw [c2Sizes_length]

theorem layoutOf_pack : (layoutOf c bytecode root).pack = limbsFrom (c1Placed c).1 (Spec.Pi1.ports + 12) := by
  unfold layoutOf
  dsimp only

theorem layoutOf_bytecode : (layoutOf c bytecode root).bytecode = (fPlaced c bytecode).1[69]! := by
  unfold layoutOf
  dsimp only
  rw [blockVars_length]

theorem layoutOf_records : (layoutOf c bytecode root).records =
    { vars := recordVars c, lev := (fPlaced c bytecode).1[68]!,
      fields := [limbsFrom (c1Placed c).1 (Spec.Pi1.ports + 15), limbsFrom (c1Placed c).1 (Spec.Pi1.ports + 18)],
      ord := (c1Placed c).1[Spec.Pi1.ports + 21]!, offset := (offsetsOf c)[61]!,
      b := limbsFrom (c2Placed c).1 366, q := limbsFrom (c2Placed c).1 369 } := by
  unfold layoutOf
  dsimp only
  rw [blockVars_length, copyLists_length]

theorem layoutOf_stacks : (layoutOf c bytecode root).«stacks» =
    [stackVars (c1Placed c).2, stackVars (c2Placed c).2, stackVars (fPlaced c bytecode).2] := by
  unfold layoutOf
  dsimp only

theorem layoutOf_gateVars : (layoutOf c bytecode root).gateVars = gateVarsOf c := by
  unfold layoutOf
  dsimp only

theorem layoutOf_packs : (layoutOf c bytecode root).packs = packsOf c := by
  unfold layoutOf
  dsimp only

theorem setupOf_layout (shape : Spec.Bytes) : (setupOf c bytecode shape root).layout = layoutOf c bytecode root := by
  unfold setupOf
  dsimp only

theorem setupOf_fixed (shape : Spec.Bytes) : (setupOf c bytecode shape root).fixed = fixedOf c bytecode := by
  unfold setupOf
  dsimp only

/-! ## The columns that the bus reads -/

/-- **The columns that the bus reads** are columns of `C1`, `C2` and `F`. -/
theorem columnsAtT_from {column : Column} (h : column ∈ columnsAtT (layoutOf c bytecode root)) :
    ColumnFrom c bytecode column := by
  simp only [columnsAtT, layoutOf_operands, layoutOf_masks, layoutOf_lanes, layoutOf_quotient, layoutOf_blocks,
    layoutOf_records, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ((((((h | h) | h) | h) | h) | h) | rfl) | h
  · obtain ⟨l, hl, h⟩ := List.mem_flatten.mp h
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hl
    exact limbs_c1_columnFrom c bytecode h
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    rw [List.mem_range] at hx
    exact Or.inr (Or.inr ⟨_, by omega, rfl⟩)
  · obtain ⟨k, rfl⟩ := mem_getElem! (List.mem_of_mem_take h)
    exact c1_columnFrom c bytecode k
  · exact limbs_c2_columnFrom c bytecode h
  · obtain ⟨block, hblock, h⟩ := List.mem_flatMap.mp h
    obtain ⟨x, hx, rfl⟩ := (mem_blocksOf c bytecode).mp hblock
    simp only [blockAt, List.mem_append, List.mem_singleton] at h
    rcases h with ((h | rfl) | h) | h
    · exact limbs_c2_columnFrom c bytecode h
    · exact Or.inr (Or.inr ⟨x, by omega, rfl⟩)
    · rcases valuesOf_from c bytecode x h with ⟨k, rfl⟩ | ⟨k, hk, rfl⟩
      · exact c1_columnFrom c bytecode k
      · exact Or.inr (Or.inr ⟨k, hk, rfl⟩)
    · exact limbs_c2_columnFrom c bytecode h
  · exact limbs_c2_columnFrom c bytecode h
  · exact c1_columnFrom c bytecode _
  · exact limbs_c2_columnFrom c bytecode h

theorem f_vars_le {B : ℕ} (hB : ∀ t < 69, (fPlaced c bytecode).1[t]!.vars ≤ B) {k : ℕ} (hk : k ≠ 69) :
    (fPlaced c bytecode).1[k]!.vars ≤ B := by
  by_cases h : k < 70
  · exact hB k (by omega)
  · rw [getElem!_neg _ k (by rw [(fPlaced_spec c bytecode).1]; omega)]
    exact Nat.zero_le B

theorem f_stack_ne (k : ℕ) : (fPlaced c bytecode).1[k]!.stack ≠ c2 := by
  rcases place_getElem! Spec.Pi1.f 0 (fSizes c bytecode) k with ⟨h, -⟩ | h
  · rw [fPlaced, h]
    decide
  · rw [fPlaced, h]
    decide

theorem c1_stack_ne (k : ℕ) : (c1Placed c).1[k]!.stack ≠ c2 := by
  rcases place_getElem! Spec.Pi1.c1 _ (c1Sizes c) k with ⟨h, -⟩ | h
  · rw [c1Placed, h]
    decide
  · rw [c1Placed, h]
    decide

/-- **The lanes' degree is below the gate table's size.** -/
theorem lanes_lt : ((packsOf c).log + 2) * 2 ^ ((packsOf c).log + 3) < 2 ^ gateVarsOf c := by
  have h : ((packsOf c).log + 4 - 2) <<< ((packsOf c).log + 4 - 1) =
      ((packsOf c).log + 2) * 2 ^ ((packsOf c).log + 3) := by
    rw [Nat.shiftLeft_eq, show (packsOf c).log + 4 - 2 = (packsOf c).log + 2 by omega,
      show (packsOf c).log + 4 - 1 = (packsOf c).log + 3 by omega]
  rw [← h]
  exact Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right two_pos ((le_max_right _ _).trans (gateFloor_le_gateVars c)))

theorem lanes_le_gateVars : (packsOf c).log + 4 ≤ gateVarsOf c := by
  have h := lanes_lt c
  have h2 : 2 ^ ((packsOf c).log + 3) ≤ ((packsOf c).log + 2) * 2 ^ ((packsOf c).log + 3) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (h2.trans_lt h)
  omega

section Bounded

variable {c bytecode} (hb : ∀ x < 61, varsAt c x ≤ max (gateVarsOf c) (recordVars c + 1))
include hb

theorem fixed_vars_le {t : ℕ} (ht : t < 69) :
    (fPlaced c bytecode).1[t]!.vars ≤ max (gateVarsOf c) (recordVars c + 1) := by
  rw [fPlaced_vars c bytecode (by omega)]
  have h58 := hb 58 (by norm_num)
  simp only [varsAt, Nat.reduceLT, ↓reduceIte] at h58
  split_ifs with h1 h2 h3 h4
  · exact hb t h1
  · exact h58
  · exact le_max_left _ _
  · exact le_max_right _ _
  · omega

/-- **A column of `C1`, `C2` or `F` has at most `max G (m + 1)` variables.** -/
theorem columnFrom_vars {column : Column} (h : ColumnFrom c bytecode column) :
    column.vars ≤ max (gateVarsOf c) (recordVars c + 1) := by
  have h4 := hb 4 (by norm_num)
  have h54 := hb 54 (by norm_num)
  have hG := lanes_le_gateVars c
  simp only [varsAt, Nat.reduceLT, ↓reduceIte] at h4 h54
  rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, hk, rfl⟩
  · refine place_vars_le (fun s hs ↦ ?_) k
    simp only [c1Sizes, List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hs
    omega
  · refine place_vars_le (fun s hs ↦ ?_) k
    simp only [c2Sizes, List.mem_append, List.mem_flatMap, List.mem_replicate] at hs
    rcases hs with (⟨v, hv, -, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
      rw [← getElem!_pos _ i hi, blockVars_getElem! c (by rwa [blockVars_length] at hi)]
      exact hb i (by rwa [blockVars_length] at hi)
    · omega
    · omega
  · exact f_vars_le c bytecode (fun t ht ↦ fixed_vars_le hb ht) hk

end Bounded

/-! ## The layout fits its reads -/

theorem ports_eq : Spec.Pi1.ports = 50 := rfl

theorem c1_vars_lane {k : ℕ} (hk : k < 50) : (c1Placed c).1[k]!.vars = (packsOf c).log + 4 := by
  rw [c1_vars c (by omega), c1Sizes_getElem! c (by omega), ite_eq_left hk]

theorem c1_vars_gate {k : ℕ} (h1 : 50 ≤ k) (h2 : k < 62) : (c1Placed c).1[k]!.vars = gateVarsOf c := by
  rw [c1_vars c (by omega), c1Sizes_getElem! c (by omega), ite_eq_right (by omega), ite_eq_left h2]

theorem c1_vars_pack {k : ℕ} (h1 : 62 ≤ k) (h2 : k < 65) : (c1Placed c).1[k]!.vars = packVars c := by
  rw [c1_vars c (by omega), c1Sizes_getElem! c (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left h2]

theorem c1_vars_record {k : ℕ} (h1 : 65 ≤ k) (h2 : k < 71) : (c1Placed c).1[k]!.vars = recordVars c + 1 := by
  rw [c1_vars c (by omega), c1Sizes_getElem! c (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left h2]

/-- **The value columns of block `x`** have the block's variables. -/
theorem value_vars {x : ℕ} (hx : x < 61) {column : Column} (h : column ∈ (blockAt c bytecode x).value) :
    column.vars = (blockAt c bytecode x).vars := by
  rw [blockAt_vars c bytecode hx]
  change column ∈ (valuesOf c bytecode)[x]! at h
  rcases (show x < 4 ∨ (4 ≤ x ∧ x < 54) ∨ (54 ≤ x ∧ x < 57) ∨ 57 ≤ x by omega) with
    hx' | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1
  · rw [valuesOf_gate c bytecode hx'] at h
    obtain ⟨j, hj, rfl⟩ := mem_limbsFrom h
    rw [c1_vars_gate c (by rw [ports_eq]; omega) (by rw [ports_eq]; omega), varsAt, ite_eq_left hx']
  · obtain ⟨l, rfl⟩ : ∃ l, x = 4 + l := ⟨x - 4, by omega⟩
    rw [valuesOf_lane c bytecode (by omega), List.mem_singleton] at h
    rw [h, c1_vars_lane c (by omega), varsAt, ite_eq_right (by omega), ite_eq_left (by omega)]
  · obtain ⟨j, rfl⟩ : ∃ j, x = 54 + j := ⟨x - 54, by omega⟩
    rw [valuesOf_limb c bytecode (by omega), List.mem_singleton] at h
    rw [h, c1_vars_pack c (by rw [ports_eq]; omega) (by rw [ports_eq]; omega), varsAt, ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega)]
  · obtain ⟨k, rfl⟩ : ∃ k, x = 57 + k := ⟨x - 57, by omega⟩
    rw [valuesOf_tail c bytecode (by omega)] at h
    have hk : k < 4 := by omega
    interval_cases k <;>
      simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] at h <;>
      obtain ⟨j, hj, rfl⟩ := mem_limbsFrom h
    · rw [c1_vars_pack c (by rw [ports_eq]; omega) (by rw [ports_eq]; omega)]
      simp only [varsAt, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte]
    · rw [fPlaced_vars c bytecode (t := 61 + j) (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      simp only [varsAt, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte]
    · rw [c1_vars_record c (by rw [ports_eq]; omega) (by rw [ports_eq]; omega)]
      simp only [varsAt, Nat.reduceAdd, Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte]
    · rw [c1_vars_record c (by rw [ports_eq]; omega) (by rw [ports_eq]; omega)]
      simp only [varsAt, Nat.reduceAdd, Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte]

theorem offsets_ne {x y : ℕ} (hx : x < 63) (hy : y < 63) (hne : x ≠ y) : (offsetsOf c)[x]! ≠ (offsetsOf c)[y]! := by
  have := Nat.two_pow_pos (varsAt c x)
  have := Nat.two_pow_pos (varsAt c y)
  rcases block_apart c hx hy hne with h | h <;> omega

/-- **The layout's columns fit their reads.** -/
theorem layoutOf_fits (hb : ∀ x < 61, varsAt c x ≤ max (gateVarsOf c) (recordVars c + 1)) :
    LayoutFits (layoutOf c bytecode root) where
  digits _ h := by
    rw [layoutOf_gateVars, layoutOf_records]
    exact (columnFrom_vars hb (columnsAtT_from c bytecode root h)).trans (Nat.le_succ _)
  blocks block h := by
    rw [layoutOf_blocks] at h
    obtain ⟨x, hx, rfl⟩ := (mem_blocksOf c bytecode).mp h
    rw [layoutOf_gateVars, layoutOf_records]
    exact ⟨by rw [blockAt_vars c bytecode hx]; exact hb x hx, fun _ h ↦ value_vars c bytecode hx h⟩
  records column h := by
    simp only [layoutOf_records, List.mem_cons, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.mem_append] at h ⊢
    rcases h with rfl | h | h
    · rw [fPlaced_vars c bytecode (t := 68) (by omega)]
      rfl
    all_goals
      obtain ⟨j, hj, rfl⟩ := mem_limbsFrom h
      exact c1_vars_record c (by rw [ports_eq]; omega) (by rw [ports_eq]; omega)
  offsets := by
    have h : (layoutOf c bytecode root).records.offset :: (layoutOf c bytecode root).blocks.map (·.offset) =
        (61 :: List.range 61).map fun x ↦ (offsetsOf c)[x]! := by
      rw [layoutOf_blocks, blocksOf_eq, List.map_map, List.map_cons, layoutOf_records]
      rfl
    rw [h]
    refine List.Nodup.map_on (fun x hx y hy hxy ↦ ?_) (by decide)
    by_contra hne
    exact offsets_ne c (x := x) (y := y) (by simp only [List.mem_cons, List.mem_range] at hx; omega)
      (by simp only [List.mem_cons, List.mem_range] at hy; omega) hne hxy

/-! ## The copy layout -/

/-- The words of block `b`, the ports for the public block. -/
def rangeOf (b : ℕ) : ℕ × ℕ :=
  ((offsetsOf c)[b]!, (offsetsOf c)[b]! + if b = 62 then (portNodes c).length else 2 ^ varsAt c b)

theorem ranges_eq : ranges (layoutOf c bytecode root) = (List.range 61 ++ [62, 61]).map (rangeOf c) := by
  rw [ranges, List.map_append]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · rw [layoutOf_blocks, blocksOf_eq, List.map_map]
    refine List.map_congr_left fun x hx ↦ ?_
    rw [List.mem_range] at hx
    simp only [Function.comp_apply, rangeOf, blockAt_vars c bytecode hx, show x ≠ 62 by omega, ↓reduceIte]
    rfl
  · simp only [layoutOf_public, layoutOf_ports_length, layoutOf_records, List.map_cons, List.map_nil, rangeOf,
      ↓reduceIte, Nat.reduceEqDiff, varsAt, Nat.reduceLT]

theorem rangeOf_apart {a b : ℕ} (ha : a < 63) (hb : b < 63) (hne : a ≠ b) :
    (rangeOf c a).2 ≤ (rangeOf c b).1 ∨ (rangeOf c b).2 ≤ (rangeOf c a).1 := by
  have hlen (b : ℕ) : (if b = 62 then (portNodes c).length else 2 ^ varsAt c b) ≤ 2 ^ varsAt c b := by
    split_ifs with h
    · subst h
      rw [varsAt_public c]
      exact le_two_pow_bits _
    · exact le_rfl
  have h1 := hlen a
  have h2 := hlen b
  simp only [rangeOf]
  rcases block_apart c ha hb hne with h | h <;> omega

/-- **The blocks, the ports and the shuffle tags are apart.** -/
theorem ranges_pairwise : (ranges (layoutOf c bytecode root)).Pairwise fun a b ↦ a.2 ≤ b.1 ∨ b.2 ≤ a.1 := by
  rw [ranges_eq, List.pairwise_map]
  have hnd : (List.range 61 ++ [62, 61]).Nodup := by decide
  refine List.Pairwise.imp_of_mem (fun {a b} ha hb hne ↦ rangeOf_apart c ?_ ?_ hne) hnd
  · simp only [List.mem_append, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at ha
    omega
  · simp only [List.mem_append, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hb
    omega

theorem block_aligned {b : ℕ} (hb : b < 63) : 2 ^ varsAt c b ∣ (offsetsOf c)[b]! := by
  rw [offsets_eq c hb, ← placed_sizes c hb]
  exact place_aligned 0 0 _ b

section Positions

variable {c bytecode} {L : Layout} (hblocks : L.blocks = blocksOf c bytecode)
  (hpublic : L.«public» = (offsetsOf c)[62]!) (hports : L.ports.length = (portNodes c).length)
include hblocks hpublic hports

theorem positions_lt_placed {p : ℕ} (hp : p ∈ positions L) : p < (placed c).2 := by
  rcases (mem_positions L p).mp hp with ⟨X, hX, h1, h2⟩ | ⟨h1, h2⟩
  · rw [hblocks] at hX
    obtain ⟨x, hx, rfl⟩ := (mem_blocksOf c bytecode).mp hX
    have := block_end c (b := x) (by omega)
    rw [blockAt_vars c bytecode hx] at h2
    simp only [blockAt] at h2
    omega
  · rw [hpublic, hports] at h2
    have hend := block_end c (b := 62) (by omega)
    have := le_two_pow_bits (portNodes c).length
    rw [varsAt_public] at hend
    omega

theorem uses_mem_positions {j : ℕ} (hj : j < (usesOf c).length) : (usesOf c)[j]!.1 ∈ positions L := by
  obtain ⟨b, hb, i, hi, hn, hp⟩ := (mem_usesOf c).mp (usesOf_getElem!_mem (c := c) hj)
  rw [hp, mem_positions]
  rcases (show b < 61 ∨ b = 61 ∨ b = 62 by omega) with hb | rfl | rfl
  · left
    refine ⟨blockAt c bytecode b, by rw [hblocks]; exact (mem_blocksOf c bytecode).mpr ⟨b, hb, rfl⟩, ?_⟩
    rw [blockAt_vars c bytecode hb]
    simp only [blockAt]
    omega
  · simp only [nodeAt, Nat.reduceLT, ↓reduceIte, Nat.reduceEqDiff, lt_self_iff_false, reduceCtorEq] at hn
  · right
    simp only [nodeAt] at hn
    have := (List.getElem?_eq_some_iff.mp hn).1
    rw [hpublic, hports]
    omega

/-- **`σ` permutes the positions.** -/
theorem positions_bijOn :
    Set.BijOn (fun p ↦ (sigmaOf c)[p]!) (positions L : Set ℕ) (positions L : Set ℕ) :=
  sigma_bijOn c (Finset.finite_toSet _) (fun _ hp ↦ positions_lt_placed hblocks hpublic hports hp)
    fun _ hj ↦ uses_mem_positions hblocks hpublic hports hj

end Positions

theorem polyAt_stack {S S' : ℕ → ℕ → E} {column : Column} (h : S column.stack = S' column.stack) (z : E) :
    polyAt S column z = polyAt S' column z := by
  unfold polyAt columnAt
  rw [h]

/-- **The layout is a copy layout** for `σ` of the setup, at any words whose stack `F` is the setup's. -/
theorem layoutOf_copy (hb : ∀ x < 61, varsAt c x ≤ max (gateVarsOf c) (recordVars c + 1))
    (hm : recordVars c < 36) (hr : ∀ a ∈ ranges (layoutOf c bytecode root), a.2 ≤ 2 ^ 36)
    (hbytecode : bytecode.length = 2 ^ bits bytecode.length) (S : ℕ → ℕ → E)
    (hS : ∀ x, S f x = ofK ((fixedOf c bytecode).getD x 0)) :
    CopyLayout (layoutOf c bytecode root) S fun p ↦ (sigmaOf c)[p]! where
  fits := layoutOf_fits c bytecode root hb
  aligned := by
    refine ⟨?_, fun block h ↦ ?_⟩
    · rw [layoutOf_records]
      exact block_aligned c (b := 61) (by norm_num)
    · rw [layoutOf_blocks] at h
      obtain ⟨x, hx, rfl⟩ := (mem_blocksOf c bytecode).mp h
      rw [blockAt_vars c bytecode hx]
      exact block_aligned c (by omega)
  records := by
    rw [layoutOf_records]
    exact hm
  disjoint := ⟨ranges_pairwise c bytecode root, hr⟩
  fixed column h := by
    simp only [layoutOf_records, layoutOf_blocks, List.cons_append, List.mem_cons, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.mem_append, List.mem_flatMap] at h
    rcases h with rfl | rfl | (h | h) | ⟨block, hblock, rfl | h⟩
    · exact c1_stack_ne c _
    · exact f_stack_ne c bytecode _
    · obtain ⟨j, -, rfl⟩ := mem_limbsFrom h
      exact c1_stack_ne c _
    · obtain ⟨j, -, rfl⟩ := mem_limbsFrom h
      exact c1_stack_ne c _
    · obtain ⟨x, -, rfl⟩ := (mem_blocksOf c bytecode).mp hblock
      exact f_stack_ne c bytecode _
    · obtain ⟨x, -, rfl⟩ := (mem_blocksOf c bytecode).mp hblock
      rcases valuesOf_from c bytecode x h with ⟨k, rfl⟩ | ⟨k, -, rfl⟩
      · exact c1_stack_ne c _
      · exact f_stack_ne c bytecode _
  sizes := by
    refine ⟨fun block h column hc ↦ ?_, fun column hc ↦ ?_⟩
    · rw [layoutOf_blocks] at h
      obtain ⟨x, hx, rfl⟩ := (mem_blocksOf c bytecode).mp h
      obtain ⟨j, hj, rfl⟩ := mem_limbsFrom hc
      rw [blockAt_vars c bytecode hx, c2_vars c (by omega), c2Sizes_getElem! c (by omega),
        ite_eq_left (by omega), show (6 * x + j) / 6 = x by omega]
    · rw [layoutOf_records] at hc ⊢
      obtain ⟨j, hj, rfl⟩ := mem_limbsFrom hc
      rw [c2_vars c (by omega), c2Sizes_getElem! c (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  perm := positions_bijOn (layoutOf_blocks c bytecode root) (layoutOf_public c bytecode root)
    (layoutOf_ports_length c bytecode root)
  sigma block h i hi := by
    rw [layoutOf_blocks] at h
    obtain ⟨x, hx, rfl⟩ := (mem_blocksOf c bytecode).mp h
    rw [blockAt_vars c bytecode hx] at hi
    have hv : (fPlaced c bytecode).1[x]!.vars = varsAt c x := by
      rw [fPlaced_vars c bytecode (by omega), ite_eq_left hx]
    have h36 : varsAt c x ≤ 36 := by
      have hmem : rangeOf c x ∈ ranges (layoutOf c bytecode root) := by
        rw [ranges_eq]
        exact List.mem_map_of_mem (by simp only [List.mem_append, List.mem_range, hx, true_or])
      have h1 := hr _ hmem
      simp only [rangeOf, show x ≠ 62 by omega, ↓reduceIte] at h1
      exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (by omega)
    have hstack : (fPlaced c bytecode).1[x]!.stack = f := ((fPlaced_spec c bytecode).2.1 x (by omega)).1
    let W : ℕ → ℕ → K := fun _ y ↦ (fixedOf c bytecode).getD y 0
    have hpoly := polyAt_setupFixed c bytecode hbytecode W (fun y _ ↦ by rw [Array.getElem!_eq_getD]; rfl)
      (t := x) (by omega) (by rw [hv]; exact h36) (i := i) (by rw [hv]; exact hi)
    rw [← polyAt_stack (by rw [hstack]; exact funext hS)] at hpoly
    simp only [blockAt]
    rw [hpoly]
    simp only [fixedColumn, hx, ↓reduceIte, sigmaColumn, List.getElem!_eq_getElem?_getD, List.length_map,
      List.length_range, hi, getElem?_pos, List.getElem_map, List.getElem_range, Option.getD_some]
  ports j hj := by
    rw [layoutOf_ports_length] at hj
    rw [layoutOf_ports, layoutOf_public]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
      Option.getD_some]

/-! ## The setup -/

/-- **Every column of the layout lies in its stack.** -/
theorem allColumns_inStack {column : Column} (h : column ∈ allColumns (layoutOf c bytecode root)) :
    InStack (layoutOf c bytecode root).«stacks» column := by
  rw [layoutOf_stacks]
  have hc1 (k : ℕ) : InStack [stackVars (c1Placed c).2, stackVars (c2Placed c).2, stackVars (fPlaced c bytecode).2]
      (c1Placed c).1[k]! := inStack_place (by decide) rfl k
  have hf (k : ℕ) : InStack [stackVars (c1Placed c).2, stackVars (c2Placed c).2, stackVars (fPlaced c bytecode).2]
      (fPlaced c bytecode).1[k]! := inStack_place (by decide) rfl k
  have hfrom {column : Column} (h : ColumnFrom c bytecode column) :
      InStack [stackVars (c1Placed c).2, stackVars (c2Placed c).2, stackVars (fPlaced c bytecode).2] column := by
    rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, -, rfl⟩
    · exact hc1 k
    · exact inStack_place (by decide) rfl k
    · exact hf k
  have hT := columnsAtT_from c bytecode root (column := column)
  simp only [allColumns, layoutOf_raw, layoutOf_records, layoutOf_bytecode, layoutOf_pack, List.mem_append,
    List.mem_cons] at h
  rcases h with ((h | h) | rfl | h) | rfl | rfl | h
  · exact hfrom (hT h)
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
    rw [List.mem_range, ports_eq] at hl
    have hstart : (packsOf c).bWords + (1 <<< ((packsOf c).log + 4 + 6)) ≤ (c1Placed c).2 :=
      place_start_le _ _ _
    have hend := le_two_pow_stackVars (c1Placed c).2
    have hl' : (l + 1) * 2 ^ ((packsOf c).log + 4) ≤ 2 ^ ((packsOf c).log + 4 + 6) := by
      rw [pow_add 2 ((packsOf c).log + 4) 6, mul_comm _ (2 ^ 6)]
      exact Nat.mul_le_mul_right _ (show l + 1 ≤ 2 ^ 6 by norm_num; omega)
    refine ⟨(by decide : Spec.Pi1.c1 < 3), ?_⟩
    change (packsOf c).bWords + (l <<< ((packsOf c).log + 4)) + 2 ^ ((packsOf c).log + 4) ≤
      2 ^ stackVars (c1Placed c).2
    rw [Nat.one_shiftLeft] at hstart
    rw [Nat.shiftLeft_eq l, add_mul, one_mul] at *
    omega
  · exact hf _
  · obtain ⟨l, hl, h⟩ := List.mem_flatten.mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> exact hfrom (limbs_c1_columnFrom c bytecode h)
  · exact hc1 _
  · exact hf _
  · exact hfrom (limbs_c1_columnFrom c bytecode h)

/-- **The setup of a circuit of bounded size fits π1's argument.** -/
theorem setupFitsOf : SetupFitsOf := by
  intro c bytecode shape root s _ hnew hblocks hm hG hr
  obtain ⟨hbytecode, -, -, rfl⟩ := setup_new c bytecode hnew
  rw [setupOf_layout] at hblocks hm hG hr
  rw [layoutOf_blocks, layoutOf_gateVars, layoutOf_records] at hblocks
  rw [layoutOf_records] at hm
  have hb : ∀ x < 61, varsAt c x ≤ max (gateVarsOf c) (recordVars c + 1) := fun x hx ↦ by
    have := hblocks (blockAt c bytecode x) ((mem_blocksOf c bytecode).mpr ⟨x, hx, rfl⟩)
    rwa [blockAt_vars c bytecode hx] at this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [setupOf_layout]
  · exact layoutOf_fits c bytecode root hb
  · rw [layoutOf_records]
    exact Nat.lt_succ_of_lt hm
  · exact hG
  · exact ⟨by rw [layoutOf_stacks]; rfl, fun _ h ↦ allColumns_inStack c bytecode root h⟩
  · rw [layoutOf_packs, layoutOf_gateVars]
    exact lanes_lt c
  · rw [layoutOf_masks, layoutOf_lanes, layoutOf_raw, layoutOf_blocks, blocksOf_eq]
    simp only [List.length_map, List.length_range, List.length_take, c1Placed_length, rawOf, ports_eq]
    norm_num
  · rw [setupOf_fixed]
    exact ⟨_, fun S hS ↦ layoutOf_copy c bytecode root hb (Nat.lt_succ_of_lt hm) hr hbytecode S hS⟩

end Pi1.Proof

end
