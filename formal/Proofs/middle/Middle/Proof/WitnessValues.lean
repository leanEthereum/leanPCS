module

public import Middle.Proof.WitnessNodes
public import Middle.Proof.Tags

/-!
# The values of the uses

A row of a copy block has the block's value polynomial at its tag (`value_block`), a public port its public value
(`value_public`). `σ` of a use has the tag that `F` holds (`tag_sigma`), so the copy constraints give one value to the
uses of each node (**`use_value`**). `Tables` collects the hypotheses of `WitnessSound` on the parts of the setup.
-/

open LeanPCS

@[expose] public section

namespace Middle.Proof

open Spec.Field Spec.Middle Middle.Statement Finset LeanPcs.Field
open LeanPCS.Spec.VerifierCircuit (Circuit Ext Record Gate Permutation)

/-- `ω` is injective below `2^36`. -/
theorem tag_injective {a b : ℕ} (ha : a < 2 ^ 36) (hb : b < 2 ^ 36) (h : tag a = tag b) : a = b :=
  Base.Heap.omega_injOn (Pi2.Piop.cantorBasis Pi2.Piop.cantorOK) ha hb (by rw [← ofK_tag, ← ofK_tag, h])

theorem mem_foldr_union {α β : Type} [DecidableEq β] (g : α → Finset β) (s : Finset β) (p : β) :
    ∀ l : List α, p ∈ (l.map g).foldr (· ∪ ·) s ↔ (∃ a ∈ l, p ∈ g a) ∨ p ∈ s
  | [] => by simp
  | a :: l => by
    rw [List.map_cons, List.foldr_cons, Finset.mem_union, mem_foldr_union g s p l]
    simp only [List.mem_cons, exists_eq_or_imp]
    exact or_assoc.symm

/-! ## Limbs -/

theorem yPowers_two : yPowers.getD 2 0 = y ^ 2 := by
  rw [pow_two, y, mul_limbs]
  simp only [mul_zero, add_zero, zero_add, mul_one]
  rfl

theorem limbsAt_one (S : ℕ → ℕ → E) (column : Column) (z : E) : limbsAt S [column] z = polyAt S column z := by
  simp only [limbsAt, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero]
  exact one_mul _

theorem limbsAt_three (W : ℕ → ℕ → K) (a b c' : Column) (t : K) :
    limbsAt (fun g x ↦ ofK (W g x)) [a, b, c'] (ofK t) =
      E.ofLimbs (columnK W a t) (columnK W b t) (columnK W c' t) := by
  simp only [limbsAt, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, polyAt_ofK, ofLimbs_eq]
  rw [show yPowers.getD 0 0 = 1 from rfl, show yPowers.getD 1 0 = y from rfl, yPowers_two]
  ring

theorem limbsFrom_eq (columns : List Column) {k : ℕ} (hk : k + 3 ≤ columns.length) :
    limbsFrom columns k = [columns[k]!, columns[k + 1]!, columns[k + 2]!] := by
  apply List.ext_getElem (by simp [limbsFrom]; omega)
  intro j h1 _
  simp only [limbsFrom, List.length_take, List.length_drop] at h1
  have : j < 3 := by omega
  interval_cases j <;> simp [limbsFrom, getElem!_pos, show k < columns.length by omega,
    show k + 1 < columns.length by omega, show k + 2 < columns.length by omega]

variable (c : Circuit) (bytecode : List UInt64)

theorem c1Placed_length : (c1Placed c).1.length = 72 := by
  rw [c1Placed, (place_spec _ _ _).1]
  simp only [c1Sizes, Spec.Middle.ports, Nat.reduceMul, List.reduceReplicate, List.cons_append, List.nil_append,
    List.length_cons, List.length_nil, zero_add, Nat.reduceAdd]

theorem valuesOf_gate {x : ℕ} (hx : x < 4) :
    (valuesOf c bytecode)[x]! = limbsFrom (c1Placed c).1 (Spec.Middle.ports + 3 * x) := by
  simp only [valuesOf, Spec.Middle.ports, Nat.reduceMul, List.map_take, Nat.reduceAdd, List.append_assoc,
    List.length_cons, List.length_nil, zero_add, Order.lt_two_iff, zero_le, getElem!_pos, List.getElem_cons_zero,
    Std.le_refl, List.getElem_cons_succ, List.getElem!_eq_getElem?_getD, List.length_map, List.length_range, hx,
    List.getElem?_append_left, getElem?_pos, List.getElem_map, List.getElem_range, Option.getD_some]

theorem valuesOf_lane {l : ℕ} (hl : l < 50) : (valuesOf c bytecode)[4 + l]! = [(c1Placed c).1[l]!] := by
  have h72 := c1Placed_length c
  simp only [valuesOf, List.getElem!_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp [limbsFrom, h72, Spec.Middle.ports]; omega),
    List.getElem?_append_left (by simp [h72, Spec.Middle.ports]; omega),
    List.getElem?_append_right (by simp), List.getElem?_map]
  simp only [Spec.Middle.ports, Nat.reduceMul, List.length_map, List.length_range, add_tsub_cancel_left,
    List.length_take, h72, Nat.reduceLeDiff, inf_of_le_left, hl, getElem?_pos, List.getElem_take, Option.map_some,
    Option.getD_some, show l < 72 by omega]

theorem valuesOf_limb {j : ℕ} (hj : j < 3) :
    (valuesOf c bytecode)[54 + j]! = [(c1Placed c).1[Spec.Middle.ports + 12 + j]!] := by
  have h72 := c1Placed_length c
  simp only [valuesOf, List.getElem!_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp [limbsFrom, h72, Spec.Middle.ports]; omega),
    List.getElem?_append_right (by simp [h72, Spec.Middle.ports]), List.getElem?_map]
  rw [limbsFrom_eq _ (by rw [h72]; simp only [Spec.Middle.ports, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLeDiff])]
  simp only [List.length_append, List.length_map, List.length_range, List.length_take, h72, Spec.Middle.ports]
  have : 54 + j - (4 + min 50 72) = j := by omega
  rw [this]
  interval_cases j <;> simp

theorem valuesOf_tail {k : ℕ} (hk : k < 4) : (valuesOf c bytecode)[57 + k]! =
    [limbsFrom (c1Placed c).1 (Spec.Middle.ports + 12), limbsFrom (fPlaced c bytecode).1 61,
      limbsFrom (c1Placed c).1 (Spec.Middle.ports + 15), limbsFrom (c1Placed c).1 (Spec.Middle.ports + 18)][k]! := by
  have h72 := c1Placed_length c
  simp only [valuesOf, List.getElem!_eq_getElem?_getD, blockVars_length]
  rw [List.getElem?_append_right (by simp [limbsFrom, h72, Spec.Middle.ports])]
  simp only [List.length_append, List.length_map, List.length_range, List.length_take, limbsFrom, List.length_drop, h72,
    Spec.Middle.ports]
  have : 57 + k - (4 + min 50 72 + min 3 (72 - 62)) = k := by omega
  rw [this]
  interval_cases k <;> rfl

/-- Copy block `x`. -/
def blockAt (x : ℕ) : Block :=
  { offset := (offsetsOf c)[x]!, vars := (blockVars c)[x]!, value := (valuesOf c bytecode)[x]!,
    sigma := (fPlaced c bytecode).1[x]!, b := limbsFrom (c2Placed c).1 (6 * x),
    q := limbsFrom (c2Placed c).1 (6 * x + 3) }

theorem blocksOf_eq : blocksOf c bytecode = (List.range 61).map (blockAt c bytecode) := by
  rw [blocksOf, blockVars_length]
  rfl

theorem mem_blocksOf {block : Block} : block ∈ blocksOf c bytecode ↔ ∃ x < 61, blockAt c bytecode x = block := by
  simp only [blocksOf_eq, List.mem_map, List.mem_range]

theorem blockAt_vars {x : ℕ} (hx : x < 61) : (blockAt c bytecode x).vars = varsAt c x := blockVars_getElem! c hx

/-- **The positions of block `x`** are found in block `x`. -/
theorem find_block {x i : ℕ} (hx : x < 61) (hi : i < 2 ^ varsAt c x) :
    (blocksOf c bytecode).find? (fun block ↦ block.offset ≤ (offsetsOf c)[x]! + i ∧
      (offsetsOf c)[x]! + i < block.offset + 2 ^ block.vars) = some (blockAt c bytecode x) := by
  cases h : (blocksOf c bytecode).find? (fun block ↦ block.offset ≤ (offsetsOf c)[x]! + i ∧
      (offsetsOf c)[x]! + i < block.offset + 2 ^ block.vars) with
  | none =>
    have := List.find?_eq_none.mp h (blockAt c bytecode x) ((mem_blocksOf c bytecode).mpr ⟨x, hx, rfl⟩)
    simp only [blockAt_vars c bytecode hx, decide_eq_true_eq, not_and, not_lt] at this
    simp only [blockAt] at this
    omega
  | some block =>
    have hp := List.find?_some h
    obtain ⟨y, hy, rfl⟩ := (mem_blocksOf c bytecode).mp (List.mem_of_find?_eq_some h)
    simp only [blockAt_vars c bytecode hy, decide_eq_true_eq] at hp
    by_contra hne
    have hxy : y ≠ x := fun h' ↦ hne (by rw [h'])
    rcases block_apart c (by omega : y < 63) (by omega : x < 63) hxy with h1 | h1 <;> simp only [blockAt] at hp <;>
      omega

theorem layoutOf_blocks (root : Spec.Bytes) : (layoutOf c bytecode root).blocks = blocksOf c bytecode := by
  unfold layoutOf
  dsimp only

theorem layoutOf_public (root : Spec.Bytes) : (layoutOf c bytecode root).«public» = (offsetsOf c)[62]! := by
  unfold layoutOf
  dsimp only
  rw [copyLists_length]

theorem layoutOf_ports_length (root : Spec.Bytes) : (layoutOf c bytecode root).ports.length = (portNodes c).length := by
  unfold layoutOf
  dsimp only
  rw [List.length_map, List.length_range]

theorem layoutOf_ports (root : Spec.Bytes) : (layoutOf c bytecode root).ports =
    (List.range (portNodes c).length).map fun j ↦ tag (sigmaOf c)[(offsetsOf c)[62]! + j]! := by
  unfold layoutOf
  dsimp only
  rw [copyLists_length]

theorem fPlaced_vars {t : ℕ} (ht : t < 70) : (fPlaced c bytecode).1[t]!.vars =
    if t < 61 then varsAt c t else if t < 64 then constantVars c else if t < 68 then gateVarsOf c
    else if t = 68 then recordVars c + 1 else bits bytecode.length := by
  rw [((fPlaced_spec c bytecode).2.1 t ht).2.1, fSizes_getElem! c bytecode ht]

theorem varsAt_public : varsAt c 62 = bits (portNodes c).length := by simp [varsAt]

/-- The hypotheses of `WitnessSound` on the parts of the setup, with its layout `L`. -/
structure Tables (L : Layout) (W : ℕ → ℕ → K) (ports : List E) (σ : ℕ → ℕ) : Prop where
  layoutEq : L = layoutOf c bytecode L.fixed
  wellFormed : WellFormed c
  bytecodeSize : bytecode.length = 2 ^ bits bytecode.length
  portsSize : c.ports.size = inputPorts + 3 * (bits bytecode.length + 1)
  shufflesEqual : (c.shuffles.all fun s ↦ s.src.length = s.dst.length) = true
  portsLength : ports.length = L.ports.length
  fixedWords : ∀ x < (fixedOf c bytecode).size, W Spec.Middle.f x = (fixedOf c bytecode)[x]!
  copyLayout : CopyLayout L (fun g x ↦ ofK (W g x)) σ
  copyHolds : CopyHolds L (fun g x ↦ ofK (W g x)) ports σ
  gateHolds : GateHolds L (fun g x ↦ ofK (W g x))
  lanesHold : LanesHold L (fun g x ↦ ofK (W g x))
  keccakHolds : ∀ call < (packsOf c).tableCalls, Statement.output (packsOf c) (W Spec.Middle.c1) call =
    Spec.Keccak.keccakF1600 (Statement.input (packsOf c) (W Spec.Middle.c1) call)

variable {c bytecode} {L : Layout} {W : ℕ → ℕ → K} {ports : List E} {σ : ℕ → ℕ}
  (h : Tables c bytecode L W ports σ)
include h

theorem tables_blocks : L.blocks = blocksOf c bytecode := by rw [h.layoutEq, layoutOf_blocks]

theorem tables_public : L.«public» = (offsetsOf c)[62]! := by rw [h.layoutEq, layoutOf_public]

theorem tables_ports :
    L.ports = (List.range (portNodes c).length).map fun j ↦ tag (sigmaOf c)[(offsetsOf c)[62]! + j]! := by
  rw [h.layoutEq, layoutOf_ports]

theorem tables_ports_length : L.ports.length = (portNodes c).length := by rw [h.layoutEq, layoutOf_ports_length]

theorem tables_packs : L.packs = packsOf c := by
  rw [h.layoutEq]
  unfold layoutOf
  dsimp only

theorem tables_operands :
    L.operands = (List.range 4).map fun x ↦ limbsFrom (c1Placed c).1 (Spec.Middle.ports + 3 * x) := by
  rw [h.layoutEq]
  unfold layoutOf
  dsimp only

theorem tables_masks : L.masks = (List.range 4).map fun x ↦ (fPlaced c bytecode).1[64 + x]! := by
  rw [h.layoutEq]
  unfold layoutOf
  dsimp only
  rw [blockVars_length]

theorem tables_lanes : L.lanes = (c1Placed c).1.take Spec.Middle.ports := by
  rw [h.layoutEq]
  unfold layoutOf
  dsimp only

theorem tables_raw : L.raw = rawOf c := by
  rw [h.layoutEq]
  unfold layoutOf
  dsimp only

theorem tables_records : L.records.vars = recordVars c ∧ L.records.lev = (fPlaced c bytecode).1[68]! ∧
    L.records.fields = [limbsFrom (c1Placed c).1 (Spec.Middle.ports + 15),
      limbsFrom (c1Placed c).1 (Spec.Middle.ports + 18)] := by
  rw [h.layoutEq]
  unfold layoutOf
  dsimp only
  rw [blockVars_length]
  exact ⟨rfl, rfl, rfl⟩

/-- **Block `x` ends below `2^36`.** -/
theorem block_bound {x : ℕ} (hx : x < 61) : (offsetsOf c)[x]! + 2 ^ varsAt c x ≤ 2 ^ 36 := by
  have hmem : ((blockAt c bytecode x).offset, (blockAt c bytecode x).offset + 2 ^ (blockAt c bytecode x).vars) ∈
      ranges L := by
    rw [ranges, tables_blocks h]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_, (mem_blocksOf c bytecode).mpr ⟨x, hx, rfl⟩, rfl⟩)
  have := h.copyLayout.disjoint.2 _ hmem
  rwa [blockAt_vars c bytecode hx] at this

theorem public_bound : (offsetsOf c)[62]! + (portNodes c).length ≤ 2 ^ 36 := by
  have hmem : (L.«public», L.«public» + L.ports.length) ∈ ranges L := by
    rw [ranges]
    exact List.mem_append_right _ List.mem_cons_self
  have := h.copyLayout.disjoint.2 _ hmem
  rwa [tables_public h, tables_ports_length h] at this

theorem varsAt_le {x : ℕ} (hx : x < 61) : varsAt c x ≤ 36 := by
  have h1 := block_bound h hx
  by_contra hlt
  have : 2 ^ 37 ≤ 2 ^ varsAt c x := Nat.pow_le_pow_right two_pos (by omega)
  omega

/-! ## The values at the positions -/

/-- **The value of a row of block `x`** is the block's value polynomial at its tag. -/
theorem value_block {x i : ℕ} (hx : x < 61) (hi : i < 2 ^ varsAt c x) :
    positionValue L (fun g x ↦ ofK (W g x)) ports ((offsetsOf c)[x]! + i) =
      limbsAt (fun g x ↦ ofK (W g x)) (valuesOf c bytecode)[x]! (ofK (tag i)) := by
  unfold positionValue
  rw [tables_blocks h, find_block c bytecode hx hi]
  simp only [blockAt, List.getElem!_eq_getElem?_getD, Nat.default_eq_zero, add_tsub_cancel_left]

/-- **The value of a public port** is its public value. -/
theorem value_public {j : ℕ} (hj : j < (portNodes c).length) :
    positionValue L (fun g x ↦ ofK (W g x)) ports ((offsetsOf c)[62]! + j) =
      ports.getD j 0 := by
  unfold positionValue
  have hbits : j < 2 ^ varsAt c 62 := by rw [varsAt_public c]; exact lt_of_lt_of_le hj (le_two_pow_bits _)
  rw [tables_blocks h, (List.find?_eq_none (l := blocksOf c bytecode)).mpr fun block hblock ↦ ?_, tables_public h,
    Nat.add_sub_cancel_left]
  obtain ⟨y, hy, rfl⟩ := (mem_blocksOf c bytecode).mp hblock
  simp only [blockAt_vars c bytecode hy, decide_eq_true_eq, not_and, not_lt]
  simp only [blockAt]
  rcases block_apart c (by omega : y < 63) (by omega : 62 < 63) (by omega) with h1 | h1 <;> omega

/-- **A use is a position.** -/
theorem use_mem_positions {p : ℕ} {n : Node} (hu : (p, n) ∈ usesOf c) : p ∈ positions L := by
  obtain ⟨b, hb, i, hi, hn, hp⟩ := (mem_usesOf c).mp hu
  subst hp
  unfold positions
  rw [mem_foldr_union, tables_blocks h, tables_public h, tables_ports_length h]
  rcases (show b < 61 ∨ b = 61 ∨ b = 62 by omega) with hb | rfl | rfl
  · left
    refine ⟨blockAt c bytecode b, (mem_blocksOf c bytecode).mpr ⟨b, hb, rfl⟩, ?_⟩
    simp only [Finset.mem_Ico, blockAt_vars c bytecode hb]
    simp only [blockAt]
    omega
  · simp only [nodeAt, Nat.reduceLT, ↓reduceIte, Nat.reduceEqDiff, lt_self_iff_false, reduceCtorEq] at hn
  · right
    simp only [nodeAt] at hn
    have := (List.getElem?_eq_some_iff.mp hn).1
    simp only [Finset.mem_Ico]
    omega

/-- **The positions are below `2^36`.** -/
theorem positions_lt {p : ℕ} (hp : p ∈ positions L) : p < 2 ^ 36 := by
  unfold positions at hp
  rw [mem_foldr_union, tables_blocks h, tables_public h, tables_ports_length h] at hp
  rcases hp with ⟨block, hblock, hp⟩ | hp
  · obtain ⟨x, hx, rfl⟩ := (mem_blocksOf c bytecode).mp hblock
    have := block_bound h hx
    simp only [Finset.mem_Ico, blockAt_vars c bytecode hx] at hp
    simp only [blockAt] at hp
    omega
  · have := public_bound h
    simp only [Finset.mem_Ico] at hp
    omega

/-! ## The copy cycles -/

/-- **`σ` of a use** has the tag that `F` holds. -/
theorem tag_sigma {p : ℕ} {n : Node} (hu : (p, n) ∈ usesOf c) : tag (σ p) = tag (sigmaOf c)[p]! := by
  obtain ⟨b, hb, i, hi, hn, hp⟩ := (mem_usesOf c).mp hu
  subst hp
  rcases (show b < 61 ∨ b = 61 ∨ b = 62 by omega) with hb | rfl | rfl
  · have h1 := h.copyLayout.sigma (blockAt c bytecode b)
      (by rw [tables_blocks h]; exact (mem_blocksOf c bytecode).mpr ⟨b, hb, rfl⟩) i
      (by rwa [blockAt_vars c bytecode hb])
    have hv : (fPlaced c bytecode).1[b]!.vars = varsAt c b := by
      rw [fPlaced_vars c bytecode (by omega), ite_eq_left hb]
    have h2 := polyAt_setupFixed c bytecode h.bytecodeSize W h.fixedWords (t := b) (by omega)
      (by rw [hv]; exact varsAt_le h hb) (i := i) (by rw [hv]; exact hi)
    have h3 : (fixedColumn c b)[i]! = tag (sigmaOf c)[(offsetsOf c)[b]! + i]! := by
      simp only [fixedColumn, hb, ↓reduceIte, sigmaColumn, List.getElem!_eq_getElem?_getD, Nat.default_eq_zero,
        List.length_map, List.length_range, hi, getElem!_pos, List.getElem_map, List.getElem_range]
    simp only [blockAt] at h1
    rw [h2, h3] at h1
    exact (ofK_injective h1).symm
  · simp only [nodeAt, Nat.reduceLT, ↓reduceIte, Nat.reduceEqDiff, lt_self_iff_false, reduceCtorEq] at hn
  · have hj : i < (portNodes c).length := (List.getElem?_eq_some_iff.mp (by simpa [nodeAt] using hn)).1
    have h1 := h.copyLayout.ports i (by rw [tables_ports_length h]; exact hj)
    rw [tables_ports h, tables_public h] at h1
    rw [← h1]
    simp only [List.getElem!_eq_getElem?_getD, Nat.default_eq_zero, List.getD_eq_getElem?_getD, List.length_map,
      List.length_range, hj, getElem?_pos, List.getElem_map, List.getElem_range, Option.getD_some]

omit h in
theorem usesOf_getElem!_mem {k : ℕ} (hk : k < (usesOf c).length) : ((usesOf c)[k]!.1, (usesOf c)[k]!.2) ∈ usesOf c := by
  rw [getElem!_pos _ k hk]
  exact List.getElem_mem hk

/-- **A use and the next use of its node have one value.** -/
theorem copy_next {j j' : ℕ} (hj' : j' < (usesOf c).length) (hjj : j < j')
    (hn : (usesOf c)[j]!.2 = (usesOf c)[j']!.2)
    (hbt : ∀ i, j < i → i < j' → (usesOf c)[i]!.2 ≠ (usesOf c)[j']!.2) :
    positionValue L (fun g x ↦ ofK (W g x)) ports (usesOf c)[j]!.1 =
      positionValue L (fun g x ↦ ofK (W g x)) ports (usesOf c)[j']!.1 := by
  have hu := usesOf_getElem!_mem (c := c) (show j < (usesOf c).length by omega)
  have hu' := usesOf_getElem!_mem (c := c) hj'
  have hpos := use_mem_positions h hu
  have hσ : σ (usesOf c)[j]!.1 = (usesOf c)[j']!.1 := tag_injective (positions_lt h (h.copyLayout.perm.mapsTo hpos))
    (positions_lt h (use_mem_positions h hu')) (by rw [tag_sigma h hu, sigma_next c hj' hjj hn hbt])
  rw [h.copyHolds.1 _ hpos, hσ]

/-- **The uses of a node have one value.** -/
theorem use_value {p q : ℕ} {n : Node} (hp : (p, n) ∈ usesOf c) (hq : (q, n) ∈ usesOf c) :
    positionValue L (fun g x ↦ ofK (W g x)) ports p = positionValue L (fun g x ↦ ofK (W g x)) ports q := by
  set U := usesOf c
  set V := positionValue L (fun g x ↦ ofK (W g x)) ports
  have key : ∀ k < U.length, ∀ j ≤ k, U[j]!.2 = U[k]!.2 → V U[j]!.1 = V U[k]!.1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk j hjk hjn
      rcases Nat.lt_or_eq_of_le hjk with hjk | rfl
      · set jj := Nat.findGreatest (fun i ↦ U[i]!.2 = U[k]!.2) (k - 1)
        have hjj : j ≤ jj := Nat.le_findGreatest (by omega) hjn
        have hjjk : jj < k := lt_of_le_of_lt (Nat.findGreatest_le _) (by omega)
        have hjjn : U[jj]!.2 = U[k]!.2 := Nat.findGreatest_spec (P := fun i ↦ U[i]!.2 = U[k]!.2) (by omega) hjn
        have hbt : ∀ i, jj < i → i < k → U[i]!.2 ≠ U[k]!.2 := fun i h1 h2 ↦
          Nat.findGreatest_is_greatest h1 (by omega)
        exact (ih jj hjjk (by omega) j hjj (hjn.trans hjjn.symm)).trans (copy_next h hk hjjk hjjn hbt)
      · rfl
  obtain ⟨i1, hi1, he1⟩ := List.mem_iff_getElem.mp hp
  obtain ⟨i2, hi2, he2⟩ := List.mem_iff_getElem.mp hq
  have hg1 : U[i1]! = (p, n) := by rw [getElem!_pos U i1 hi1]; exact he1
  have hg2 : U[i2]! = (q, n) := by rw [getElem!_pos U i2 hi2]; exact he2
  rcases le_total i1 i2 with h12 | h12
  · have := key i2 hi2 i1 h12 (by rw [hg1, hg2])
    rwa [hg1, hg2] at this
  · have := key i1 hi1 i2 h12 (by rw [hg1, hg2])
    rw [hg1, hg2] at this
    exact this.symm

end Middle.Proof

end
