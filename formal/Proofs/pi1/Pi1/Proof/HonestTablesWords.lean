module

public import Pi1.Proof.HonestFront
public import Pi1.Proof.SetupFits

/-!
# The words of the honest `C1`

`c1Words` writes the Keccak trace and then each column of `C1` in basis `B` (`c1Words_eq`). `place` puts each column
at or after its start (`place_start_le_offset`), so the columns of `C1` are apart and miss the Keccak trace
(`c1Writes_spec`). So `C1` holds the trace below the columns' start (`c1Words_trace`), and the polynomial of each
column takes its values at the tags (`polyAt_c1Write`).
-/

@[expose] public section

namespace Pi1.Proof.Honest

open LeanVM.Parameters Spec.Pi1 Pi1.Statement
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit (Circuit)

/-! ## `place` -/

theorem foldl_placeStep_offset (stack : ℕ) (sizes : Array ℕ) {start k : ℕ} :
    ∀ (L : List ℕ) (state : Array Column × ℕ), start ≤ state.2 → k < state.1.size →
      (k ∈ L ∨ start ≤ state.1[k]!.offset) → start ≤ (L.foldl (placeStep stack sizes) state).1[k]!.offset
  | [], _, _, _, h => by simpa only [List.not_mem_nil, false_or, List.foldl_nil] using h
  | i :: L, state, hs, hk, h => by
    rw [List.foldl_cons]
    refine foldl_placeStep_offset stack sizes L _ (hs.trans (placeStep_end stack sizes state i))
      (by simpa only [placeStep, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds] using hk) ?_
    by_cases hL : k ∈ L
    · exact Or.inl hL
    right
    have hround : state.2 ≤ (state.2 + 2 ^ sizes[i]! - 1) / 2 ^ sizes[i]! * 2 ^ sizes[i]! := by
      have := Nat.lt_div_mul_add (a := state.2 + 2 ^ sizes[i]! - 1) (Nat.two_pow_pos sizes[i]!)
      omega
    simp only [placeStep]
    rw [getElem!_set!]
    split_ifs with hik
    · exact hs.trans hround
    · rcases h with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact absurd ⟨rfl, hk⟩ hik
        · exact absurd h hL
      · exact h

/-- **Each placed column starts at or after the start.** -/
theorem place_start_le_offset (stack start : ℕ) (sizes : List ℕ) {k : ℕ} (hk : k < sizes.length) :
    start ≤ (place stack start sizes).1[k]!.offset := by
  rw [place_eq]
  dsimp only
  rw [toList_getElem!]
  refine foldl_placeStep_offset stack sizes.toArray _ _ le_rfl (by simpa only [Array.size_replicate] using hk)
    (Or.inl ?_)
  rw [(List.mergeSort_perm _ _).mem_iff, List.mem_range]
  exact hk

/-! ## Writes -/

/-- A column in basis `B` takes its values at the tags of `V_v`, as `polyAt_basisWords` up to `v = 36`. -/
theorem polyAt_basis (T : ℕ → ℕ → E) (col : Column) (values : ℕ → K)
    (hT : ∀ i < 2 ^ col.vars, T col.stack (col.offset + i) = ofK ((basisWords col.vars values).getD i 0))
    (hv : col.vars ≤ 36) {i : ℕ} (hi : i < 2 ^ col.vars) : polyAt T col (ofK (tag i)) = ofK (values i) := by
  rw [tag_eq_point, ← zero_add (Spec.Membership.point i)]
  exact polyAt_subsetSums T col 0 values (fun k hk ↦ by rw [hT k hk, basisWords, toList_getD]; rfl) hv hi

/-- **Writes to columns apart** leave each column with its words. -/
theorem putAll_read {writes : List (Column × List K)} (hp : (writes.map Prod.fst).Pairwise ColumnsApart)
    (hw : ∀ x ∈ writes, x.2.length = 2 ^ x.1.vars) {col : Column} {ws : List K} (hmem : (col, ws) ∈ writes)
    (W : ℕ → K) {k : ℕ} (hk : k < 2 ^ col.vars) : putAll writes W (col.offset + k) = ws.getD k 0 := by
  induction writes generalizing W with
  | nil => simp at hmem
  | cons x rest ih =>
    rw [List.map_cons, List.pairwise_cons] at hp
    rw [putAll, List.foldl_cons, ← putAll]
    by_cases hr : (col, ws) ∈ rest
    · exact ih hp.2 (fun x' h ↦ hw x' (List.mem_cons_of_mem _ h)) hr _
    obtain rfl : x = (col, ws) := ((List.mem_cons.mp hmem).resolve_right hr).symm
    have hc := hw _ List.mem_cons_self
    dsimp only at hc ⊢
    rw [putAll_apart fun x' hx' ↦ ?_, put, ite_eq_left (by omega), Nat.add_sub_cancel_left]
    have ha := hp.1 x'.1 (List.mem_map_of_mem hx')
    have hw' := hw x' (List.mem_cons_of_mem _ hx')
    unfold ColumnsApart at ha
    dsimp only at ha
    omega

/-! ## `C1` -/

variable (s : Setup) (c : Circuit) (w : Array UInt64)

/-- A column with the words in basis `B` of its values. -/
def basisWrite (col : Column) (values : ℕ → K) : Column × List K := (col, basisWords col.vars values)

/-- The writes of `c1Words` after the Keccak trace, in their order. -/
def c1Writes : List (Column × List K) :=
  let L := s.layout
  let keccak := honestTrace L.packs (inputsOf c w)
  (L.lanes.zip L.raw).map (fun p ↦ basisWrite p.1 fun i ↦ keccak (p.2.offset + i)) ++
    L.operands.zipIdx.flatMap (fun p ↦ p.1.zipIdx.map fun q ↦ basisWrite q.1 (operandWord c w p.2 q.2)) ++
    L.pack.zipIdx.map (fun q ↦ basisWrite q.1 (packWord s w q.2)) ++
    L.records.fields.zipIdx.flatMap (fun p ↦ p.1.zipIdx.map fun q ↦ basisWrite q.1 (fieldWord s w p.2 q.2)) ++
    [basisWrite L.records.ord fun y ↦ (s.ordinals w).getD y 0]

/-- `C1` is the Keccak trace with the writes of its columns. -/
theorem c1Words_eq : c1Words s c w = putAll (c1Writes s c w) (honestTrace s.layout.packs (inputsOf c w)) := by
  simp only [c1Writes, putAll, List.foldl_append, List.foldl_flatMap, List.foldl_map, List.foldl_cons,
    List.foldl_nil]
  rfl

theorem mem_c1Writes_lane {p : Column × Column} (hp : p ∈ s.layout.lanes.zip s.layout.raw) :
    basisWrite p.1 (fun i ↦ honestTrace s.layout.packs (inputsOf c w) (p.2.offset + i)) ∈ c1Writes s c w :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map_of_mem hp))))

theorem mem_c1Writes_operand {p : Limbs × ℕ} (hp : p ∈ s.layout.operands.zipIdx) {q : Column × ℕ}
    (hq : q ∈ p.1.zipIdx) : basisWrite q.1 (operandWord c w p.2 q.2) ∈ c1Writes s c w :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨p, hp, List.mem_map_of_mem (f := fun q ↦ basisWrite q.1 (operandWord c w p.2 q.2)) hq⟩))))

theorem mem_c1Writes_pack {q : Column × ℕ} (hq : q ∈ s.layout.pack.zipIdx) :
    basisWrite q.1 (packWord s w q.2) ∈ c1Writes s c w :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hq)))

theorem mem_c1Writes_field {p : Limbs × ℕ} (hp : p ∈ s.layout.records.fields.zipIdx) {q : Column × ℕ}
    (hq : q ∈ p.1.zipIdx) : basisWrite q.1 (fieldWord s w p.2 q.2) ∈ c1Writes s c w :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨p, hp, List.mem_map_of_mem (f := fun q ↦ basisWrite q.1 (fieldWord s w p.2 q.2)) hq⟩))

theorem mem_c1Writes_ord : basisWrite s.layout.records.ord (fun y ↦ (s.ordinals w).getD y 0) ∈ c1Writes s c w :=
  List.mem_append_right _ List.mem_cons_self

theorem map_basisWrite_fst {α : Type} (l : List α) (col : α → Column) (values : α → ℕ → K) :
    (l.map fun a ↦ basisWrite (col a) (values a)).map Prod.fst = l.map col := by
  rw [List.map_map]
  rfl

theorem flatMap_basisWrite_fst (L : List Limbs) (g : ℕ → ℕ → ℕ → K) :
    (L.zipIdx.flatMap fun p ↦ p.1.zipIdx.map fun q ↦ basisWrite q.1 (g p.2 q.2)).map Prod.fst = L.flatten := by
  have h (p : Limbs × ℕ) : (p.1.zipIdx.map fun q ↦ basisWrite q.1 (g p.2 q.2)).map Prod.fst = p.1 := by
    rw [map_basisWrite_fst]
    exact List.zipIdx_map_fst 0 p.1
  rw [List.map_flatMap]
  simp only [h]
  rw [List.flatMap_def]
  exact congrArg List.flatten (List.zipIdx_map_fst 0 L)

/-- The columns of the writes of `C1`. -/
theorem c1Writes_map_fst (hlen : s.layout.lanes.length ≤ s.layout.raw.length) :
    (c1Writes s c w).map Prod.fst = s.layout.lanes ++ s.layout.operands.flatten ++ s.layout.pack ++
      s.layout.records.fields.flatten ++ [s.layout.records.ord] := by
  simp only [c1Writes, List.map_append, flatMap_basisWrite_fst, List.map_cons, List.map_nil]
  rw [map_basisWrite_fst, map_basisWrite_fst, List.map_fst_zip hlen, List.zipIdx_map_fst]
  rfl

theorem basisWrite_length (col : Column) (values : ℕ → K) :
    (basisWrite col values).2.length = 2 ^ (basisWrite col values).1.vars :=
  length_basisWords _ _

theorem c1Writes_length : ∀ x ∈ c1Writes s c w, x.2.length = 2 ^ x.1.vars := by
  intro x hx
  simp only [c1Writes, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_singleton] at hx
  rcases hx with (((⟨p, -, rfl⟩ | ⟨p, -, q, -, rfl⟩) | ⟨q, -, rfl⟩) | ⟨p, -, q, -, rfl⟩) | rfl <;>
    exact basisWrite_length _ _

/-- The columns of `C1` in their order, the lanes, the operands, the pack table, the fields and `ord`. -/
theorem take_limbs (l : List Column) (hl : l.length = 72) :
    l.take 50 ++ ((List.range 4).map fun x ↦ limbsFrom l (50 + 3 * x)).flatten ++ limbsFrom l 62 ++
      [limbsFrom l 65, limbsFrom l 68].flatten ++ [l[71]!] = l := by
  have hd (k k' : ℕ) (h : k + 3 = k') : limbsFrom l k ++ l.drop k' = l.drop k := by
    rw [limbsFrom, ← h, ← List.drop_drop, List.take_append_drop]
  have h71 : [l[71]!] = l.drop 71 := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega), getElem!_pos l 71 (by omega)]
  simp only [show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc, h71, Nat.reduceMul, Nat.reduceAdd]
  rw [hd 68 71 rfl, hd 65 68 rfl, hd 62 65 rfl, hd 59 62 rfl, hd 56 59 rfl, hd 53 56 rfl, hd 50 53 rfl,
    List.take_append_drop]

theorem c1Placed_pairwise : (c1Placed c).1.Pairwise ColumnsApart := by
  obtain ⟨hlen, -, hap⟩ := place_spec Spec.Pi1.c1 _ (c1Sizes c)
  refine List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_
  have := hap i (by rw [← hlen]; exact hi) j (by rw [← hlen]; exact hj) (by omega)
  rwa [getElem!_pos _ i hi, getElem!_pos _ j hj] at this

variable {c} {bytecode : List UInt64} {shape root : Spec.Bytes} {s} (hs : s = setupOf c bytecode shape root)
include hs

/-- **The writes of `C1` are its columns**, apart and with the word count of each column. -/
theorem c1Writes_spec : ((c1Writes s c w).map Prod.fst).Pairwise ColumnsApart ∧
    ∀ x ∈ c1Writes s c w, x.1 ∈ (c1Placed c).1 ∧ x.2.length = 2 ^ x.1.vars := by
  have h72 := c1Placed_length c
  have hfst : (c1Writes s c w).map Prod.fst = (c1Placed c).1 := by
    subst hs
    rw [c1Writes_map_fst _ _ _ (by simp [setupOf_layout, layoutOf_lanes, layoutOf_raw, rawOf, h72, ports_eq])]
    simp only [setupOf_layout, layoutOf_lanes, layoutOf_operands, layoutOf_pack, layoutOf_records, ports_eq,
      Nat.reduceAdd]
    exact take_limbs _ h72
  refine ⟨hfst ▸ c1Placed_pairwise c, fun x hx ↦ ⟨?_, c1Writes_length s c w x hx⟩⟩
  rw [← hfst]
  exact List.mem_map_of_mem hx

/-- The start of the columns of `C1`, past the Keccak trace. -/
def c1Start (c : Circuit) : ℕ := (packsOf c).bWords + (1 <<< ((packsOf c).log + 4 + 6))

/-- **`C1` holds the Keccak trace** below the start of its columns. -/
theorem c1Words_trace {y : ℕ} (hy : y < c1Start c) :
    c1Words s c w y = honestTrace (packsOf c) (inputsOf c w) y := by
  obtain ⟨-, hw⟩ := c1Writes_spec w hs
  rw [c1Words_eq, putAll_apart fun x hx ↦ ?_]
  · subst hs
    rfl
  obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp (hw x hx).1
  left
  have := place_start_le_offset Spec.Pi1.c1 (c1Start c) (c1Sizes c) (k := k)
    (by rw [c1Sizes_length]; rwa [c1Placed_length] at hk)
  rw [← hkx, ← getElem!_pos _ k hk]
  exact lt_of_lt_of_le hy this

/-- **A column of `C1` takes its values** at the tags. -/
theorem polyAt_c1Write {col : Column} {values : ℕ → K} (hmem : basisWrite col values ∈ c1Writes s c w)
    (hv : col.vars ≤ 36) {i : ℕ} (hi : i < 2 ^ col.vars) :
    polyAt (baseStacks s (c1Words s c w)) col (ofK (tag i)) = ofK (values i) := by
  obtain ⟨hp, hw⟩ := c1Writes_spec w hs
  have hstack : col.stack = Spec.Pi1.c1 := stack_of_mem_place (hw _ hmem).1
  refine polyAt_basis _ col values (fun k hk ↦ ?_) hv hi
  rw [hstack]
  show ofK (c1Words s c w (col.offset + k)) = _
  rw [c1Words_eq, putAll_read hp (fun x hx ↦ (hw x hx).2) hmem _ hk]

end Pi1.Proof.Honest

end
