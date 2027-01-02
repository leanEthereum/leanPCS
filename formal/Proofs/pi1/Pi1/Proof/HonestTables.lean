module

public import Pi1.Proof.HonestTablesCopy
public import Pi1.Proof.HonestTablesShuffle
public import Pi1.Proof.Witness

/-!
# The honest tables hold π1's relations

For the setup of a well-formed circuit and a witness that satisfies the circuit, the honest `C1` (`c1Words`) with `F`
holds the copy constraints and the shuffle at the setup's permutation, the gate table's relations and the lanes, and
the Keccak table's transition is zero (**`tables_honest`**). This is the converse of `witnessOf_satisfied`.

A copy layout's `σ` is the setup's `σ` on the positions (`sigma_eq`), which takes each use to a use of its node, so
the copy constraints hold (`copy_values`). The ordinals match the record table's halves (`shuffle_holds`). The gates
and the pins of the witness zero the gate table's relations (`gate_holds`), the lanes are the honest Keccak trace's
raw lanes (`lanes_hold`), and the honest trace zeroes each residual (`transition_honest`).
-/

@[expose] public section

namespace Pi1.Proof.Honest

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1 Pi1.Statement
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit (Circuit readExt)

/-- The positions of a copy layout are below `2^36`. -/
theorem positions_lt_of_copy {L : Layout} {S : ℕ → ℕ → E} {σ : ℕ → ℕ} (hcl : CopyLayout L S σ) {p : ℕ}
    (hp : p ∈ positions L) : p < 2 ^ 36 := by
  rcases (mem_positions L p).mp hp with ⟨X, hX, h1, h2⟩ | ⟨h1, h2⟩
  · have := hcl.disjoint.2 _ (List.mem_append_left _
      (List.mem_map_of_mem (f := fun block ↦ (block.offset, block.offset + 2 ^ block.vars)) hX))
    dsimp only at this
    omega
  · have := hcl.disjoint.2 _ (List.mem_append_right _ List.mem_cons_self)
    dsimp only at this
    omega

/-- The start of the columns of `C1` is the end of the raw lanes. -/
theorem c1Start_eq (c : Circuit) : c1Start c = (packsOf c).bWords + 64 * (packsOf c).calls := by
  rw [c1Start, Nat.shiftLeft_eq, calls_eq, pow_add]
  ring

/-- The start of the columns of `C1` is past the raw lanes. -/
theorem raw_lt_start (c : Circuit) {l i : ℕ} (hl : l < 50) (hi : i < (packsOf c).calls) :
    (packsOf c).bWords + l * (packsOf c).calls + i < c1Start c := by
  have h1 : l * (packsOf c).calls ≤ 49 * (packsOf c).calls := Nat.mul_le_mul_right _ (by omega)
  rw [c1Start_eq]
  omega

section Views

open Spec.Pi1.Keccak
variable {s : Packs}

/-- The list searched by the residual is independent of all witness values. -/
abbrev PageRead := Table × (Trace → Trace)

def pages (s : Packs) : List PageRead :=
  s.tables.flatMap fun t ↦ if 0 < t.nestedPacks then [(t, id), (t.nestedTable, t.pull)] else [(t, id)]

theorem views_map (s : Packs) (c : Trace) :
    s.views c = (pages s).map fun a ↦ (a.1, a.2 c) := by
  unfold Packs.views pages
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro t _
  unfold Table.views
  split <;> rfl

theorem page_congr {c c' : Trace} (h : ∀ i < s.bWords + 64 * s.calls, c i = c' i)
    {a : PageRead} (ha : a ∈ pages s) {p j l z : ℕ} (hp : p < a.1.count)
    (hj : j < 24) (hl : l < 25) (hz : z < 64) :
    Pi1.Statement.packWord a.1 (a.2 c) p j l z = Pi1.Statement.packWord a.1 (a.2 c') p j l z := by
  obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp ha
  have hx : l % 5 < 5 := Nat.mod_lt _ (by decide)
  have hy : l / 5 < 5 := by omega
  have hbase (hpb : p < t.count) :
      Pi1.Statement.packWord t c p j l z = Pi1.Statement.packWord t c' p j l z := by
    have hr := row_lt t (pageLog_le s t ht) hpb hj hy hz
    have hlt := before_raw ht hx (w := t.row p j (l / 5) z) hr
    exact h _ (lt_of_lt_of_le hlt (Nat.le_add_right _ _))
  split at hm
  · rename_i hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact hbase hp
    · have he : p < t.nestedPacks := (virtual_count hs) ▸ (show p < t.nestedTable.count from hp)
      change Pi1.Statement.packWord t.nestedTable (t.pull c) p j l z =
        Pi1.Statement.packWord t.nestedTable (t.pull c') p j l z
      rw [pull_packWord c he hj hl hz, pull_packWord c' he hj hl hz]
      have hw := (nested_bounds (nested_page ht hs) he (lt_trans (used_row hj hy hz) (by decide))).2
      exact h _ (lt_of_lt_of_le (before_raw ht hx hw) (Nat.le_add_right _ _))
  · obtain rfl := List.mem_singleton.mp hm
    exact hbase hp

/-- **A residual reads the trace below the end of the raw lanes** only. -/
theorem res_congr (packs : Keccak.Packs) {c1 c1' : Trace} (h : ∀ y < packs.bWords + 64 * packs.calls, c1 y = c1' y)
    {p j l z : ℕ} (hp : p < packs.count) (hj : j < 25) (hl : l < 25) (hz : z < 64) :
    res packs c1 p j l z = res packs c1' p j l z := by
  have hraw (i : ℕ) (hi : i < 16) (l : ℕ) (hl : l < 50) :
      rawLane packs c1 l (16 * p + i) = rawLane packs c1' l (16 * p + i) := by
    have hc : 16 * p + i < packs.calls := by
      rw [Keccak.Packs.count] at hp
      rw [Keccak.Packs.calls, Keccak.pack]
      omega
    have : l * packs.calls ≤ 49 * packs.calls := Nat.mul_le_mul_right _ (by omega)
    exact h _ (by omega)
  have hin (i : ℕ) (hi : i < 16) : input packs c1 (16 * p + i) = input packs c1' (16 * p + i) := by
    simp only [input]
    exact congrArg Vector.ofFn (funext fun l ↦ by rw [hraw i hi l (by omega)])
  have hout (i : ℕ) (hi : i < 16) : output packs c1 (16 * p + i) = output packs c1' (16 * p + i) := by
    simp only [output]
    exact congrArg Vector.ofFn (funext fun l ↦ by rw [hraw i hi (25 + l) (by omega)])
  simp only [res, residualAt, views_map, List.find?_map, Function.comp_def, holds]
  cases hf : (pages packs).find? (fun a ↦ decide (a.1.first ≤ p ∧ p < a.1.first + a.1.count)) with
  | some a =>
    have hs := List.find?_some hf
    simp only [decide_eq_true_eq] at hs
    have hq : p - a.1.first < a.1.count := by omega
    exact residual_congr hin hout
      (fun _ h1 _ h2 _ h3 ↦ page_congr h (List.mem_of_find?_eq_some hf) hq h1 h2 h3) hj hl hz
  | none =>
    simp only [Option.map_none, rawResidual]
    split_ifs
    · exact thetaWord_congr (fun l _ z _ ↦ laneWord_congr hin l z) hl hz
    · exact laneWord_congr hout l z
    · rfl

namespace Witness

open Finset

theorem transition_honest (hv : s.overflow → 3 ≤ s.log) (inputs : ℕ → KeccakState) {c : Trace}
    (h : ∀ i < s.bWords + 64 * s.calls, c i = honestTrace s inputs i) (u v : E) :
    transition s c u v = 0 := by
  refine sum_eq_zero fun p hp ↦ sum_eq_zero fun j hj ↦ sum_eq_zero fun l hl ↦ sum_eq_zero fun z hz ↦ ?_
  simp only [mem_range] at hp hj hl hz
  have hr := (res_congr s h hp hj hl hz).trans (res_honest s inputs hv hp hj hl hz)
  rw [show residualAt s c p j l z = 0 from hr, ofK_zero, mul_zero]

end Witness

end Views

variable {c : Circuit} {bytecode : List UInt64} {shape root : Spec.Bytes} {s : Setup} {w : Array UInt64}
  (hs : s = setupOf c bytecode shape root)
include hs

/-! ## The copy constraints and the shuffle -/

/-- **`σ` of a copy layout is the setup's `σ`** on the positions. -/
theorem sigma_eq (hb : bytecode.length = 2 ^ bits bytecode.length) {σ : ℕ → ℕ}
    (hcl : CopyLayout s.layout (baseStacks s (c1Words s c w)) σ) {p : ℕ} (hp : p ∈ positions s.layout) :
    σ p = (sigmaOf c)[p]! := by
  have hL : s.layout = layoutOf c bytecode root := by rw [hs, setupOf_layout]
  have hbij := positions_bijOn (L := s.layout) (by rw [hL, layoutOf_blocks]) (by rw [hL, layoutOf_public])
    (by rw [hL, layoutOf_ports_length])
  refine tag_injective (positions_lt_of_copy hcl (hcl.perm.mapsTo hp)) (positions_lt_of_copy hcl (hbij.mapsTo hp)) ?_
  rcases (mem_positions _ p).mp hp with ⟨X, hX, h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨x, hx, rfl⟩ := (mem_blocksOf c bytecode).mp (by rwa [hL, layoutOf_blocks] at hX)
    obtain ⟨i, rfl⟩ : ∃ i, p = (blockAt c bytecode x).offset + i := ⟨p - (blockAt c bytecode x).offset, by omega⟩
    have hi : i < 2 ^ varsAt c x := by rw [← blockAt_vars c bytecode hx]; omega
    have hv : (fPlaced c bytecode).1[x]!.vars = varsAt c x := by
      rw [fPlaced_vars c bytecode (by omega), ite_eq_left hx]
    have h := hcl.sigma _ hX i (by rwa [blockAt_vars c bytecode hx])
    rw [show (blockAt c bytecode x).sigma = (fPlaced c bytecode).1[x]! from rfl,
      polyAt_fixed hs hb _ (by omega) (by rw [hv]; exact block_vars_le hs hcl hx) (by rw [hv]; exact hi)] at h
    have hcol : (fixedColumn c x)[i]! = tag (sigmaOf c)[(offsetsOf c)[x]! + i]! := by
      rw [show fixedColumn c x = sigmaColumn c x by simp only [fixedColumn, hx, ↓reduceIte], sigmaColumn,
        List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
    rw [hcol] at h
    exact (LeanVM.Parameters.ofK_injective h).symm
  · obtain ⟨j, rfl⟩ : ∃ j, p = s.layout.«public» + j := ⟨p - s.layout.«public», by omega⟩
    have hj : j < (portNodes c).length := by rw [hL, layoutOf_ports_length] at h2; omega
    rw [← hcl.ports j (by omega), hL, layoutOf_ports, layoutOf_public]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
      Option.getD_some]

/-- **The copy constraints hold** on the honest tables. -/
theorem copy_values (hb : bytecode.length = 2 ^ bits bytecode.length)
    (h2 : c.ports.size = inputPorts + 3 * (bits bytecode.length + 1))
    (hperm : ∀ p ∈ c.permutations, p.Holds fun k ↦ w.getD k 0)
    (hpins : ∀ pin ∈ c.constants, w.getD pin.1 0 = pin.2) {σ : ℕ → ℕ}
    (hcl : CopyLayout s.layout (baseStacks s (c1Words s c w)) σ) :
    ∀ p ∈ positions s.layout, positionValue s.layout (baseStacks s (c1Words s c w)) (portsOf c w) p =
      positionValue s.layout (baseStacks s (c1Words s c w)) (portsOf c w) (σ p) := by
  intro p hp
  have hL : s.layout = layoutOf c bytecode root := by rw [hs, setupOf_layout]
  rw [sigma_eq hs hb hcl hp]
  by_cases hu : ∃ j < (usesOf c).length, (usesOf c)[j]!.1 = p
  · obtain ⟨j, hj, rfl⟩ := hu
    obtain ⟨t, ht, hn, hσ, -⟩ := sigma_use c hj
    rw [hσ, value_use hpins hs hb h2 hperm hcl (usesOf_getElem!_mem (c := c) hj),
      value_use hpins hs hb h2 hperm hcl (usesOf_getElem!_mem (c := c) ht), hn]
  · rw [sigma_unused c (positions_lt_placed (by rw [hL, layoutOf_blocks]) (by rw [hL, layoutOf_public])
      (by rw [hL, layoutOf_ports_length]) hp) fun j hj h ↦ hu ⟨j, hj, h⟩]

/-- Field `k` of the record table's rows reads the words of `recordValue`. -/
theorem fieldWord_eq {k j : ℕ} (hk : k < 2) (hj : j < 3) (r : ℕ) :
    fieldWord s w k j r = K.ofLane ((recordValue c w r).2.getD (3 * k + j) 0) := by
  subst hs
  unfold fieldWord recordValue
  rw [show (setupOf c bytecode shape root).records = recordsOf c from rfl]
  rcases (recordsOf c).getD r none with _ | ⟨a, b⟩
  · interval_cases k <;> interval_cases j <;> rfl
  · simp only [Option.map_some, Option.getD_some, recordWords, vector_toList]
    interval_cases k <;> interval_cases j <;> rfl

/-- **The fields of a record row** are a function of its `recordValue`. -/
theorem recordField_congr (hb : bytecode.length = 2 ^ bits bytecode.length) {σ : ℕ → ℕ}
    (hcl : CopyLayout s.layout (baseStacks s (c1Words s c w)) σ) {r r' : ℕ} (hr : r < 2 ^ (recordVars c + 1))
    (hr' : r' < 2 ^ (recordVars c + 1)) (h : recordValue c w r = recordValue c w r') :
    recordField s.layout (baseStacks s (c1Words s c w)) r = recordField s.layout (baseStacks s (c1Words s c w)) r' := by
  have hL : s.layout = layoutOf c bytecode root := by rw [hs, setupOf_layout]
  have hm : recordVars c < 36 := by have := hcl.records; rwa [hL, layoutOf_records] at this
  have hlev (r : ℕ) (hr : r < 2 ^ (recordVars c + 1)) : polyAt (baseStacks s (c1Words s c w)) s.layout.records.lev
      (ofK (tag r)) = ofK (K.ofLane (recordValue c w r).1.toUInt64) := by
    have hv : (fPlaced c bytecode).1[68]!.vars = recordVars c + 1 := by
      rw [fPlaced_vars c bytecode (by omega)]
      simp only [Nat.reduceLT, ↓reduceIte, lt_self_iff_false]
    have hlen : r < (halfLevels c ++ halfLevels c).length := by
      rw [List.length_append, halfLevels_length, pow_succ] at *; omega
    rw [hL, layoutOf_records, polyAt_fixed hs hb _ (by omega) (by omega) (by rw [hv]; exact hr)]
    simp only [fixedColumn, levColumn, Nat.reduceLT, ↓reduceIte, List.getElem!_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem hlen, Option.map_some, Option.getD_some, recordValue,
      List.getD_eq_getElem?_getD]
  have hfield (k r : ℕ) (hk : k < 2) (hr : r < 2 ^ (recordVars c + 1)) :
      limbsAt (baseStacks s (c1Words s c w)) (s.layout.records.fields.getD k []) (ofK (tag r)) =
        let v := (recordValue c w r).2
        E.ofLimbs (K.ofLane (v.getD (3 * k) 0)) (K.ofLane (v.getD (3 * k + 1) 0))
          (K.ofLane (v.getD (3 * k + 2) 0)) := by
    have h72 := c1Placed_length c
    have hq : (s.layout.records.fields.getD k [], k) ∈ s.layout.records.fields.zipIdx := by
      rw [List.mk_mem_zipIdx_iff_getElem?, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [hL, layoutOf_records]; simpa using hk)]
      rfl
    have hF : s.layout.records.fields.getD k [] = limbsFrom (c1Placed c).1 (65 + 3 * k) := by
      rw [hL, layoutOf_records]
      interval_cases k <;> rfl
    rw [limbsAt_c1Writes hs (g := fieldWord s w k) (by rw [hF]; simp [limbsFrom, h72]; omega)
      (fun q hq' ↦ mem_c1Writes_field s c w hq hq') fun col hcol ↦ ?_]
    · rw [fieldWord_eq hs hk (by omega), fieldWord_eq hs hk (by omega), fieldWord_eq hs hk (by omega)]
      rfl
    · rw [hF] at hcol
      obtain ⟨j, hj, rfl⟩ := mem_limbsFrom hcol
      rw [c1_vars_record c (by omega) (by omega)]
      exact ⟨by omega, hr⟩
  funext k
  simp only [recordField]
  split_ifs
  · rw [hlev r hr, hlev r' hr', h]
  · rw [hfield _ r (by omega) hr, hfield _ r' (by omega) hr', h]

/-- **The shuffle holds** on the honest tables, with the ordinals of the setup. -/
theorem shuffle_holds (hb : bytecode.length = 2 ^ bits bytecode.length) {pub : Array UInt64}
    (hsat : c.Satisfied w pub) (h3 : (c.shuffles.all fun s ↦ s.src.length = s.dst.length) = true) {σ : ℕ → ℕ}
    (hcl : CopyLayout s.layout (baseStacks s (c1Words s c w)) σ) :
    ∃ π : ℕ → ℕ, Set.InjOn π (Finset.range (2 ^ s.layout.records.vars)) ∧ ∀ y < 2 ^ s.layout.records.vars,
      π y < 2 ^ s.layout.records.vars ∧
      polyAt (baseStacks s (c1Words s c w)) s.layout.records.ord (ofK (tag y)) =
        ofK (tag (s.layout.records.offset + π y)) ∧
      recordField s.layout (baseStacks s (c1Words s c w)) (2 ^ s.layout.records.vars + y) =
        recordField s.layout (baseStacks s (c1Words s c w)) (π y) := by
  have hL : s.layout = layoutOf c bytecode root := by rw [hs, setupOf_layout]
  have hm : s.layout.records.vars = recordVars c := by rw [hL, layoutOf_records]
  have hm36 := hcl.records
  obtain ⟨rows, hord, hlen, hnodup, hrows⟩ :=
    ordinals_match (bytecode := bytecode) (shape := shape) (root := root) hsat h3
  rw [← hs] at hord
  refine ⟨fun y ↦ rows.getD y 0, fun a ha b hb' hab ↦ ?_, fun y hy ↦ ?_⟩
  · dsimp only at hab
    simp only [Finset.coe_range, Set.mem_Iio, hm] at ha hb'
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ ha),
      List.getElem?_eq_getElem (hlen ▸ hb'), Option.getD_some] at hab
    exact (hnodup.getElem_inj_iff).mp hab
  dsimp only
  rw [hm] at hy ⊢
  have hy' : y < rows.length := hlen ▸ hy
  have hget : rows.getD y 0 = rows[y] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy',
    Option.getD_some]
  obtain ⟨hlt, hval⟩ := hrows y hy'
  have hv : s.layout.records.ord.vars = recordVars c := by
    rw [hL, layoutOf_records]
    exact (c1_vars c (by simp [ports_eq])).trans (by rw [c1Sizes_getElem! c (by simp [ports_eq])]; rfl)
  refine ⟨by rw [hget]; exact hlt, ?_, ?_⟩
  · rw [polyAt_c1Write w hs (mem_c1Writes_ord s c w) (by omega) (by rw [hv]; exact hy), hord,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hy', Option.map_some,
      Option.getD_some, hget]
  · rw [hget]
    exact recordField_congr hs hb hcl (by rw [pow_succ]; omega) (by rw [pow_succ]; omega) hval.symm

/-! ## The gate table, the lanes and the transition -/

omit hs in
theorem maskColumn_getElem {x i : ℕ} (hi : i < 2 ^ gateVarsOf c) :
    (maskColumn c x)[i]! = K.ofLane (if let some (.word _) := (allLists c)[x]!.2[i]! then 1 else 0) := by
  simp only [maskColumn, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
    Option.getD_some]
  rfl

/-- **The gate table's relations hold** on the honest tables. -/
theorem gate_holds (hb : bytecode.length = 2 ^ bits bytecode.length)
    (hgates : ∀ g ∈ c.gates, g.Holds fun k ↦ w.getD k 0) (hpins : ∀ pin ∈ c.constants, w.getD pin.1 0 = pin.2)
    {σ : ℕ → ℕ} (hcl : CopyLayout s.layout (baseStacks s (c1Words s c w)) σ) :
    GateHolds s.layout (baseStacks s (c1Words s c w)) := by
  have hL : s.layout = layoutOf c bytecode root := by rw [hs, setupOf_layout]
  have h36 : gateVarsOf c ≤ 36 := by simpa [varsAt] using block_vars_le hs hcl (x := 0) (by norm_num)
  have hop (x : ℕ) (hx : x < 4) :
      s.layout.operands.getD x [] = limbsFrom (c1Placed c).1 (Spec.Pi1.ports + 3 * x) := by
    rw [hL, layoutOf_operands]
    simp [hx]
  intro i hi
  rw [hL, layoutOf_gateVars] at hi
  dsimp only
  refine ⟨?_, fun x hx j hj ↦ ?_⟩
  · rw [hop 0 (by omega), hop 1 (by omega), hop 2 (by omega), hop 3 (by omega), limbsAt_operand hs h36 (by omega) hi,
      limbsAt_operand hs h36 (by omega) hi, limbsAt_operand hs h36 (by omega) hi,
      limbsAt_operand hs h36 (by omega) hi]
    by_cases hgi : i < c.gates.size
    · have hw (x : ℕ) (hx : x < 4) : E.ofLimbs (operandWord c w x 0 i) (operandWord c w x 1 i)
          (operandWord c w x 2 i) = readExt (fun k ↦ w.getD k 0) (operandOf c.gates[i] x) := by
        simp only [operandWord, getElem?_pos c.gates i hgi, Option.map_some, Option.getD_some, operand_eq _ hx,
          vector_toList, List.getD_cons_zero, List.getD_cons_succ]
        rfl
      rw [hw 0 (by omega), hw 1 (by omega), hw 2 (by omega), hw 3 (by omega)]
      change readExt _ c.gates[i].a * readExt _ c.gates[i].b + readExt _ c.gates[i].c + readExt _ c.gates[i].d = 0
      rw [show readExt _ c.gates[i].d = _ from hgates _ (Array.getElem_mem hgi)]
      exact CharTwo.add_self_eq_zero _
    · have h0 (x j : ℕ) : operandWord c w x j i = 0 := by
        simp only [operandWord, getElem?_neg c.gates i hgi, Option.map_none, Option.getD_none]
      simp only [h0]
      change (0 : E) * 0 + 0 + 0 = 0
      simp
  · have hv : (fPlaced c bytecode).1[64 + x]!.vars = gateVarsOf c := by
      rw [fPlaced_vars c bytecode (by omega)]
      simp only [show ¬64 + x < 61 by omega, ↓reduceIte, show ¬64 + x < 64 by omega, show 64 + x < 68 by omega]
    have hG : varsAt c x = gateVarsOf c := by simp only [varsAt, hx, ↓reduceIte]
    have hmask : s.layout.masks.getD x default = (fPlaced c bytecode).1[64 + x]! := by
      rw [hL, layoutOf_masks]
      simp [hx]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rw [hmask, polyAt_fixed hs hb _ (by omega) (by rw [hv]; exact h36) (by rw [hv]; exact hi), hop x hx,
      polyAt_operand hs h36 hx (by omega) hi]
    simp only [fixedColumn, show ¬64 + x < 61 by omega, show ¬64 + x < 64 by omega, show 64 + x < 68 by omega,
      ↓reduceIte, Nat.add_sub_cancel_left]
    rw [maskColumn_getElem hi, allLists_row (show x < 63 by omega) (show i < 2 ^ varsAt c x by rw [hG]; exact hi)]
    have hzero : ofK (K.ofLane 0) = 0 := LeanVM.Parameters.ofK_zero
    cases hn : nodeAt c x i with
    | none => simp only [hzero, zero_mul]
    | some n =>
      cases n with
      | constant v => simp only [hzero, zero_mul]
      | element e => simp only [hzero, zero_mul]
      | word cell =>
        simp only [nodeAt, hx, ↓reduceIte, Option.map_eq_some_iff] at hn
        obtain ⟨g, hg, hn⟩ := hn
        obtain ⟨hgi, rfl⟩ := Array.getElem?_eq_some_iff.mp hg
        have hop' := operand_some (nodesOf_gate c (Array.getElem_mem hgi) hx)
        rw [hn] at hop'
        rcases operand_cases hop' with ⟨v, hv', -⟩ | ⟨-, -, -, h1, h2⟩ | ⟨e, he, -⟩
        · cases hv'
        · have hz : operandWord c w x j i = 0 := by
            simp only [operandWord, getElem?_pos c.gates i hgi, Option.map_some, Option.getD_some,
              operand_eq _ hx, vector_toList]
            rcases hj with rfl | rfl
            · exact cell_pin hpins h1
            · exact cell_pin hpins h2
          rw [hz, LeanVM.Parameters.ofK_zero, mul_zero]
        · cases he

/-- **The lanes are the raw lanes** on the honest tables. -/
theorem lanes_hold {σ : ℕ → ℕ} (hcl : CopyLayout s.layout (baseStacks s (c1Words s c w)) σ) :
    LanesHold s.layout (baseStacks s (c1Words s c w)) := by
  have hL : s.layout = layoutOf c bytecode root := by rw [hs, setupOf_layout]
  have h36 : (packsOf c).log + 4 ≤ 36 := by
    simpa [varsAt] using block_vars_le hs hcl (x := 4) (by norm_num)
  intro l hl i hi
  have hl' : l < 50 := by rw [hL, layoutOf_lanes] at hl; simpa [c1Placed_length, ports_eq] using hl
  rw [hL, layoutOf_packs] at hi
  have hlane : s.layout.lanes.getD l default = (c1Placed c).1[l]! := by
    rw [hL, layoutOf_lanes]
    simp [List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, ports_eq, hl']
  rw [hlane, hL, layoutOf_raw, raw_column c hl', polyAt_lane hs h36 hl' hi]
  show _ = ofK (c1Words s c w _)
  rw [c1Words_trace w hs (raw_lt_start c hl' (by rw [calls_eq]; exact hi))]

theorem traceOf_eq {y : ℕ} (hy : y < c1Start c) :
    traceOf s (c1Words s c w) y = honestTrace (packsOf c) (inputsOf c w) y := by
  have hst : s.layout.stacks.getD 0 0 = stackVars (c1Placed c).2 := by rw [hs, setupOf_layout, layoutOf_stacks]; rfl
  have hend : c1Start c ≤ (c1Placed c).2 := place_start_le _ _ _
  rw [traceOf, hst, ite_eq_left (lt_of_lt_of_le hy (hend.trans (le_two_pow_stackVars _))), c1Words_trace w hs hy]

/-- **The transition is zero** on the honest Keccak trace. -/
theorem transition_honest (u v : E) : transition s.layout.packs (traceOf s (c1Words s c w)) u v = 0 := by
  have hpacks : s.layout.packs = packsOf c := by rw [hs, setupOf_layout, layoutOf_packs]
  rw [hpacks]
  exact Witness.transition_honest (s := packsOf c) (three_le_log_forCalls _) (inputsOf c w)
    (fun y hy ↦ traceOf_eq hs (by rwa [c1Start_eq])) u v

omit hs in
/-- **The honest tables hold π1's relations.** -/
theorem tables_honest {c : Circuit} {bytecode : List UInt64} {shape root : Spec.Bytes} {s : Setup}
    (hs : Setup.new c bytecode shape root = some s) {w pub : Array UInt64} (hsat : c.Satisfied w pub) {σ : ℕ → ℕ}
    (hcl : CopyLayout s.layout (baseStacks s (c1Words s c w)) σ) :
    CopyHolds s.layout (baseStacks s (c1Words s c w)) (portsOf c w) σ ∧
      GateHolds s.layout (baseStacks s (c1Words s c w)) ∧ LanesHold s.layout (baseStacks s (c1Words s c w)) ∧
      ∀ u v, transition s.layout.packs (traceOf s (c1Words s c w)) u v = 0 := by
  obtain ⟨hb, h2, h3, hs'⟩ := setup_new c bytecode hs
  obtain ⟨-, -, hgates, hperm, -, hpins, -⟩ := id hsat
  exact ⟨⟨copy_values hs' hb h2 hperm hpins hcl, shuffle_holds hs' hb hsat h3 hcl⟩, gate_holds hs' hb hgates hpins hcl,
    lanes_hold hs' hcl, transition_honest hs'⟩

end Pi1.Proof.Honest

end
