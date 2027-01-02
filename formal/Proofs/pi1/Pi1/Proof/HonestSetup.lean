module

public import Pi1.Proof.HonestFront
public import Pi1.Proof.Pi1Setup
public import Pi1.Proof.SetupFits

/-!
# The setup places `C2` for the honest prover

`Setup.new` places the columns of `C2` one after the other (`c2Columns_layoutOf`), so they are in `C2`, apart, with the
variables of their blocks (`C2Layout`), and the gate table's operand, mask and lane columns have at most the gate
table's variables (**`setup_c2`**).
-/

@[expose] public section

namespace Pi1.Proof.Honest

open LeanVM.Parameters Spec.Pi1 Pi1.Statement
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit (Circuit)

/-- Runs of `k` items from `a` on. -/
theorem flatMap_drop_take {α : Type} (l : List α) (a k : ℕ) : ∀ n,
    (List.range n).flatMap (fun x ↦ (l.drop (a + k * x)).take k) = (l.drop a).take (k * n)
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_drop_take l a k n, List.flatMap_singleton, Nat.mul_succ,
      List.take_add, List.drop_drop]

variable {c : Circuit} {bytecode : List UInt64}

/-- **The columns of `C2` are the columns that `Setup.new` places in `C2`**, in their order. -/
theorem c2Columns_layoutOf (root : Spec.Bytes) : c2Columns (layoutOf c bytecode root) = (c2Placed c).1 := by
  set cols := (c2Placed c).1
  have hlen : cols.length = 375 := by
    show (c2Placed c).1.length = 375
    rw [c2Placed, (place_spec _ _ _).1, c2Sizes_length]
  have hf : (fun x ↦ (blockAt c bytecode x).b ++ (blockAt c bytecode x).q) =
      fun x ↦ (cols.drop (0 + 6 * x)).take 6 := funext fun x ↦ by
    show (cols.drop (6 * x)).take 3 ++ (cols.drop (6 * x + 3)).take 3 = _
    rw [zero_add, show 6 = 3 + 3 from rfl, List.take_add, List.drop_drop]
  have hblocks : (layoutOf c bytecode root).blocks.flatMap (fun X ↦ X.b ++ X.q) = cols.take 366 := by
    rw [layoutOf_blocks, blocksOf_eq]
    simp only [List.flatMap_map]
    rw [hf, flatMap_drop_take cols 0 6 61, List.drop_zero]
  unfold c2Columns
  rw [hblocks, layoutOf_records, layoutOf_quotient]
  show cols.take 366 ++ (cols.drop 366).take 3 ++ (cols.drop 369).take 3 ++ (cols.drop 372).take 3 = cols
  refine Eq.trans ?_ (List.take_of_length_le (l := cols) (i := 375) (by omega))
  rw [show 375 = 366 + (3 + (3 + 3)) from rfl, List.take_add, List.take_add, List.take_add]
  simp only [List.drop_drop, Nat.reduceAdd, List.append_assoc]

/-- A block has fewer than `36` variables, because its tags and the shuffle's lie below `2^36` and apart. -/
theorem block_vars_lt {L : Layout} {S : ℕ → ℕ → E} {σ : ℕ → ℕ} (hcl : CopyLayout L S σ) {X : Block}
    (hX : X ∈ L.blocks) : X.vars < 36 := by
  obtain ⟨hpair, hle⟩ := hcl.disjoint
  unfold ranges at hpair hle
  have hXr : (X.offset, X.offset + 2 ^ X.vars) ∈ L.blocks.map fun b ↦ (b.offset, b.offset + 2 ^ b.vars) :=
    List.mem_map_of_mem hX
  have hr : (L.records.offset, L.records.offset + 2 ^ L.records.vars) ∈
      [(L.«public», L.«public» + L.ports.length), (L.records.offset, L.records.offset + 2 ^ L.records.vars)] := by
    simp
  have hd := (List.pairwise_append.mp hpair).2.2 _ hXr _ hr
  have h1 := hle _ (List.mem_append_left _ hXr)
  have h2 := hle _ (List.mem_append_right _ hr)
  dsimp only at hd h1 h2
  by_contra hv
  have h3 : 2 ^ 36 ≤ 2 ^ X.vars := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 0 < 2 ^ L.records.vars := by positivity
  omega

/-- The value columns of a block are at most three. -/
theorem length_valuesOf_le (x : ℕ) : ((valuesOf c bytecode)[x]!).length ≤ 3 := by
  by_cases hx : x < (valuesOf c bytecode).length
  · have hmem := List.getElem_mem hx
    rw [← getElem!_pos _ x hx] at hmem
    generalize (valuesOf c bytecode)[x]! = v at hmem
    simp only [valuesOf, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at hmem
    rcases hmem with (((⟨y, -, rfl⟩ | ⟨l, -, rfl⟩) | ⟨l, -, rfl⟩) | rfl | rfl | rfl | rfl) <;>
      simp [limbsFrom]
  · rw [getElem!_neg _ x hx]
    exact Nat.zero_le 3

/-- **`Setup.new` places `C2` as the honest prover writes it.** -/
theorem setup_c2 {shape root : Spec.Bytes} {s : Setup} (hs : Setup.new c bytecode shape root = some s)
    (hfits : SetupFits s) :
    C2Layout s.layout ∧
      ∀ col ∈ s.layout.operands.flatten ++ s.layout.masks ++ s.layout.lanes, col.vars ≤ s.layout.gateVars := by
  obtain ⟨-, -, -, rfl⟩ := setup_new c bytecode hs
  obtain ⟨σ, hσ⟩ := hfits.copy
  have hcl := hσ (fun _ x ↦ ofK ((setupOf c bytecode shape root).fixed.getD x 0)) fun _ ↦ rfl
  have hrec := hfits.records
  rw [setupOf_layout] at hcl hrec ⊢
  have hspec := place_spec Spec.Pi1.c2 0 (c2Sizes c)
  have hlen : (c2Placed c).1.length = 375 := by rw [c2Placed, hspec.1, c2Sizes_length]
  have hc2 (k : ℕ) (hk : k < 375) : (c2Placed c).1[k]!.vars =
      if k < 366 then varsAt c (k / 6) else if k < 372 then recordVars c else gateVarsOf c := by
    rw [c2_vars c hk, c2Sizes_getElem! c hk]
  have hgate : (layoutOf c bytecode root).gateVars = gateVarsOf c := layoutOf_gateVars c bytecode root
  refine ⟨⟨fun col hcol ↦ ?_, ?_, ⟨fun X hX ↦ ?_, ?_, ?_, ?_, hrec, ?_⟩, ⟨fun X hX ↦ ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [c2Columns_layoutOf] at hcol
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hcol
    rw [← getElem!_pos _ k hk]
    exact (hspec.2.1 k (by rw [c2Sizes_length]; omega)).1
  · rw [c2Columns_layoutOf]
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_
    rw [← getElem!_pos _ i hi, ← getElem!_pos _ j hj]
    exact hspec.2.2 i (by rw [c2Sizes_length]; omega) j (by rw [c2Sizes_length]; omega) (by omega)
  · rw [layoutOf_blocks, mem_blocksOf] at hX
    obtain ⟨x, hx, rfl⟩ := hX
    refine ⟨fun col hcol ↦ ?_, ?_, block_vars_lt hcl (by rw [layoutOf_blocks, mem_blocksOf]; exact ⟨x, hx, rfl⟩)⟩
    · rw [blockAt_vars c bytecode hx]
      rcases List.mem_append.mp hcol with hbq | hv
      · rcases List.mem_append.mp hbq with hb | hq
        · obtain ⟨j, hj, rfl⟩ := mem_limbsFrom hb
          rw [hc2 _ (by omega), ite_eq_left (by omega), show (6 * x + j) / 6 = x by omega]
        · obtain ⟨j, hj, rfl⟩ := mem_limbsFrom hq
          rw [hc2 _ (by omega), ite_eq_left (by omega), show (6 * x + 3 + j) / 6 = x by omega]
      · rw [value_vars c bytecode hx hv, blockAt_vars c bytecode hx]
    · show (fPlaced c bytecode).1[x]!.vars = (blockAt c bytecode x).vars
      rw [fPlaced_vars c bytecode (by omega), ite_eq_left hx, blockAt_vars c bytecode hx]
  · intro col hcol
    rw [layoutOf_records] at hcol ⊢
    rcases List.mem_append.mp hcol with hb | hq
    · obtain ⟨j, hj, rfl⟩ := mem_limbsFrom hb
      rw [hc2 _ (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    · obtain ⟨j, hj, rfl⟩ := mem_limbsFrom hq
      rw [hc2 _ (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  · rw [layoutOf_records]
    show (c1Placed c).1[71]!.vars = recordVars c
    rw [c1_vars c (by omega), c1Sizes_getElem! c (by omega)]
    rfl
  · intro col hcol
    rw [layoutOf_records] at hcol ⊢
    rcases List.mem_cons.mp hcol with rfl | hf
    · rw [fPlaced_vars c bytecode (by omega)]
      rfl
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append] at hf
      rcases hf with hf | hf <;> obtain ⟨j, hj, rfl⟩ := mem_limbsFrom hf <;>
        exact c1_vars_record c (by rw [ports_eq]; omega) (by rw [ports_eq]; omega)
  · intro col hcol
    rw [layoutOf_quotient] at hcol
    obtain ⟨j, hj, rfl⟩ := mem_limbsFrom hcol
    rw [hc2 _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega), hgate]
  · rw [layoutOf_blocks, mem_blocksOf] at hX
    obtain ⟨x, hx, rfl⟩ := hX
    refine ⟨?_, ?_, length_valuesOf_le x⟩
    · show (limbsFrom (c2Placed c).1 (6 * x)).length = 3
      rw [limbsFrom, List.length_take, List.length_drop, hlen]
      omega
    · show (limbsFrom (c2Placed c).1 (6 * x + 3)).length = 3
      rw [limbsFrom, List.length_take, List.length_drop, hlen]
      omega
  · rw [layoutOf_records, layoutOf_quotient]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [limbsFrom, hlen]
    · simp [limbsFrom, hlen]
    · simp [limbsFrom, hlen]
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp [limbsFrom]
  · intro col hcol
    rw [layoutOf_records, layoutOf_blocks, blocksOf_eq] at hcol
    simp only [List.mem_cons, List.mem_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.mem_flatMap, List.mem_map, List.mem_range] at hcol
    rcases hcol with (rfl | rfl | hf | hf) | ⟨X, ⟨x, -, rfl⟩, hX⟩
    · exact c1_stack_ne c _
    · exact f_stack_ne c bytecode _
    · obtain ⟨j, -, rfl⟩ := mem_limbsFrom hf
      exact c1_stack_ne c _
    · obtain ⟨j, -, rfl⟩ := mem_limbsFrom hf
      exact c1_stack_ne c _
    · rcases hX with rfl | hv
      · exact f_stack_ne c bytecode _
      · rcases valuesOf_from c bytecode x hv with ⟨k, rfl⟩ | ⟨k, -, rfl⟩
        · exact c1_stack_ne c _
        · exact f_stack_ne c bytecode _
  · intro col hcol
    rw [hgate]
    rw [layoutOf_operands, layoutOf_masks, layoutOf_lanes] at hcol
    simp only [List.mem_append, List.mem_flatten, List.mem_map, List.mem_range] at hcol
    rcases hcol with (⟨l, ⟨x, hx, rfl⟩, hl⟩ | ⟨x, hx, rfl⟩) | hl
    · obtain ⟨j, hj, rfl⟩ := mem_limbsFrom hl
      exact (c1_vars_gate c (by rw [ports_eq]; omega) (by rw [ports_eq]; omega)).le
    · rw [fPlaced_vars c bytecode (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega)]
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hl
      rw [List.getElem_take, ← getElem!_pos _ k (by simp at hk; omega)]
      rw [c1_vars_lane c (by simp [Spec.Pi1.ports] at hk; omega)]
      exact lanes_le_gateVars c

end Pi1.Proof.Honest

end
