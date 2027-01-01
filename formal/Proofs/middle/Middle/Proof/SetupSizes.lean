module

public import Middle.Proof.Parts.Counts
public import Middle.Proof.Parts.Deployment
public import Middle.Proof.SetupFits
public import Middle.Proof.WitnessFixed
public import Middle.Proof.WitnessGates

/-!
# The setup of a circuit of bounded size

The layout of `Spec.Middle.Setup.new` reads the circuit only through its counts of calls, gates, records, packed
elements, constants and ports, and the bytecode only through its length. With `Counts` and a bytecode of at most `2^31`
words the setup exists at each root of `F` (`Counts.setup_new`), the stacks have at most `32` variables, and
**`setup_fits`** gives `SetupFits`, `SizesFit` and `GameSizes`. `place` ends at most at twice the sum of its columns
(`place_end_le`), and exactly at their sum from an offset of zero, as the columns come largest first
(`place_end_zero`).
-/

open LeanPCS

@[expose] public section

namespace Middle.Proof

open Spec.Field Spec.Middle Middle.Statement
open LeanPCS.Spec.VerifierCircuit (Circuit)

/-! ## `bits` and `place` -/

theorem bits_le {n k : ℕ} (h : n ≤ 2 ^ k) : bits n ≤ k := by
  unfold bits Spec.Pi1.log2Ceil
  split_ifs with h1
  · exact Nat.zero_le k
  · have : Nat.log2 (n - 1) < k := (Nat.log2_lt (by omega)).mpr (by omega)
    omega

theorem bits_two_pow (n : ℕ) : bits (2 ^ n) = n :=
  le_antisymm (bits_le le_rfl) ((Nat.pow_le_pow_iff_right (by norm_num)).mp (le_two_pow_bits _))

theorem foldl_placeStep_le (stack : ℕ) (sizes : Array ℕ) : ∀ (order : List ℕ) (state : Array Column × ℕ),
    (order.foldl (placeStep stack sizes) state).2 ≤ state.2 + (order.map fun k ↦ 2 * 2 ^ sizes[k]!).sum
  | [], _ => by simp
  | i :: order, state => by
    have h := foldl_placeStep_le stack sizes order (placeStep stack sizes state i)
    have hround := Nat.div_mul_le_self (state.2 + 2 ^ sizes[i]! - 1) (2 ^ sizes[i]!)
    have hpos := Nat.two_pow_pos sizes[i]!
    have hstep : (placeStep stack sizes state i).2 ≤ state.2 + 2 * 2 ^ sizes[i]! := by
      simp only [placeStep]
      omega
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    omega

theorem foldl_placeStep_eq (stack : ℕ) (sizes : Array ℕ) : ∀ (order : List ℕ) (state : Array Column × ℕ),
    order.Pairwise (fun i j ↦ sizes[j]! ≤ sizes[i]!) → (∀ k ∈ order, 2 ^ sizes[k]! ∣ state.2) →
      (order.foldl (placeStep stack sizes) state).2 = state.2 + (order.map fun k ↦ 2 ^ sizes[k]!).sum
  | [], _, _, _ => by simp
  | i :: order, state, hp, hd => by
    obtain ⟨hle, hp⟩ := List.pairwise_cons.mp hp
    obtain ⟨d, hdi⟩ := hd i List.mem_cons_self
    have hpos := Nat.two_pow_pos sizes[i]!
    have hstep : (placeStep stack sizes state i).2 = state.2 + 2 ^ sizes[i]! := by
      simp only [placeStep]
      rw [hdi]
      generalize 2 ^ sizes[i]! = s at hpos ⊢
      rw [show s * d + s - 1 = (s - 1) + s * d by omega, Nat.add_mul_div_left _ _ hpos,
        Nat.div_eq_of_lt (by omega : s - 1 < s)]
      ring
    have hd' : ∀ k ∈ order, 2 ^ sizes[k]! ∣ (placeStep stack sizes state i).2 := fun k hk ↦ by
      rw [hstep]
      exact dvd_add (hd k (List.mem_cons_of_mem _ hk)) (Nat.pow_dvd_pow 2 (hle k hk))
    rw [List.foldl_cons, foldl_placeStep_eq stack sizes order _ hp hd', hstep, List.map_cons, List.sum_cons]
    ring

/-- **`place` ends at most at twice the sum of its columns** past the start. -/
theorem place_end_le (stack start : ℕ) (sizes : List ℕ) :
    (place stack start sizes).2 ≤ start + ((List.range sizes.length).map fun k ↦ 2 * 2 ^ sizes[k]!).sum := by
  rw [place_eq]
  refine (foldl_placeStep_le stack sizes.toArray _ _).trans (le_of_eq ?_)
  simpa only [List.getElem!_toArray] using congrArg (start + ·) ((List.mergeSort_perm _ _).map _).sum_eq

/-- **`place` from zero ends at the sum of its columns**, as it places the largest first. -/
theorem place_end_zero (stack : ℕ) (sizes : List ℕ) :
    (place stack 0 sizes).2 = ((List.range sizes.length).map fun k ↦ 2 ^ sizes[k]!).sum := by
  rw [place_eq]
  dsimp only
  rw [foldl_placeStep_eq stack sizes.toArray _ _ ?_ (fun _ _ ↦ dvd_zero _), zero_add]
  · simpa only [List.getElem!_toArray] using ((List.mergeSort_perm _ _).map _).sum_eq
  · exact (List.pairwise_mergeSort (fun _ _ _ h1 h2 ↦ by simp only [decide_eq_true_eq] at h1 h2 ⊢; omega)
      (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _).imp (by simp)

theorem sum_range_le {n B : ℕ} {f : ℕ → ℕ} (h : ∀ k < n, f k ≤ B) : ((List.range n).map f).sum ≤ n * B := by
  have := List.sum_le_length_nsmul ((List.range n).map f) B fun x hx ↦ by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    exact h k (List.mem_range.mp hk)
  simpa using this

theorem sum_range_le_sum {n : ℕ} {f g : ℕ → ℕ} (h : ∀ k < n, f k ≤ g k) :
    ((List.range n).map f).sum ≤ ((List.range n).map g).sum :=
  List.sum_le_sum fun k hk ↦ h k (List.mem_range.mp hk)

/-! ## The counts of the layout -/

theorem one_le_gateVars (c : Circuit) : 1 ≤ gateVarsOf c := le_max_of_le_right (Nat.le_add_left 1 _)


theorem bWords_le (s : Keccak.Packs) : s.bWords ≤ 10 * 2 ^ (s.log + 13) := by
  have h1 : 2 ^ (s.log - 1 + 13) ≤ 2 ^ (s.log + 13) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (s.log - 3 + 13) ≤ 2 ^ (s.log + 13) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold Keccak.Packs.bWords Keccak.Packs.tables
  cases s.overflow <;>
    simp only [Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Keccak.Table.rowVars, Keccak.Table.count] <;> omega

theorem rowVars_le (s : Keccak.Packs) : s.rowVars ≤ s.log + 13 := by
  unfold Keccak.Packs.rowVars Keccak.Packs.tables
  cases s.overflow <;>
    simp only [Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false, List.headD_cons,
      Keccak.Table.rowVars] <;> omega

theorem layoutOf_records_vars (c : Circuit) (bytecode : List UInt64) (root : Spec.Bytes) :
    (layoutOf c bytecode root).records.vars = recordVars c := by
  rw [layoutOf_records]

theorem layoutOf_bytecode_vars {c : Circuit} {bytecode : List UInt64} {L : ℕ} (hb : bytecode.length = 2 ^ L)
    (root : Spec.Bytes) :
    (layoutOf c bytecode root).bytecode.vars = L := by
  rw [layoutOf_bytecode, ((fPlaced_spec c bytecode).2.1 69 (by norm_num)).2.1, fSizes_getElem! c bytecode (by norm_num),
    hb, bits_two_pow]
  rfl

/-- The numerator of the error with the positions counted by their blocks and ports. -/
def errorBound (L : Layout) : ℕ :=
  let N := (L.blocks.map fun block ↦ 2 ^ block.vars).sum + L.ports.length + 2 ^ (L.records.vars + 1)
  (3 + 2 * N - 1) + 58 + (L.packs.count - 1 + 39999) +
    (2 ^ (max L.gateVars (L.records.vars + 1) + 2) + (L.blocks.length + 3) - 1) +
    (3 * Spec.Middle.Keccak.folds.length + 4 + 3 * L.packs.rowVars + 3 * L.packs.tables.length +
      2 * L.slots)

theorem card_positions_le (L : Layout) :
    (positions L).card ≤ (L.blocks.map fun block ↦ 2 ^ block.vars).sum + L.ports.length := by
  unfold positions
  generalize L.blocks = blocks
  induction blocks with
  | nil => simp
  | cons block blocks ih =>
    rw [List.map_cons, List.foldr_cons, List.map_cons, List.sum_cons]
    refine (Finset.card_union_le _ _).trans ?_
    rw [Nat.card_Ico, Nat.add_sub_cancel_left]
    omega

theorem middleError_le (s : Setup) : middleError s ≤ errorBound s.layout := by
  have := card_positions_le s.layout
  simp only [middleError, errorBound]
  omega

theorem callVars_lt (c : Circuit) : (packsOf c).log + 4 < gateVarsOf c := by
  have h := lanes_lt c
  have h2 : 2 ^ ((packsOf c).log + 4) ≤ ((packsOf c).log + 2) * 2 ^ ((packsOf c).log + 3) := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp (h2.trans_lt h)

end Middle.Proof

namespace Middle.Statement.Counts

open Spec.Field Spec.Middle Middle.Proof
open LeanPCS.Spec.VerifierCircuit (Circuit)

variable {c : Circuit} {L : ℕ} {bytecode : List UInt64} (hc : Counts c L)
include hc

theorem log_le : (packsOf c).log ≤ 12 := by
  have hcalls := hc.calls
  have hpacks : (c.permutations.size + Keccak.pack - 1) / Keccak.pack ≤ 2 ^ 12 := by
    simp only [Keccak.pack]
    omega
  exact max_le (bits_le hpacks) (by norm_num)

theorem gateVars_le : gateVarsOf c ≤ 20 := by
  have hlog := hc.log_le
  have hdeg : ((packsOf c).log + 4 - 2) <<< ((packsOf c).log + 4 - 1) < 2 ^ 19 := by
    rw [Nat.shiftLeft_eq, show (packsOf c).log + 4 - 2 = (packsOf c).log + 2 by omega,
      show (packsOf c).log + 4 - 1 = (packsOf c).log + 3 by omega]
    calc ((packsOf c).log + 2) * 2 ^ ((packsOf c).log + 3) ≤ 14 * 2 ^ 15 :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ < 2 ^ 19 := by norm_num
  have hne : ((packsOf c).log + 4 - 2) <<< ((packsOf c).log + 4 - 1) ≠ 0 := by
    rw [Nat.shiftLeft_eq]
    exact Nat.mul_ne_zero (by omega) (Nat.two_pow_pos _).ne'
  exact max_le (bits_le hc.gates) (by have := (Nat.log2_lt hne).mpr hdeg; omega)

theorem recordVars_le : recordVars c ≤ 19 := max_le (bits_le hc.records) (by norm_num)

theorem portNodes_length : (portNodes c).length = inputPorts + (L + 1) := Middle.Proof.portNodes_length hc.ports

/-- Each copy block fits the digits of the bus. -/
theorem varsAt_le_max {x : ℕ} (hx : x < 61) : varsAt c x ≤ max (gateVarsOf c) (recordVars c + 1) := by
  have hh := callVars_lt c
  have hp : packVars c ≤ gateVarsOf c := max_le (bits_le hc.packed) (one_le_gateVars c)
  have hk : constantVars c ≤ gateVarsOf c := max_le (bits_le hc.constants) (one_le_gateVars c)
  unfold varsAt
  split_ifs <;> omega

theorem varsAt_le (hL : L ≤ 31) {x : ℕ} (hx : x < 63) : varsAt c x ≤ 20 := by
  have hG := hc.gateVars_le
  have hm := hc.recordVars_le
  have hports : bits (portNodes c).length ≤ 6 := bits_le (by rw [hc.portNodes_length, inputPorts]; omega)
  rcases (show x < 61 ∨ x = 61 ∨ x = 62 by omega) with h | rfl | rfl
  · have := hc.varsAt_le_max h
    omega
  · rw [show varsAt c 61 = recordVars c by simp [varsAt]]
    omega
  · rw [varsAt_public]
    omega



/-- **The circuit passes the guards of `Setup.new`** with a bytecode of `2^L` words. -/
theorem setup_new (hb : bytecode.length = 2 ^ L) (shape root : Spec.Bytes) :
    Setup.new c bytecode shape root = some (setupOf c bytecode shape root) := by
  have hnew : Setup.new c bytecode shape root =
      (do
        guard (bytecode.length = 2 ^ bits bytecode.length)
        guard (c.ports.size = inputPorts + 3 * (bits bytecode.length + 1))
        guard (c.shuffles.all fun s ↦ s.src.length = s.dst.length)
        pure (setupOf c bytecode shape root)) := rfl
  have hbits : bits bytecode.length = L := by rw [hb, bits_two_pow]
  rw [hnew, hbits]
  simp only [guard, ite_eq_left hb, ite_eq_left hc.ports, ite_eq_left hc.shuffles]
  rfl

theorem c1_end_le : (c1Placed c).2 ≤ 2 ^ 32 := by
  have hend := place_end_le Spec.Middle.c1 ((packsOf c).bWords + (1 <<< ((packsOf c).log + 4 + 6))) (c1Sizes c)
  have hG := hc.gateVars_le
  have hm := hc.recordVars_le
  have hh := callVars_lt c
  have hp : packVars c ≤ gateVarsOf c := max_le (bits_le hc.packed) (one_le_gateVars c)
  have hsum : ((List.range (c1Sizes c).length).map fun k ↦ 2 * 2 ^ (c1Sizes c)[k]!).sum ≤ 72 * (2 * 2 ^ 20) := by
    rw [c1Sizes_length]
    refine sum_range_le fun k hk ↦ Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [c1Sizes_getElem! c hk]
    split_ifs <;> omega
  have hb := bWords_le (packsOf c)
  have hlog := hc.log_le
  have h1 : 2 ^ ((packsOf c).log + 13) ≤ 2 ^ 25 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 1 <<< ((packsOf c).log + 4 + 6) ≤ 2 ^ 22 := by
    rw [Nat.one_shiftLeft]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold c1Placed
  omega

theorem c2_end_le (hL : L ≤ 31) : (c2Placed c).2 ≤ 2 ^ 32 := by
  have hend := place_end_le Spec.Middle.c2 0 (c2Sizes c)
  have hG := hc.gateVars_le
  have hm := hc.recordVars_le
  have hsum : ((List.range (c2Sizes c).length).map fun k ↦ 2 * 2 ^ (c2Sizes c)[k]!).sum ≤ 375 * (2 * 2 ^ 20) := by
    rw [c2Sizes_length]
    refine sum_range_le fun k hk ↦ Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [c2Sizes_getElem! c hk]
    split_ifs
    · exact hc.varsAt_le hL (by omega)
    · omega
    · omega
  unfold c2Placed
  omega

theorem f_end_le (hb : bytecode.length = 2 ^ L) (hL : L ≤ 31) : (fPlaced c bytecode).2 ≤ 2 ^ 32 := by
  have hG := hc.gateVars_le
  have hm := hc.recordVars_le
  have hk : constantVars c ≤ gateVarsOf c := max_le (bits_le hc.constants) (one_le_gateVars c)
  have hbits : bits bytecode.length = L := by rw [hb, bits_two_pow]
  have hsum : ((List.range 70).map fun k ↦ 2 ^ (fSizes c bytecode)[k]!).sum ≤
      ((List.range 70).map fun k ↦ if k = 69 then 2 ^ 31 else 2 ^ 20).sum := by
    refine sum_range_le_sum fun k hk ↦ ?_
    rcases (show k < 69 ∨ k = 69 by omega) with h | rfl
    · rw [ite_eq_right (by omega : k ≠ 69)]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      rw [fSizes_getElem! c bytecode hk]
      split_ifs
      · exact hc.varsAt_le hL (by omega)
      all_goals omega
    · rw [fSizes_getElem! c bytecode hk]
      simp only [show ¬ (69 < 61) by omega, show ¬ (69 < 64) by omega, show ¬ (69 < 68) by omega,
        show (69 : ℕ) ≠ 68 by omega, ite_false, ite_true, hbits]
      exact Nat.pow_le_pow_right (by norm_num) hL
  unfold fPlaced
  rw [place_end_zero, fSizes_length]
  exact hsum.trans (by decide)

/-- The stacks have at most `32` variables. -/
theorem stacks_le (hb : bytecode.length = 2 ^ L) (hL : L ≤ 31) (root : Spec.Bytes) :
    ∀ g < 3, (layoutOf c bytecode root).stacks.getD g 0 ≤ 32 := by
  have hv (n : ℕ) (h : n ≤ 2 ^ 32) : stackVars n ≤ 32 := max_le (bits_le h) (by norm_num [Spec.LeanPcs.minVariables])
  intro g hg
  rw [layoutOf_stacks]
  rcases (show g = 0 ∨ g = 1 ∨ g = 2 by omega) with rfl | rfl | rfl
  · exact hv _ hc.c1_end_le
  · exact hv _ (hc.c2_end_le hL)
  · exact hv _ (hc.f_end_le hb hL)

omit hc in
theorem stacks_ge (root : Spec.Bytes) : ∀ g < 3, 16 ≤ (layoutOf c bytecode root).stacks.getD g 0 := by
  intro g hg
  rw [layoutOf_stacks]
  rcases (show g = 0 ∨ g = 1 ∨ g = 2 by omega) with rfl | rfl | rfl <;> exact le_max_right _ _

/-- The ranges of the blocks, the ports and the shuffle's tags end below `2^36`. -/
theorem ranges_le (hL : L ≤ 31) (root : Spec.Bytes) : ∀ a ∈ ranges (layoutOf c bytecode root), a.2 ≤ 2 ^ 36 := by
  have hend : (placed c).2 ≤ 2 ^ 36 := by
    have h := place_end_le 0 0 ((allLists c).map (·.1))
    have hsum : ((List.range ((allLists c).map (·.1)).length).map
        fun k ↦ 2 * 2 ^ ((allLists c).map (·.1))[k]!).sum ≤ 63 * (2 * 2 ^ 20) := by
      rw [List.length_map, allLists_length]
      refine sum_range_le fun k hk ↦ Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) ?_)
      rw [placed_sizes c hk]
      exact hc.varsAt_le hL hk
    unfold placed
    omega
  intro a ha
  simp only [ranges, layoutOf_blocks, blocksOf_eq, layoutOf_public, layoutOf_ports_length, layoutOf_records,
    List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with ⟨block, ⟨x, hx, rfl⟩, rfl⟩ | rfl | rfl
  · have := block_end c (show x < 63 by omega)
    rw [blockAt_vars c bytecode hx]
    exact this.trans hend
  · have h1 := block_end c (show 62 < 63 by omega)
    have h2 := le_two_pow_bits (portNodes c).length
    rw [varsAt_public] at h1
    exact (Nat.add_le_add_left h2 _).trans (h1.trans hend)
  · have h1 := block_end c (show 61 < 63 by omega)
    simp only [varsAt, show ¬ (61 < 4) by omega, show ¬ (61 < 54) by omega, show ¬ (61 < 58) by omega,
      show (61 : ℕ) ≠ 58 by omega, show ¬ (61 < 61) by omega, ite_true, ite_false] at h1
    exact h1.trans hend

theorem slots_le (hb : bytecode.length = 2 ^ L) (hL : L ≤ 31) (root : Spec.Bytes) :
    (layoutOf c bytecode root).stacks.foldl max 0 ≤ 32 := by
  have h := hc.stacks_le hb hL root
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  rw [layoutOf_stacks] at h0 h1 h2 ⊢
  simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2
  simp only [List.foldl_cons, List.foldl_nil]
  omega

/-- **The error's numerator** of a setup of bounded size is at most `2^27`. -/
theorem errorBound_le (hb : bytecode.length = 2 ^ L) (hL : L ≤ 31) (root : Spec.Bytes) :
    errorBound (layoutOf c bytecode root) ≤ 2 ^ 27 := by
  have hG := hc.gateVars_le
  have hm := hc.recordVars_le
  have hlog := hc.log_le
  have hh := callVars_lt c
  have hblocks :
      ((layoutOf c bytecode root).blocks.map fun block ↦ 2 ^ block.vars).sum ≤ 11 * 2 ^ 20 + 50 * 2 ^ 16 := by
    rw [layoutOf_blocks, blocksOf_eq, List.map_map]
    refine (sum_range_le_sum (g := fun x ↦ if 4 ≤ x ∧ x < 54 then 2 ^ 16 else 2 ^ 20) fun x hx ↦ ?_).trans
      (by decide)
    simp only [Function.comp_apply, blockAt_vars c bytecode hx]
    split_ifs with h
    · refine Nat.pow_le_pow_right (by norm_num) ?_
      simp only [varsAt, show ¬ x < 4 by omega, h.2, ite_true, ite_false]
      omega
    · exact Nat.pow_le_pow_right (by norm_num) (hc.varsAt_le hL (by omega))
  have hports : (layoutOf c bytecode root).ports.length ≤ 36 := by
    rw [layoutOf_ports_length, hc.portNodes_length, inputPorts]
    omega
  have hrec : 2 ^ ((layoutOf c bytecode root).records.vars + 1) ≤ 2 ^ 20 := by
    rw [layoutOf_records_vars]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmax : 2 ^ (max (layoutOf c bytecode root).gateVars ((layoutOf c bytecode root).records.vars + 1) + 2) ≤
      2 ^ 22 := by
    rw [layoutOf_records_vars, layoutOf_gateVars]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcount : (layoutOf c bytecode root).packs.count ≤ 2 ^ 12 := by
    rw [layoutOf_packs]
    exact Nat.pow_le_pow_right (by norm_num) hlog
  have hrows : (layoutOf c bytecode root).packs.rowVars ≤ 25 := by
    have := rowVars_le (layoutOf c bytecode root).packs
    rw [layoutOf_packs] at this ⊢
    omega
  have htables := tables_length_le (layoutOf c bytecode root).packs
  have hlen : (layoutOf c bytecode root).blocks.length = 61 := by
    rw [layoutOf_blocks, blocksOf_eq, List.length_map, List.length_range]
  have hS := hc.slots_le hb hL root
  have hfolds : Spec.Middle.Keccak.folds.length = 6 := rfl
  simp only [errorBound, Layout.slots, slotVars, hfolds, hlen]
  omega

/-- **The setup of a circuit of bounded size fits M's argument and its error bound** at each root of `F`, with a
bytecode of `2^L` words, `L ≤ 31`, and a shape of at most `2^16` bytes. -/
theorem setup_fits (hb : bytecode.length = 2 ^ L) (hL : L ≤ 31) {shape : Spec.Bytes} (hshape : shape.length ≤ 2 ^ 16)
    (root : Spec.Bytes) :
    ∃ s, Setup.new c bytecode shape root = some s ∧ SetupFits s ∧ SizesFit s shape ∧ GameSizes s ∧
      16 ≤ s.layout.stacks.getD f 0 := by
  have hnew := hc.setup_new hb shape root
  have hG := hc.gateVars_le
  have hm := hc.recordVars_le
  have hS := hc.slots_le hb hL root
  have hrows := rowVars_le (layoutOf c bytecode root).packs
  have hlog := hc.log_le
  rw [layoutOf_packs] at hrows
  have hvalid : ∀ g < 3, (stackShape (setupOf c bytecode shape root).layout g).Valid := fun g hg ↦ by
    rw [setupOf_layout]
    exact ⟨stacks_ge root g hg, hc.stacks_le hb hL root g hg, by norm_num [stackShape, Spec.Frame.logInvRate],
      by norm_num [stackShape, Spec.Frame.logInvRate]⟩
  refine ⟨_, hnew, ?_, ⟨?_, ?_, ?_, hvalid, hshape⟩, ⟨fun g hg ↦ (hvalid g hg).2.1⟩, (hvalid f (by decide)).1⟩
  · refine setupFitsOf c bytecode shape root _ hc.wellFormed hnew ?_ ?_ ?_ ?_ <;> rw [setupOf_layout]
    · intro block hblock
      rw [layoutOf_blocks] at hblock
      obtain ⟨x, hx, rfl⟩ := (mem_blocksOf c bytecode).mp hblock
      rw [blockAt_vars c bytecode hx, layoutOf_gateVars, layoutOf_records_vars]
      exact hc.varsAt_le_max hx
    · rw [layoutOf_records_vars]
      omega
    · rw [layoutOf_gateVars]
      omega
    · exact hc.ranges_le hL root
  · rw [setupOf_layout]
    simp only [Layout.rows, Layout.slots, slotVars, layoutOf_packs]
    omega
  · rw [setupOf_layout, layoutOf_bytecode_vars hb root]
    omega
  · exact (middleError_le _).trans (by rw [setupOf_layout]; exact hc.errorBound_le hb hL root)

end Middle.Statement.Counts

end
