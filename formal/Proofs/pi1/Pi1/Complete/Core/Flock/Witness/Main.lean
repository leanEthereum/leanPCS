-- New here: the Keccak-f blocks of `q_flock` are witnesses of their rows: `A₀ z ∧ B₀ z = z`, word by word.
module

public import Pi1.Complete.Core.Flock.Witness.Block
public import Pi1.Complete.Core.Trace.Copies.Qflock

/-!
# The block witness

Every block of `q_flock` (`qflockOf trace`'s lanes, one Keccak-f block a placed `SHA3` row, `blockWords`) satisfies
its rows: `A₀ z` and `B₀ z` (`abWords`, `derive_ab`) give back `z` word by word, `(A₀ z) ∧ (B₀ z) = z`
(`blockWitness`): on a product row `t_j[l] = !b[x+1, y] ∧ b[x+2, y]` (χ, `b = π ρ θ (A_{j-1})` read from `z`), on a
lin-id row `z ∧ !0 = z`, on a constant row `z ∧ z = z`, and every other word is `0` in all three.
-/

@[expose] public section

namespace Pi1.Complete.FlockWitness

open LeanVM.Parameters LeanVM.Semantics Spec.Pi1 Spec.Pi1.Prover Spec.Pi1.FlockBlock Spec.Pi1.Keccak
  Pi1.Complete.Core.Trace.Copies

/-! ## Words -/

theorem getElem!_eq_getD (z : Array UInt64) (w : ℕ) : z[w]! = z[w]?.getD 0 := by
  rw [getElem!_def]; cases z[w]? <;> rfl

theorem and_not_zero (x : UInt64) : x &&& ~~~0 = x := by
  apply UInt64.toBitVec_inj.mp; simp

theorem and_self' (x : UInt64) : x &&& x = x := by
  apply UInt64.toBitVec_inj.mp; simp

/-! ## `π ρ θ` reads 25 lanes -/

theorem source_fst_lt : ∀ i < 25, (Keccak.source[i]!).1 < 25 := by decide +kernel

/-- `π ρ θ` reads only the first 25 lanes. -/
theorem piRhoTheta_congr {a b : Array UInt64} (h : ∀ i < 25, a[i]! = b[i]!) : piRhoTheta a = piRhoTheta b := by
  have hc : (Array.ofFn (n := 5) fun x : Fin 5 ↦
      a[x.val]! ^^^ a[x.val + 5]! ^^^ a[x.val + 10]! ^^^ a[x.val + 15]! ^^^ a[x.val + 20]!) =
      Array.ofFn (n := 5) fun x : Fin 5 ↦
        b[x.val]! ^^^ b[x.val + 5]! ^^^ b[x.val + 10]! ^^^ b[x.val + 15]! ^^^ b[x.val + 20]! := by
    congr 1; funext x; have := x.isLt
    rw [h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]
  unfold piRhoTheta
  simp only [hc]
  congr 1; funext i
  have hs := source_fst_lt i.val (by have := i.isLt; unfold lanes at this; omega)
  rcases e : Keccak.source[i.val]! with ⟨src, rot⟩
  rw [e] at hs
  simp only
  rw [h src hs]

/-- A round's products: `t[l] = !b[x+1, y] ∧ b[x+2, y]`, `b = π ρ θ a`. -/
theorem round_t (a : Array UInt64) (j : ℕ) {l : ℕ} (hl : l < lanes) :
    (round a j).2.1[l]! =
      ~~~(piRhoTheta a)[(l % 5 + 1) % 5 + 5 * (l / 5)]! &&& (piRhoTheta a)[(l % 5 + 2) % 5 + 5 * (l / 5)]! := by
  unfold round
  simp only
  rw [getElem!_pos _ _ (by simp; exact hl)]
  simp

/-! ## One block -/

/-- The state the block reads for round `j` is the state before round `j`. -/
theorem blOf_eq (input : Array UInt64) {j : ℕ} (hj : j < rounds) :
    blOf (blockWords input) j = piRhoTheta (stateAt input j) := by
  unfold blOf
  apply piRhoTheta_congr
  intro i hi
  rw [getElem!_pos _ _ (by rw [Array.size_ofFn]; exact hi), Array.getElem_ofFn, getElem!_eq_getD]
  exact blockWords_state input hj (by unfold lanes; exact hi)

theorem block_and_prod (input : Array UInt64) {j l : ℕ} (hj : j < rounds) (hl : l < lanes) :
    (abA (blockWords input))[tWord j l]?.getD 0 &&& (abB (blockWords input))[tWord j l]?.getD 0 =
      (blockWords input)[tWord j l]?.getD 0 := by
  rw [abA_prod _ hj hl, abB_prod _ hj hl, blockWords_t input hj hl, blOf_eq input hj]
  simp only [Option.getD_some]
  rw [round_t _ _ hl]

/-- A lin-id row in a round, generically: `A₀ ∧ B₀ = z`. -/
theorem and_copy (z : Array UInt64) {j l : ℕ} (hj : j + 1 < rounds) (hl : l < lanes) :
    (abA z)[tWord j l + 32]?.getD 0 &&& (abB z)[tWord j l + 32]?.getD 0 = z[tWord j l + 32]?.getD 0 := by
  rw [abA_copy _ hj hl, abB_copy _ hj hl]
  simp only [Option.getD_some]
  rw [and_not_zero, getElem!_eq_getD]

/-- A port row, generically: `A₀ ∧ B₀ = z`. -/
theorem and_port (z : Array UInt64) {w : ℕ} (hw : w < 128) (h : ConstRow w ∨ w / 4 < lanes) :
    (abA z)[w]?.getD 0 &&& (abB z)[w]?.getD 0 = z[w]?.getD 0 := by
  by_cases hk : ConstRow w
  · rw [abA_port _ hw h, abB_const _ hw hk]
    simp only [Option.getD_some]
    rw [and_self', getElem!_eq_getD]
  · rw [abA_port _ hw h, abB_linId _ hw hk (h.resolve_left hk)]
    simp only [Option.getD_some]
    rw [and_not_zero, getElem!_eq_getD]

theorem block_and_zero (input : Array UInt64) {w : ℕ} (hw : w < 2048)
    (h1 : ¬ (w < 128 ∧ (ConstRow w ∨ w / 4 < lanes))) (h2 : ¬ ∃ j < rounds, ∃ l < lanes, LaneW j l w) :
    (abA (blockWords input))[w]?.getD 0 &&& (abB (blockWords input))[w]?.getD 0 =
      (blockWords input)[w]?.getD 0 := by
  rw [abA_zero _ hw h1 h2, abB_zero _ hw h1 h2, blockWords_zero input hw h1 h2]
  simp only [Option.getD_some]
  exact and_self' 0

/-- **One block's rows hold**: `A₀ z ∧ B₀ z = z` at every word of `z = blockWords input`. -/
theorem block_and (input : Array UInt64) {w : ℕ} (hw : w < 2048) :
    (abA (blockWords input))[w]?.getD 0 &&& (abB (blockWords input))[w]?.getD 0 =
      (blockWords input)[w]?.getD 0 := by
  by_cases hp : ∃ j < rounds, ∃ l < lanes, w = tWord j l
  · obtain ⟨j, hj, l, hl, rfl⟩ := hp
    exact block_and_prod input hj hl
  by_cases hc : ∃ j, j + 1 < rounds ∧ ∃ l < lanes, w = tWord j l + 32
  · obtain ⟨j, hj, l, hl, rfl⟩ := hc
    exact and_copy (blockWords input) hj hl
  by_cases hport : w < 128 ∧ (ConstRow w ∨ w / 4 < lanes)
  · exact and_port (blockWords input) hport.1 hport.2
  refine block_and_zero input hw hport ?_
  rintro ⟨j, hj, l, hl, h | ⟨hj1, h⟩⟩
  · exact hp ⟨j, hj, l, hl, h⟩
  · exact hc ⟨j, hj1, l, hl, h⟩

theorem blockAB_fst (z : Array UInt64) : (blockAB z).1 = abA z := by
  rw [blockAB_eq]

theorem blockAB_snd (z : Array UInt64) : (blockAB z).2 = abB z := by
  rw [blockAB_eq]

/-! ## Whole blocks -/

/-- `derive_ab` of whole blocks as a fold of projections. -/
def abFold (z : Array UInt64) (m : ℕ) : Array UInt64 × Array UInt64 :=
  (List.range m).foldl (fun p i ↦ (p.1 ++ (blockAB (z.extract (2048 * i) (2048 * (i + 1)))).1,
    p.2 ++ (blockAB (z.extract (2048 * i) (2048 * (i + 1)))).2)) (#[], #[])

theorem abWords_eq (z : Array UInt64) : abWords z = abFold z (z.size / 2048) := by
  unfold abWords abFold
  rw [show words = 2048 from rfl]

theorem abFold_succ (z : Array UInt64) (m : ℕ) :
    abFold z (m + 1) = ((abFold z m).1 ++ (blockAB (z.extract (2048 * m) (2048 * (m + 1)))).1,
      (abFold z m).2 ++ (blockAB (z.extract (2048 * m) (2048 * (m + 1)))).2) := by
  unfold abFold
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem abFold_size (z : Array UInt64) : ∀ m, (abFold z m).1.size = 2048 * m ∧ (abFold z m).2.size = 2048 * m
  | 0 => ⟨rfl, rfl⟩
  | m + 1 => by
    rw [abFold_succ]
    simp only [Array.size_append, (abFold_size z m).1, (abFold_size z m).2, blockAB_fst, blockAB_snd, abA_size,
      abB_size]
    omega

/-- **Block `o`'s word `w`** of the folded `A₀`, `B₀`. -/
theorem abFold_get (z : Array UInt64) (m : ℕ) : ∀ o < m, ∀ w < 2048,
    (abFold z m).1[2048 * o + w]? = (abA (z.extract (2048 * o) (2048 * (o + 1))))[w]? ∧
      (abFold z m).2[2048 * o + w]? = (abB (z.extract (2048 * o) (2048 * (o + 1))))[w]? := by
  induction m with
  | zero => intro o h; omega
  | succ m ih =>
    intro o ho w hw
    rw [abFold_succ]
    simp only
    by_cases hom : o < m
    · rw [Array.getElem?_append_left (by rw [(abFold_size z m).1]; omega),
        Array.getElem?_append_left (by rw [(abFold_size z m).2]; omega)]
      exact ih o hom w hw
    · have : o = m := by omega
      subst this
      rw [Array.getElem?_append_right (by rw [(abFold_size z o).1]; omega),
        Array.getElem?_append_right (by rw [(abFold_size z o).2]; omega), (abFold_size z o).1,
        (abFold_size z o).2, show 2048 * o + w - 2048 * o = w by omega, blockAB_fst, blockAB_snd]
      exact ⟨rfl, rfl⟩

/-! ## `q_flock`'s lanes -/

/-- `q_flock`'s lanes. -/
def lanesOf (trace : Trace) : Array UInt64 := (qflockOf trace).map (·.lane)

/-- The number of `SHA3` rows: `q_flock`'s blocks. -/
def blockCount (trace : Trace) : ℕ := 2 ^ trace.shape.heights.getD Spec.KeccakVm.opSha3 0

theorem qflockOf_blocks (trace : Trace) : qflockOf trace = blocksOf trace (blockCount trace) := rfl

theorem lanesOf_size (trace : Trace) : (lanesOf trace).size = 2048 * blockCount trace := by
  unfold lanesOf; rw [Array.size_map, qflockOf_blocks, blocksOf_size]

/-- An array's slice is an array with its words. -/
theorem extract_eq_of (x y : Array UInt64) (o n : ℕ) (hy : y.size = n) (hx : o + n ≤ x.size)
    (h : ∀ w < n, x[o + w]? = y[w]?) : x.extract o (o + n) = y := by
  apply Array.ext
  · rw [Array.size_extract, hy, Nat.min_eq_left hx]; omega
  · intro w h1 h2
    rw [Array.getElem_extract]
    have := h w (hy ▸ h2)
    rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem h2] at this
    exact Option.some.inj this

/-- A lane of a mapped array, from its `getD` and the bounds. -/
theorem map_lane_get (q : Array K) (b : Array UInt64) (i w : ℕ) (hi : i < q.size) (hw : w < b.size)
    (h : q[i]?.getD 0 = K.ofLane (b[w]?.getD 0)) : (q.map (·.lane))[i]? = b[w]? := by
  rw [Array.getElem?_eq_getElem hi] at h
  rw [Array.getElem?_eq_getElem hw] at h ⊢
  rw [Array.getElem?_map, Array.getElem?_eq_getElem hi]
  simp only [Option.getD_some] at h
  simp only [Option.map_some, h]

/-- **Word `2048 o + w` of `q_flock`'s lanes** is word `w` of row `o`'s block. -/
theorem lanesOf_get (trace : Trace) {o : ℕ} (ho : o < blockCount trace) {w : ℕ} (hw : w < 2048) :
    (lanesOf trace)[2048 * o + w]? = (blockWords (rowInput trace o))[w]? := by
  have hq : 2048 * o + w < (qflockOf trace).size := by
    rw [qflockOf_blocks, blocksOf_size]; have := Nat.mul_le_mul_left 2048 (Nat.succ_le_of_lt ho); omega
  have hget := blocksOf_get trace (blockCount trace) o ho w hw
  rw [← qflockOf_blocks] at hget
  exact map_lane_get _ _ _ _ hq (by rw [blockWords_size]; exact hw) hget

/-- **Block `o` of `q_flock`'s lanes** is row `o`'s block witness. -/
theorem lanesOf_block (trace : Trace) {o : ℕ} (ho : o < blockCount trace) :
    (lanesOf trace).extract (2048 * o) (2048 * (o + 1)) = blockWords (rowInput trace o) := by
  rw [show 2048 * (o + 1) = 2048 * o + 2048 by omega]
  refine extract_eq_of _ _ _ _ (blockWords_size _) ?_ (fun w hw ↦ lanesOf_get trace ho hw)
  rw [lanesOf_size]; have := Nat.mul_le_mul_left 2048 (Nat.succ_le_of_lt ho); omega

/-- **The block witness of `q_flock`**: `A₀ z` and `B₀ z` (`abWords`) of `q_flock`'s lanes have its size, and give
back its lanes word by word, `(A₀ z) ∧ (B₀ z) = z`. -/
theorem blockWitness (trace : Trace) :
    (abWords (lanesOf trace)).1.size = (lanesOf trace).size ∧ (abWords (lanesOf trace)).2.size = (lanesOf trace).size ∧
      ∀ i < (lanesOf trace).size, (abWords (lanesOf trace)).1[i]?.getD 0 &&& (abWords (lanesOf trace)).2[i]?.getD 0 =
        (lanesOf trace)[i]?.getD 0 := by
  have hs := lanesOf_size trace
  have hdiv : (lanesOf trace).size / 2048 = blockCount trace := by rw [hs]; omega
  rw [abWords_eq, hdiv]
  refine ⟨by rw [(abFold_size _ _).1, hs], by rw [(abFold_size _ _).2, hs], fun i hi ↦ ?_⟩
  obtain ⟨o, w, hw, rfl⟩ : ∃ o w, w < 2048 ∧ i = 2048 * o + w := ⟨i / 2048, i % 2048, by omega, by omega⟩
  have ho : o < blockCount trace := by rw [hs] at hi; omega
  obtain ⟨h1, h2⟩ := abFold_get (lanesOf trace) _ o ho w hw
  rw [h1, h2, lanesOf_block trace ho]
  rw [lanesOf_get trace ho hw]
  exact block_and (rowInput trace o) hw

/-- **The block witness of every trace's `q_flock`**, as the zerocheck's skip reads it: `A₀ z ∧ B₀ z = z` at every
word of `z = (qflockOf trace).map (·.lane)` (`= lanesOf trace`). -/
def BlockWitness : Prop :=
  ∀ trace : Trace, ∀ i < ((qflockOf trace).map (·.lane)).size,
    (abWords ((qflockOf trace).map (·.lane))).1[i]! &&& (abWords ((qflockOf trace).map (·.lane))).2[i]! =
      ((qflockOf trace).map (·.lane))[i]!

/-- **The block witness, in the form the zerocheck reads** (`getElem!`). -/
theorem blockWitness! (trace : Trace) (i : ℕ) (hi : i < (lanesOf trace).size) :
    (abWords (lanesOf trace)).1[i]! &&& (abWords (lanesOf trace)).2[i]! = (lanesOf trace)[i]! := by
  rw [getElem!_eq_getD, getElem!_eq_getD, getElem!_eq_getD]
  exact (blockWitness trace).2.2 i hi

/-- **Every trace's `q_flock` is a witness of its rows.** -/
theorem blockWitness_holds : BlockWitness := fun trace i hi ↦ blockWitness! trace i hi

end Pi1.Complete.FlockWitness

end

/-- info: 'Pi1.Complete.FlockWitness.blockWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.FlockWitness.blockWitness

/-- info: 'Pi1.Complete.FlockWitness.blockWitness_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.FlockWitness.blockWitness_holds

/-- info: 'Pi1.Complete.FlockWitness.block_and' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.FlockWitness.block_and
