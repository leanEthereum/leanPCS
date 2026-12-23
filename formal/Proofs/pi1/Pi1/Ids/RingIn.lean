-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from
-- formal/legacy/UniSound/UniSound/Ids/Weights.lean (`bits_iff`, `selector_bits`, `block_sum`, `termWExtend`,
-- `ringInner`), on `weightAtE`'s contributions (`Pi1.Ids.Weight`).
module

public import Pi1.Ids.BFlock
public import Pi1.Ids.WMle
public import Pi1.Sound.Link.Shapes
public import Pi1.Sound.Code.Link

@[expose] public section

/-!
# The ring term's inner product with `C1` (`RingInner`)

On the batch's cube a selector is `1` on its block's aligned range and `0` elsewhere (`selT_bits`), so a weight
against a zero-extended stack sums the block (`block_sum`). The ring-switch term at its merged point reads Flock's
point `p` (`mergedPoint_take`) and, `q_flock` one aligned block of `C1` (`QfBlock`), its inner product with `C1` is
`Σ_k d_k q̂(φ^k(p))` (**`ringInner_of`**: `RingInner D`).
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound UniStatement Spec Spec.Pi1 Pi1.Sound.Code Finset

/-! ## A selector on the cube -/

theorem bits_iff (u V v off : ℕ) (hu : u < 2 ^ V) :
    (∀ k ∈ range V, v ≤ k → off.testBit k = u.testBit k) ↔ u / 2 ^ v = off % 2 ^ V / 2 ^ v := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
    by_cases hi : i + v < V
    · rw [h (i + v) (Finset.mem_range.mpr hi) (by omega)]
      simp [hi]
    · have : u < 2 ^ (i + v) := lt_of_lt_of_le hu (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [Nat.testBit_lt_two_pow this]
      simp [hi]
  · intro h k hk hvk
    have hkV : k < V := Finset.mem_range.mp hk
    have := congrArg (fun n ↦ n.testBit (k - v)) h
    simp only [Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, Nat.sub_add_cancel hvk] at this
    rw [this]
    simp [hkV]

/-- **A selector at a cube point**: `1` on its block's aligned range, `0` elsewhere. -/
theorem selT_bits (u V v off : ℕ) (hu : u < 2 ^ V) (hV : V ≤ v + 64) :
    selT (bitsE u V) v off 64 = if u / 2 ^ v = off % 2 ^ V / 2 ^ v then 1 else 0 := by
  rw [selT_prod (bitsE u V) off 64 v V (by rw [bitsE_length']; omega) (by rw [bitsE_length'])]
  have hf : ∀ k ∈ range V, (if v ≤ k ∧ k < (bitsE u V).length then
      (if off.testBit k then (bitsE u V).getD k 0 else 1 + (bitsE u V).getD k 0) else (1 : E)) =
      if (v ≤ k → off.testBit k = u.testBit k) then 1 else 0 := by
    intro k hk
    have hkV := Finset.mem_range.mp hk
    rw [bitsE_length', bitsE_getD_lt u V k hu, bitN]
    by_cases hvk : v ≤ k
    · simp only [hvk, hkV, and_self, ↓reduceIte, true_implies]
      cases off.testBit k <;> cases u.testBit k <;> simp [CharTwo.add_self_eq_zero]
    · simp [hvk]
  rw [Finset.prod_congr rfl hf, Finset.prod_boole]
  have hiff := bits_iff u V v off hu
  by_cases h1 : ∀ k ∈ range V, v ≤ k → off.testBit k = u.testBit k
  · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
  · rw [ite_eq_right h1, ite_eq_right fun h ↦ h1 (hiff.mpr h)]

/-- **A block's sum on the cube**: the selector keeps the block's aligned range. -/
theorem block_sum (V v off : ℕ) (hv : v ≤ V) (hV : V ≤ v + 64) (w S : ℕ → E) :
    ∑ u ∈ range (2 ^ V), w u * selT (bitsE u V) v off 64 * S u =
      ∑ x ∈ range (2 ^ v), w (off % 2 ^ V / 2 ^ v * 2 ^ v + x) * S (off % 2 ^ V / 2 ^ v * 2 ^ v + x) := by
  generalize hc : off % 2 ^ V / 2 ^ v = c
  have hpos : 0 < 2 ^ v := by positivity
  have h1 : ∑ u ∈ range (2 ^ V), w u * selT (bitsE u V) v off 64 * S u =
      ∑ u ∈ (range (2 ^ V)).filter (fun u ↦ u / 2 ^ v = c), w u * S u := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [selT_bits u V v off (Finset.mem_range.mp hu) hV, hc]
    split_ifs <;> ring
  have hcl : c < 2 ^ (V - v) := by
    rw [← hc, Nat.div_lt_iff_lt_mul hpos, ← pow_add, Nat.sub_add_cancel hv]
    exact Nat.mod_lt _ (by positivity)
  have hcV : (c + 1) * 2 ^ v ≤ 2 ^ V := by
    have := Nat.mul_le_mul_right (2 ^ v) hcl
    rwa [← pow_add, Nat.sub_add_cancel hv] at this
  have h2 : (range (2 ^ V)).filter (fun u ↦ u / 2 ^ v = c) =
      (range (2 ^ v)).image (fun x ↦ c * 2 ^ v + x) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨_, huc⟩
      refine ⟨u % 2 ^ v, Nat.mod_lt _ hpos, ?_⟩
      rw [← huc, mul_comm]
      exact Nat.div_add_mod u (2 ^ v)
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, ?_⟩
      · calc c * 2 ^ v + x < c * 2 ^ v + 2 ^ v := Nat.add_lt_add_left hx _
          _ = (c + 1) * 2 ^ v := by ring
          _ ≤ 2 ^ V := hcV
      · rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hx, add_zero]
  rw [h1, h2, Finset.sum_image (fun x _ y _ h ↦ by simpa using h)]

/-! ## The ring term -/

/-- **`q_flock` is one aligned block of `C1`**: its one limb of `kWords + κ` variables at `qfOff`, aligned, within
`C1`'s stack. -/
structure QfBlock (D : Dep) : Prop where
  limbs : (layoutOf D.shape .c1).limbs .qflock = [(0, _root_.KeccakVm.kWords + D.κ, qfOff D.shape)]
  aligned : qfOff D.shape % 2 ^ (_root_.KeccakVm.kWords + D.κ) = 0
  inside : qfOff D.shape + 2 ^ (_root_.KeccakVm.kWords + D.κ) ≤ 2 ^ (layoutOf D.shape .c1).vars

theorem bitN_block (off x n m : ℕ) (hal : off % 2 ^ n = 0) (hx : x < 2 ^ n) (hm : m < n) :
    bitN (off + x) m = bitN x m := by
  obtain ⟨q, rfl⟩ : ∃ q, off = 2 ^ n * q := ⟨off / 2 ^ n, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hal)).symm⟩
  unfold bitN
  rw [Nat.testBit_two_pow_mul_add q hx m]
  simp [hm]

theorem mleE_qf (S : Shape) (κ : ℕ) (c1 : Stk) (q : List E) :
    mleE (qf S κ c1) q = ∑ x ∈ range (2 ^ (_root_.KeccakVm.kWords + κ)),
      cubeEq q (_root_.KeccakVm.kWords + κ) x * ofK (c1 (qfOff S + x)) := by
  unfold mleE
  simp only [qf, Vector.get_ofFn]
  exact Fin.sum_univ_eq_sum_range (fun x ↦ cubeEq q (_root_.KeccakVm.kWords + κ) x * ofK (c1 (qfOff S + x))) _

theorem bitsE_getD_V (u V m : ℕ) (hm : m < V) : (bitsE u V).getD m 0 = bitN u m := by
  unfold bitsE bitN
  simp [List.getD_eq_getElem?_getD, hm]

/-- **`RingInner`**: the ring term's inner product with `C1` is `Σ_k d_k q̂(φ^k(p))`, where `q_flock` is one aligned
block of `C1` and the batch has at most `64` variables. -/
theorem ringInner_of (D : Dep) (hV : batchV D.shape ≤ 64) (hq : QfBlock D) : RingInner D := by
  intro s c1 ch fd t vals _ hf
  set L := layoutOf D.shape .c1 with hL
  set V := batchV D.shape with hVdef
  set n := _root_.KeccakVm.kWords + D.κ with hn
  set off := qfOff D.shape with hoff
  set p := flockPointAt D.κ fd with hpdef
  set rm := ringMapAt D.κ fd with hrm
  set MP := mergedPoint (mine (relsAt D s ch fd t vals) .c1) p with hMP
  have hp : p.length = n := hf.1
  have hMPt : MP.take n = p := by
    have := mergedPoint_take (mine (relsAt D s ch fd t vals) .c1) (ringRel D fd) (ringRel_mem D s ch fd t vals)
      ⟨.qflock, flockPointAt D.κ fd, ringTwist, 1⟩ (by simp [ringRel])
    rw [← hp]
    exact this
  have hlv : lv L .qflock = n := by
    unfold lv
    rw [hq.limbs]
    rfl
  have hnL : n ≤ L.vars := by
    obtain ⟨X, hX⟩ := layoutOf_new D.shape .c1
    have := new_limbs X .qflock (0, n, off) (by rw [← hX, hq.limbs]; exact List.mem_singleton_self _)
    rw [← hX] at this
    exact this
  have hLV : L.vars ≤ V := layoutVars D.shape .c1
  -- the term's weight at a cube point
  have hterm : ∀ u, termW L rm V .qflock MP ringTwist u =
      (∑ k ∈ range 64, (Flock.towerCoefficients rm).getD k 0 *
        ∏ m ∈ range n, (1 + bitN u m + sqn (p.getD m 0) k)) * selT (bitsE u V) n off 64 := by
    intro u
    have hbl : (bitsE u V).length = V := bitsE_length' u V
    unfold termW
    rw [weightAtE_eq _ _ _ _ _ (by rw [hbl]; exact hV) (limbsSmall_of D.shape hV .c1)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.getD_cons_zero]
    rw [contrib_row _ _ _ _ _ _ _ (fun j h ↦ by cases h)]
    simp only [rowVal, ↓reduceIte, partSum, hq.limbs, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, limbVal_eq, limbSc, one_mul]
    have hlv' : lv (layoutOf D.shape .c1) .qflock = n := hlv
    rw [hlv', hMPt]
    have hopr : (opr (bitsE u V)).take n = ((bitsE u V).take n).map (1 + ·) := by
      simp only [opr, List.map_take]
    rw [hopr, TowerNet.ringWeightE_eq p ((bitsE u V).take n) rm (by simp [hp, hbl]; omega), hp]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    have hm' := Finset.mem_range.mp hm
    rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hm', ← List.getD_eq_getElem?_getD,
      bitsE_getD_V u V m (by omega)]
  have hin : off + 2 ^ n ≤ 2 ^ L.vars := hq.inside
  have hal : off % 2 ^ n = 0 := hq.aligned
  have hoff' : off % 2 ^ V / 2 ^ n * 2 ^ n = off := by
    have h1 : off < 2 ^ V := by
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hLV
      have := Nat.one_le_two_pow (n := n)
      omega
    rw [Nat.mod_eq_of_lt h1, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hq.aligned)]
  have hsum : ∑ u ∈ range (2 ^ V), termW L rm V .qflock MP ringTwist u * stE c1 L.vars u =
      ∑ x ∈ range (2 ^ n), (∑ k ∈ range 64, (Flock.towerCoefficients rm).getD k 0 *
        ∏ m ∈ range n, (1 + bitN x m + sqn (p.getD m 0) k)) * ofK (c1 (off + x)) := by
    rw [Finset.sum_congr rfl fun u _ ↦ by rw [hterm u]]
    rw [block_sum V n off (hnL.trans hLV) (by omega) (fun u ↦ ∑ k ∈ range 64,
      (Flock.towerCoefficients rm).getD k 0 * ∏ m ∈ range n, (1 + bitN u m + sqn (p.getD m 0) k)) (stE c1 L.vars)]
    simp only [hoff']
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' := Finset.mem_range.mp hx
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.sum_congr rfl fun k _ ↦ congrArg ((Flock.towerCoefficients rm).getD k 0 * ·) ?_
      exact Finset.prod_congr rfl fun m hm ↦ by
        rw [bitN_block off x n m hal hx' (Finset.mem_range.mp hm)]
    · unfold stE
      rw [ite_eq_left (show off + x < 2 ^ L.vars by omega)]
  rw [hsum]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mleE_qf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  unfold cubeEq
  have hpr : ∀ m ∈ range n, (1 + bitN x m + sqn (p.getD m 0) k) =
      (1 + (twist p k).getD m 0 + if x.testBit m then 1 else 0) := by
    intro m hm
    have hm' : m < p.length := by rw [hp]; exact Finset.mem_range.mp hm
    simp only [twist, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hm',
      Option.map_some, Option.getD_some, bitN]
    ring
  rw [Finset.prod_congr rfl hpr]
  ring

/-! ## The batch's variables at the reference shapes -/

theorem leafChunksOf_code (S : Shape) : leafChunksOf S = Pi1.Sound.Code.leafChunksOf S := by
  unfold leafChunksOf heapRelationsE
  dsimp only
  rw [Pi1.Sound.Code.heapFold_snd, Pi1.Sound.Code.leafChunksOf_eq]
  simp

/-- **`batchV` is the code's `batchVars`.** -/
theorem batchV_eq (S : Shape) : batchV S = batchVars S := by
  unfold batchV layoutsOf batchVars c2ColumnsOf batchVarsOf
  rw [leafChunksOf_code]

theorem batchSmall_reference : batchV Data.reference ≤ 64 := by
  rw [batchV_eq, Pi1.Sound.Link.batchVars_reference]; norm_num

theorem batchSmall_bench8 : batchV Data.bench8 ≤ 64 := by
  rw [batchV_eq, Pi1.Sound.Link.batchVars_bench8]; norm_num

/-- info: 'Pi1.Ids.ringInner_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Ids.ringInner_of

end Pi1.Ids

end
