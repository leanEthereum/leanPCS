-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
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

/-- **The ring term against a stack whose `q_flock` is one aligned block**: `Σ_k d_k Σ_x eq(φ^k(p), x) q(x)`
(any layout, merged point and stack). -/
theorem ringInner_block (L : StackLayout) (rm : List E) (V n off : ℕ) (MP p : List E) (c1 : ℕ → K)
    (hV : V ≤ 64) (hLs : LimbsSmall L) (hlimbs : L.limbs .qflock = [(0, n, off)]) (hal : off % 2 ^ n = 0)
    (hin : off + 2 ^ n ≤ 2 ^ L.vars) (hLV : L.vars ≤ V) (hp : p.length = n) (hMPt : MP.take n = p) :
    ∑ u ∈ range (2 ^ V), termW L rm V .qflock MP ringTwist u * stE c1 L.vars u =
      ∑ k ∈ range 64, (Flock.towerCoefficients rm).getD k 0 *
        ∑ x ∈ range (2 ^ n), cubeEq (twist p k) n x * ofK (c1 (off + x)) := by
  have hlv : lv L .qflock = n := by
    unfold lv
    rw [hlimbs]
    rfl
  have hnL : n ≤ L.vars := by
    have h2 : 2 ^ n ≤ 2 ^ L.vars := by omega
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h2
  have hterm : ∀ u, termW L rm V .qflock MP ringTwist u =
      (∑ k ∈ range 64, (Flock.towerCoefficients rm).getD k 0 *
        ∏ m ∈ range n, (1 + bitN u m + sqn (p.getD m 0) k)) * selT (bitsE u V) n off 64 := by
    intro u
    have hbl : (bitsE u V).length = V := bitsE_length' u V
    unfold termW
    rw [weightAtE_eq _ _ _ _ _ (by rw [hbl]; exact hV) hLs]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.getD_cons_zero]
    rw [contrib_row _ _ _ _ _ _ _ (fun j h ↦ by cases h)]
    simp only [rowVal, ↓reduceIte, partSum, hlimbs, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, limbVal_eq, limbSc, one_mul]
    rw [hlv, hMPt]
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
  have hoff' : off % 2 ^ V / 2 ^ n * 2 ^ n = off := by
    have h1 : off < 2 ^ V := by
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hLV
      have := Nat.one_le_two_pow (n := n)
      omega
    rw [Nat.mod_eq_of_lt h1, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hal)]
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
  rw [Finset.mul_sum]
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

/-- **`RingInner`**: the ring term's inner product with `C1` is `Σ_k d_k q̂(φ^k(p))`, where `q_flock` is one aligned
block of `C1` and the batch has at most `64` variables. -/
theorem ringInner_of (D : Dep) (hV : batchV D.shape ≤ 64) (hq : QfBlock D) : RingInner D := by
  intro s c1 ch fd t vals _ hf
  set n := _root_.KeccakVm.kWords + D.κ
  set p := flockPointAt D.κ fd
  set MP := mergedPoint (mine (relsAt D s ch fd t vals) .c1) p
  have hp : p.length = n := hf.1
  have hMPt : MP.take n = p := by
    have := mergedPoint_take (mine (relsAt D s ch fd t vals) .c1) (ringRel D fd) (ringRel_mem D s ch fd t vals)
      ⟨.qflock, flockPointAt D.κ fd, ringTwist, 1⟩ (by simp [ringRel])
    rw [← hp]
    exact this
  rw [ringInner_block (layoutOf D.shape .c1) (ringMapAt D.κ fd) (batchV D.shape) n (qfOff D.shape) MP p c1 hV
    (limbsSmall_of D.shape hV .c1) hq.limbs hq.aligned hq.inside (layoutVars D.shape .c1) hp hMPt]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [mleE_qf]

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

/-! ## `q_flock`'s block -/

theorem fold_aligned : ∀ (P : List (Column × ℕ × ℕ)) (acc : List (Column × ℕ × ℕ × ℕ) × ℕ),
    P.Pairwise (fun a b ↦ b.2.2 ≤ a.2.2) → (∀ x ∈ P, 2 ^ x.2.2 ∣ acc.2) →
      ∀ b ∈ (P.foldl blkStep acc).1, b ∈ acc.1 ∨ 2 ^ b.2.2.1 ∣ b.2.2.2
  | [], _, _, _, b, hb => Or.inl hb
  | x :: P, (blocks, offset), hs, hd, b, hb => by
    rw [List.foldl_cons] at hb
    have hs' := List.pairwise_cons.mp hs
    have hd' : ∀ y ∈ P, 2 ^ y.2.2 ∣ (blkStep (blocks, offset) x).2 := by
      intro y hy
      obtain ⟨c, l, v⟩ := x
      simp only [blkStep]
      exact Nat.dvd_add (hd y (List.mem_cons_of_mem _ hy))
        (Nat.pow_dvd_pow 2 (hs'.1 y hy))
    rcases fold_aligned P _ hs'.2 hd' b hb with h | h
    · obtain ⟨c, l, v⟩ := x
      simp only [blkStep, List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · exact Or.inl h
      · exact Or.inr (hd _ List.mem_cons_self)
    · exact Or.inr h

theorem fold_inside : ∀ (P : List (Column × ℕ × ℕ)) (acc : List (Column × ℕ × ℕ × ℕ) × ℕ),
    (∀ b ∈ acc.1, b.2.2.2 + 2 ^ b.2.2.1 ≤ acc.2) →
      ∀ b ∈ (P.foldl blkStep acc).1, b.2.2.2 + 2 ^ b.2.2.1 ≤ (P.foldl blkStep acc).2
  | [], _, h => h
  | x :: P, (blocks, offset), h => by
    refine fold_inside P _ fun b hb ↦ ?_
    obtain ⟨c, l, v⟩ := x
    simp only [blkStep, List.mem_append, List.mem_singleton] at hb ⊢
    rcases hb with hb | rfl
    · exact (h b hb).trans (Nat.le_add_right _ _)
    · exact le_rfl

theorem fold_proj : ∀ (P : List (Column × ℕ × ℕ)) (acc : List (Column × ℕ × ℕ × ℕ) × ℕ),
    (P.foldl blkStep acc).1.map (fun b ↦ (b.1, b.2.1, b.2.2.1)) = acc.1.map (fun b ↦ (b.1, b.2.1, b.2.2.1)) ++ P
  | [], _ => by simp
  | x :: P, (blocks, offset) => by
    rw [List.foldl_cons, fold_proj P]
    obtain ⟨c, l, v⟩ := x
    simp [blkStep]

theorem le_two_pow_log2Ceil (n : ℕ) (h : 2 ≤ n) : n ≤ 2 ^ Spec.Pi1.log2Ceil n := by
  unfold Spec.Pi1.log2Ceil
  have hn : ¬ n ≤ 1 := by omega
  simp only [hn, ↓reduceIte]
  have := Nat.lt_log2_self (n := n - 1)
  omega

/-- `C1`'s pieces before the sort. -/
def c1Pieces (S : Shape) : List (Column × ℕ × ℕ) :=
  (c1Columns S).flatMap fun (column, vars, eValued) ↦
    (List.range (if eValued then 3 else 1)).map fun limb ↦ (column, limb, vars)

theorem c1Columns_tail (S : Shape) : ∀ c ∈ (c1Columns S).tail, c.1 ≠ .qflock := by
  simp only [c1Columns, List.getD_eq_getElem?_getD, List.cons_append, List.nil_append, List.append_assoc,
    List.tail_cons, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false, ne_eq, Prod.forall, Prod.mk.injEq, Bool.false_eq, Bool.forall_bool, and_true, Bool.true_eq_false,
    and_false, exists_const, or_self, IsEmpty.forall_iff]
  rintro a b (⟨t, -, (⟨k, -, rfl, -⟩ | ⟨rfl, -⟩)⟩ | ⟨k, -, rfl, -⟩ | ⟨rfl, -⟩) <;> simp

theorem pieces_qflock (v : ℕ) (R : List (Column × ℕ × Bool)) (hR : ∀ c ∈ R, c.1 ≠ .qflock) :
    (((Column.qflock, v, false) :: R).flatMap fun (column, vars, eValued) ↦
      (List.range (if eValued then 3 else 1)).map fun limb ↦ (column, limb, vars)).filter
        (fun x ↦ x.1 == .qflock) = [(.qflock, 0, v)] := by
  rw [List.flatMap_cons, List.filter_append]
  have h2 : (R.flatMap fun (column, vars, eValued) ↦
      (List.range (if eValued then 3 else 1)).map fun limb ↦ (column, limb, vars)).filter
        (fun x ↦ x.1 == .qflock) = [] := by
    refine List.filter_eq_nil_iff.mpr fun x hx ↦ ?_
    obtain ⟨c, hc, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨col, vars, ev⟩ := c
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
    simpa using hR _ hc
  rw [h2]
  rfl

theorem c1Pieces_qflock (S : Shape) :
    (c1Pieces S).filter (fun x ↦ x.1 == .qflock) =
      [(.qflock, 0, S.heights.getD Spec.KeccakVm.opSha3 0 + qflockRowBits)] := by
  unfold c1Pieces
  rw [show c1Columns S = (Column.qflock, S.heights.getD Spec.KeccakVm.opSha3 0 + qflockRowBits, false) ::
    (c1Columns S).tail from rfl]
  exact pieces_qflock _ _ (c1Columns_tail S)

/-- **`q_flock` is one aligned block of `C1`.** -/
theorem qfBlock (D : Dep) : QfBlock D := by
  have hL : layoutOf D.shape .c1 = StackLayout.new (c1Columns D.shape) := rfl
  have hn : _root_.KeccakVm.kWords + D.κ = D.shape.heights.getD Spec.KeccakVm.opSha3 0 + qflockRowBits := by
    show 11 + kappa D.shape = _
    unfold kappa qflockRowBits
    omega
  have hperm : (piecesOf (c1Columns D.shape)).Perm (c1Pieces D.shape) := List.mergeSort_perm _ _
  have hsort : (piecesOf (c1Columns D.shape)).Pairwise (fun a b ↦ b.2.2 ≤ a.2.2) := by
    have := List.pairwise_mergeSort (le := fun a b : Column × ℕ × ℕ ↦ decide (a.2.2 ≥ b.2.2))
      (fun a b c h1 h2 ↦ by simp only [decide_eq_true_eq] at *; omega)
      (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) (c1Pieces D.shape)
    exact this.imp fun h ↦ by simpa using h
  have hq : (piecesOf (c1Columns D.shape)).filter (fun x ↦ x.1 == .qflock) =
      [(.qflock, 0, _root_.KeccakVm.kWords + D.κ)] := by
    have h1 := hperm.filter (fun x ↦ x.1 == .qflock)
    rw [c1Pieces_qflock, ← hn] at h1
    exact List.perm_singleton.mp h1
  rcases hR : (piecesOf (c1Columns D.shape)).foldl blkStep ([], 0) with ⟨B, total⟩
  have hproj := fold_proj (piecesOf (c1Columns D.shape)) ([], 0)
  rw [hR] at hproj
  simp only [List.map_nil, List.nil_append] at hproj
  have hBf : (B.filter fun x ↦ x.1 == .qflock).map (fun b ↦ (b.1, b.2.1, b.2.2.1)) =
      [(.qflock, 0, _root_.KeccakVm.kWords + D.κ)] := by
    rw [← hq, ← hproj, List.filter_map]
    rfl
  obtain ⟨b, hb1, hb2⟩ := List.map_eq_singleton_iff.mp hBf
  obtain ⟨c, l, v, o⟩ := b
  simp only [Prod.mk.injEq] at hb2
  obtain ⟨rfl, rfl, rfl⟩ := hb2
  have hbmem : (Column.qflock, 0, _root_.KeccakVm.kWords + D.κ, o) ∈ B :=
    List.mem_of_mem_filter (by rw [hb1]; exact List.mem_singleton_self _)
  have hnew : (StackLayout.new (c1Columns D.shape)).blocks = B ∧
      (StackLayout.new (c1Columns D.shape)).vars = max (Spec.Pi1.log2Ceil (max total 2)) minVariables := by
    rw [stackLayout_new_eq, hR]
    exact ⟨rfl, rfl⟩
  have hlimbs : (layoutOf D.shape .c1).limbs .qflock = [(0, _root_.KeccakVm.kWords + D.κ, o)] := by
    rw [hL]
    show ((StackLayout.new (c1Columns D.shape)).blocks.filter fun x ↦ x.1 == .qflock).map _ = _
    rw [hnew.1, hb1]
    rfl
  have hoff : qfOff D.shape = o := by
    unfold qfOff
    rw [hlimbs]
    rfl
  refine ⟨by rw [hlimbs, hoff], ?_, ?_⟩
  · rw [hoff]
    have h := fold_aligned (piecesOf (c1Columns D.shape)) ([], 0) hsort (by simp) _ (by rw [hR]; exact hbmem)
    rcases h with h | h
    · simp at h
    · exact Nat.mod_eq_zero_of_dvd h
  · rw [hoff, hL, hnew.2]
    have h := fold_inside (piecesOf (c1Columns D.shape)) ([], 0) (by simp) _ (by rw [hR]; exact hbmem)
    rw [hR] at h
    have h2 := le_two_pow_log2Ceil (max total 2) (le_max_right _ _)
    have h3 : 2 ^ Spec.Pi1.log2Ceil (max total 2) ≤ 2 ^ max (Spec.Pi1.log2Ceil (max total 2)) minVariables :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have h4 : total ≤ max total 2 := le_max_left _ _
    exact h.trans (h4.trans (h2.trans h3))

/-- info: 'Pi1.Ids.qfBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Ids.qfBlock

/-- **`RingInner`** at a batch of at most `64` variables. -/
theorem ringInner_holds (D : Dep) (hV : batchV D.shape ≤ 64) : RingInner D := ringInner_of D hV (qfBlock D)

/-- info: 'Pi1.Ids.ringInner_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Ids.ringInner_of

end Pi1.Ids

end
