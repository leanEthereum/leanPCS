module

public import Pi2.Sound.Circuit.Check

/-!
# π2's compiled circuit: the PIOP's pushes are the layout's

The PIOP's circuit `adapt L` turns each non-forward role of a block of the layout `L` into a pair with that role's
formula (`pairsOk`); the blocks are disjoint (`blocksOk`). So a position's push in the PIOP (`Pi2.Piop.pushesAt`: its
pair's formula on its row, or its own value) is the layout's (`Pi2.Circuit.Lay.push`: its role's formula on its row's
cells, or its pull), read in `K` (`pushesAt_eq`), on a witness polynomial whose values on `V_m` are the words `w`.
A pair of `adapt L` holds exactly the positions of a block's row of its role (`pair_block`, `block_pair`).
-/

@[expose] public section

namespace Pi2.Sound

open Polynomial LeanVM.Parameters Spec.Pi2 Pi2.Circuit
open Pi2.Piop (pairAt InPairAt pushesAt Shape InPair omega cantorOK)

variable {L : Layout.Circuit}

/-! ## Rows and blocks -/

theorem regionAt_eq (hB : blocksOk L = true) {b : Layout.Block} (hb : b ∈ L.blocks) {y : Nat}
    (hy : holdsRow y b = true) : Lay.regionAt L y = some b.region := by
  unfold Lay.regionAt
  change (L.blocks.find? (holdsRow y)).map (·.region) = _
  cases h : L.blocks.find? (holdsRow y) with
  | none => exact absurd hy (by rw [List.find?_eq_none] at h; exact h b hb)
  | some b' =>
    rw [blocksOk_spec hB (List.mem_of_find?_eq_some h) hb (List.find?_some h) hy]
    rfl

theorem regionAt_some {y r : Nat} (h : Lay.regionAt L y = some r) :
    ∃ b ∈ L.blocks, holdsRow y b = true ∧ b.region = r := by
  unfold Lay.regionAt at h
  change (L.blocks.find? (holdsRow y)).map (·.region) = _ at h
  cases hf : L.blocks.find? (holdsRow y) with
  | none => rw [hf] at h; cases h
  | some b =>
    rw [hf] at h
    exact ⟨b, List.mem_of_find?_eq_some hf, List.find?_some hf, Option.some.inj h⟩

/-- A position of a pair's coset, by its row and role. -/
theorem inPair_iff {r s fr k j : Nat} (hk : k < 2 ^ r) :
    InPair r s fr k j ↔ fr ≤ j / 2 ^ r ∧ j / 2 ^ r < fr + 2 ^ s ∧ j % 2 ^ r = k := by
  have hp : 0 < 2 ^ r := Nat.two_pow_pos r
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Nat.add_comm _ k, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hk, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hk]
    omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨j / 2 ^ r - fr, by omega, ?_⟩
    rw [Nat.add_sub_cancel' h1, ← h3, Nat.mul_comm]
    exact (Nat.div_add_mod j (2 ^ r)).symm

theorem formulaAt_of_holds (hB : blocksOk L = true) {b : Layout.Block} (hb : b ∈ L.blocks) {j : Nat}
    (hy : holdsRow (j / Lay.width L) b = true) : Lay.formulaAt L j = roleOf L b (j % Lay.width L) := by
  unfold Lay.formulaAt
  rw [regionAt_eq hB hb hy]
  rfl

/-! ## Pairs and blocks -/

theorem pairAt_mem {C : Circuit} {q : Nat} (hq : q < C.pairs.size) : pairAt C q ∈ C.pairs.toList := by
  rw [Pi2.Piop.pairAt_eq C hq]
  exact Array.getElem_mem_toList hq

theorem shapeOk_role {C : Circuit} (hS : shapeOk C = true) {p : Pair} (hp : p ∈ C.pairs.toList) :
    p.role < 2 ^ C.logRow := by
  have := (shapeOk_spec hS).2.2.2.2.1 p hp
  unfold pairShapeOk at this
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.2

/-- **A pair's position is its block's row and role**: the role is not a forward and the pair's formula is the
role's. -/
theorem pair_block (hB : blocksOk L = true) (hP : pairsOk L (adapt L) = true) (hS : shapeOk (adapt L) = true)
    {q : Nat} (hq : q < (adapt L).pairs.size) {j : Nat} (hin : InPairAt (adapt L) q j) :
    Lay.formulaAt L j ≠ .forward ∧ Pi2.Piop.formulaAt (adapt L) q = adaptFormula (Lay.formulaAt L j) ∧
      (pairAt (adapt L) q).role = j % Lay.width L := by
  have hmem := pairAt_mem hq
  obtain ⟨b, hb, hrow, hlog, hf, hform⟩ := pairsOk_pair hP hmem
  have hrole : (pairAt (adapt L) q).role < 2 ^ L.logWidth := shapeOk_role hS hmem
  have hin' := (inPair_iff hrole).mp hin
  have hy : holdsRow (j / Lay.width L) b = true := by
    unfold holdsRow Lay.width
    rw [hrow, hlog]
    simp only [decide_eq_true_eq]
    exact ⟨hin'.1, hin'.2.1⟩
  have hfj := formulaAt_of_holds hB hb hy
  have hk : j % Lay.width L = (pairAt (adapt L) q).role := hin'.2.2
  rw [hk] at hfj
  exact ⟨hfj ▸ hf, by rw [hfj]; exact hform, hk.symm⟩

/-- **A position of a non-forward role is a pair's.** -/
theorem block_pair (hP : pairsOk L (adapt L) = true) {j : Nat} (hf : Lay.formulaAt L j ≠ .forward) :
    ∃ q < (adapt L).pairs.size, InPairAt (adapt L) q j := by
  unfold Lay.formulaAt at hf
  cases hr : Lay.regionAt L (j / Lay.width L) with
  | none => rw [hr] at hf; exact absurd rfl hf
  | some r =>
    rw [hr] at hf
    obtain ⟨b, hb, hy, rfl⟩ := regionAt_some hr
    have hk : j % Lay.width L < 2 ^ L.logWidth := Nat.mod_lt _ (Nat.two_pow_pos _)
    obtain ⟨p, hp, hrow, hlog, hrole⟩ := pairsOk_role hP hb hk hf
    obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hp
    rw [Array.length_toList] at hq
    refine ⟨q, hq, ?_⟩
    unfold InPairAt
    rw [Pi2.Piop.pairAt_eq _ hq, ← Array.getElem_toList]
    have hrole' : (adapt L).pairs.toList[q].role < 2 ^ (adapt L).logRow := by rw [hrole]; exact hk
    rw [inPair_iff hrole', hrow, hlog, hrole]
    unfold holdsRow at hy
    simp only [decide_eq_true_eq] at hy
    exact ⟨hy.1, hy.2, rfl⟩

/-! ## The PIOP circuit's shape -/

/-- **`adapt L`'s shape**, from the checks. -/
theorem shape_of (hS : shapeOk (adapt L) = true) (hK : L.kappa.all (·.2 == 0) = true) : Shape (adapt L) := by
  obtain ⟨h16, h24, h5, -, hps, hrow, hapart, -⟩ := shapeOk_spec hS
  have hshape : ∀ q < (adapt L).pairs.size, Pi2.Piop.PairShape (adapt L).logN (adapt L).logRow
      (pairAt (adapt L) q).logRows (pairAt (adapt L) q).firstRow (pairAt (adapt L) q).role := by
    intro q hq
    have := hps _ (pairAt_mem hq)
    unfold pairShapeOk at this
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    exact ⟨Nat.dvd_of_mod_eq_zero this.1.1, this.1.2, this.2, by omega, by unfold extBasis; omega⟩
  refine ⟨by omega, by unfold tagBits; omega, ?_, hshape, hrow, ?_⟩
  · rw [adapt_kappa, List.filter_eq_nil_iff]
    intro e he
    have := List.all_eq_true.mp hK e he
    simp only [beq_iff_eq] at this
    simp [this]
  · intro j _ i hi i' hi' hin hin'
    by_contra hne
    have ha := hapart i hi i' hi' hne
    rw [← Pi2.Piop.pairAt, ← Pi2.Piop.pairAt] at ha
    have h1 := (inPair_iff (hshape i hi).role).mp hin
    have h2 := (inPair_iff (hshape i' hi').role).mp hin'
    unfold pairsApart at ha
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at ha
    rcases ha with (h | h) | h
    · exact h (h1.2.2.symm.trans h2.2.2)
    · omega
    · omega

/-! ## Formulas in `K` -/

theorem foldl_add_sum {M : Type} [AddCommMonoid M] {α : Type} (f : α → M) :
    ∀ (l : List α) (init : M), l.foldl (fun acc x ↦ acc + f x) init = init + (l.map f).sum
  | [], _ => by simp
  | x :: l, init => by rw [List.foldl_cons, foldl_add_sum f l, List.map_cons, List.sum_cons, add_assoc]

theorem gammas_zero (spec : VerifierSpec) (γ : E) : Pi2.Piop.gammasOf spec γ 0 = 1 := by
  unfold Pi2.Piop.gammasOf
  rw [Pi2.Piop.at_powers γ (by omega), pow_zero]

theorem exprFormula_cells {P : Layout.Poly} {x : Nat} (hx : x ∈ (exprFormula P).cells) : x ∈ P.reads := by
  unfold Formula.cells at hx
  rw [List.mem_mergeSort, List.mem_eraseDups] at hx
  unfold Layout.Poly.reads
  unfold exprFormula Lin.cells Lin.cell at hx
  simp only [List.map_map, List.mem_append, List.mem_map, List.mem_flatMap, Function.comp_apply] at hx
  simp only [List.mem_append, List.mem_map, List.mem_flatMap]
  rcases hx with ⟨⟨c, k⟩, hm, rfl⟩ | ⟨⟨k, a, b⟩, ⟨⟨a', b', k'⟩, hm, he⟩, hx⟩
  · exact Or.inl ⟨_, hm, rfl⟩
  · simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl, rfl⟩ := he
    refine Or.inr ⟨_, hm, ?_⟩
    rcases (by simpa using hx : a' = x ∨ b' = x) with rfl | rfl <;> simp

/-- **A polynomial's formula on cells of `K` is the polynomial in `K`.** -/
theorem exprFormula_eval (P : Layout.Poly) (g : Nat → K) (gammas : Nat → E) (h0 : gammas 0 = 1) :
    (exprFormula P).eval (fun x ↦ kE (g x)) gammas = kE (P.eval g) := by
  have hk : ∀ x : K, (Coeff.k x).eval gammas = kE x := fun x ↦ by
    show kE x * gammas 0 = kE x
    rw [h0, mul_one]
  have hc : ∀ a, (Lin.cell a).eval (fun x ↦ kE (g x)) gammas = kE (g a) := fun a ↦ by
    show (0 : E) + 1 * gammas 0 * kE (g a) = kE (g a)
    rw [h0, zero_add, one_mul, one_mul]
  have hlin : ∀ (l : List (Nat × K)) (init : K),
      (l.map fun (x : Nat × K) ↦ (Coeff.k x.2, x.1)).foldl
        (fun acc (x : Coeff × Nat) ↦ acc + x.1.eval gammas * kE (g x.2)) (kE init) =
      kE (l.foldl (fun acc (x : Nat × K) ↦ acc + x.2 * g x.1) init) := by
    intro l
    induction l with
    | nil => intro init; rfl
    | cons x l ih =>
      intro init
      simp only [List.map_cons, List.foldl_cons]
      rw [hk, ← ih]
      simp only [kE_eq_algebraMap, map_add, map_mul]
  have hquad : ∀ (l : List (Nat × Nat × K)) (init : K),
      (l.map fun (x : Nat × Nat × K) ↦ (Coeff.k x.2.2, Lin.cell x.1, Lin.cell x.2.1)).foldl
        (fun acc (x : Coeff × Lin × Lin) ↦
          acc + x.1.eval gammas * x.2.1.eval (fun x ↦ kE (g x)) gammas * x.2.2.eval (fun x ↦ kE (g x)) gammas)
        (kE init) =
      kE (l.foldl (fun acc (x : Nat × Nat × K) ↦ acc + x.2.2 * (g x.1 * g x.2.1)) init) := by
    intro l
    induction l with
    | nil => intro init; rfl
    | cons x l ih =>
      intro init
      simp only [List.map_cons, List.foldl_cons]
      rw [hk, hc, hc, ← ih]
      simp only [kE_eq_algebraMap, map_add, map_mul]
      ring_nf
  have hL : (exprFormula P).lin.eval (fun x ↦ kE (g x)) gammas =
      kE (P.linear.foldl (fun acc (x : Nat × K) ↦ acc + x.2 * g x.1) P.constant) := by
    rw [← hlin]
    unfold exprFormula Lin.eval
    dsimp only
    by_cases hz : P.constant = 0
    · simp only [hz, beq_self_eq_true, ↓reduceIte]
      rw [show kE 0 = 0 from rfl]
    · have : (P.constant == 0) = false := by simpa using hz
      simp only [this, Bool.false_eq_true, ↓reduceIte]
      rw [hk]
  unfold Formula.eval
  rw [hL]
  exact hquad P.quadratic _

/-! ## The pushes -/

/-- `j ⊕ x ⊕ (j mod W)` is cell `x` of `j`'s row. -/
theorem xor_row (r j x : Nat) (hx : x < 2 ^ r) : j ^^^ (x ^^^ j % 2 ^ r) = j / 2 ^ r * 2 ^ r + x := by
  have hd : 2 ^ r ∣ j / 2 ^ r * 2 ^ r := Nat.dvd_mul_left _ _
  have hm : j % 2 ^ r < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos r)
  have e1 : j / 2 ^ r * 2 ^ r ^^^ j % 2 ^ r = j := by
    rw [← Heap.add_eq_xor_of_dvd hd hm]; exact Nat.div_add_mod' j _
  calc j ^^^ (x ^^^ j % 2 ^ r) = (j / 2 ^ r * 2 ^ r ^^^ j % 2 ^ r) ^^^ (x ^^^ j % 2 ^ r) := by rw [e1]
    _ = j / 2 ^ r * 2 ^ r ^^^ x := by
      rw [Nat.xor_comm x, Nat.xor_assoc, ← Nat.xor_assoc (j % 2 ^ r), Nat.xor_self, Nat.zero_xor]
    _ = j / 2 ^ r * 2 ^ r + x := (Heap.add_eq_xor_of_dvd hd hx).symm

theorem kappaAt_zero (hK : L.kappa.all (·.2 == 0) = true) (j : Nat) : Lay.kappaAt L j = 0 := by
  unfold Lay.kappaAt
  cases h : L.kappa.find? (·.1 == j) with
  | none => rfl
  | some e =>
    have := List.all_eq_true.mp hK e (List.mem_of_find?_eq_some h)
    simpa using this

/-- **A non-port position's push in the PIOP is its push in the layout**, read in `K`, on a witness polynomial
whose values on `V_m` are the words `w`. -/
theorem pushesAt_eq (hB : blocksOk L = true) (hP : pairsOk L (adapt L) = true) (hS : shapeOk (adapt L) = true)
    (hK : L.kappa.all (·.2 == 0) = true) (S : Shape (adapt L)) {wP : E[X]} {w : Nat → K}
    (hw : ∀ x < 2 ^ L.logN, wP.eval (omega x) = kE (w x)) (γ : E) {j : Nat} (hj : j < 2 ^ L.logN)
    (hnp : ¬ Lay.IsPort L j) : pushesAt (adapt L) wP γ j = kE (Lay.push L w j) := by
  have hrN : L.logWidth ≤ L.logN := by
    have := shapeOk_spec hS
    rw [adapt_logRow, adapt_logN] at this
    omega
  cases hf : Lay.formulaAt L j with
  | forward =>
    rw [Pi2.Piop.pushesAt_free (adapt L) wP S γ hj fun q hq hin ↦ (pair_block hB hP hS hq hin).1 hf, hw j hj]
    unfold Lay.push
    rw [hf]
  | port limbs => exact absurd ⟨limbs, hf⟩ hnp
  | expr P =>
    obtain ⟨q, hq, hin⟩ := block_pair hP (by rw [hf]; intro h; cases h)
    obtain ⟨-, hform, hrole⟩ := pair_block hB hP hS hq hin
    rw [Pi2.Piop.pushesAt_inPair (adapt L) wP S γ hq hj hin, hform, hf, hrole]
    simp only [adaptFormula]
    have hrow : ∀ x ∈ (exprFormula P).cells, wP.eval (omega (j ^^^ (x ^^^ j % Lay.width L))) =
        kE (Lay.rowCells L w j x) := by
      intro x hx
      have hx' : x < 2 ^ L.logWidth := by
        have := S.inRow q hq x
        rw [hform, hf] at this
        exact this hx
      simp only [Lay.width, Lay.rowCells]
      rw [xor_row _ _ _ hx']
      refine hw _ ?_
      have h1 : j / 2 ^ L.logWidth < 2 ^ (L.logN - L.logWidth) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.sub_add_cancel hrN]; exact hj
      calc j / 2 ^ L.logWidth * 2 ^ L.logWidth + x < (j / 2 ^ L.logWidth + 1) * 2 ^ L.logWidth := by
            rw [Nat.add_mul, one_mul]; omega
        _ ≤ 2 ^ (L.logN - L.logWidth) * 2 ^ L.logWidth := Nat.mul_le_mul_right _ h1
        _ = 2 ^ L.logN := by rw [← pow_add, Nat.sub_add_cancel hrN]
    rw [Pi2.Piop.Formula_eval_congr _ hrow, exprFormula_eval P _ _ (gammas_zero _ γ)]
    unfold Lay.push
    rw [hf, kappaAt_zero hK]
    simp only [add_zero]

end Pi2.Sound

/-- info: 'Pi2.Sound.pushesAt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Sound.pushesAt_eq

end
