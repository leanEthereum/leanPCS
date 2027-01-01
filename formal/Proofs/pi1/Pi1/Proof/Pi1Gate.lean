module

public import Pi1.Proof.BusEqValues

/-!
# The identities at `t` as polynomials

A column is the polynomial `columnP` in `t`, a column of values the polynomial `valuesP` at the coordinates
`y_l = Σ_m a[l][m] X^(2^m)` (`coordinateP`). `I_0` is the value of `gateP`, the sum of its relations times
`γ^k w_G / w_k` and `w_G Q_W`, which has degree below `2^(max G (m + 1) + 2)`. The identities of the copy blocks and of
the shuffle are values of polynomials of the same bound.
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters Spec.Pi1 Spec.Pi1.Keccak Pi1.Statement Finset Polynomial
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-! ## Columns as polynomials -/

/-- `polyAt` as a polynomial. -/
noncomputable def columnP (S : ℕ → ℕ → E) (c : Column) : E[X] :=
  Pi1.Ids.mlP (fun i ↦ S c.stack (c.offset + i)) c.vars Pi1.Ids.digitP

/-- `limbsAt` as a polynomial. -/
noncomputable def limbsP (S : ℕ → ℕ → E) (limbs : Limbs) : E[X] :=
  (limbs.zipIdx.map fun cj ↦ C (yPowers.getD cj.2 0) * columnP S cj.1).sum

/-- The coordinate `y_l` as a polynomial. -/
noncomputable def coordinateP (r l : ℕ) : E[X] :=
  (((functionals r).getD l []).zipIdx.map fun am ↦ C (ofK am.1) * X ^ 2 ^ am.2).sum

/-- `valuesAt` as a polynomial. -/
noncomputable def valuesP (S : ℕ → ℕ → E) (c : Column) : E[X] :=
  Pi1.Ids.mlP (fun i ↦ S c.stack (c.offset + i)) c.vars (coordinateP c.vars)

/-- A claim at polynomial coordinates is the table read at their values. -/
theorem eval_mlP_rowValue (w : ℕ → E) (pt : ℕ → E[X]) {n : ℕ} {p : List E} (hn : p.length = n) (t : E)
    (hp : ∀ l < n, (pt l).eval t = p.getD l 0) : (Pi1.Ids.mlP w n pt).eval t = rowValue w p := by
  subst hn
  rw [Pi1.Ids.eval_mlP w _ pt t p hp, rowValue]
  exact sum_congr rfl fun x _ ↦ by rw [cubeEq_eq_eqAt]

theorem eval_columnP (S : ℕ → ℕ → E) (c : Column) (z : E) : (columnP S c).eval z = polyAt S c z :=
  eval_mlP_digitP _ _ z

theorem eval_limbsP (S : ℕ → ℕ → E) (limbs : Limbs) (z : E) : (limbsP S limbs).eval z = limbsAt S limbs z := by
  rw [limbsP, eval_listSum, List.map_map, limbsAt]
  exact congrArg List.sum (List.map_congr_left fun ⟨c, j⟩ _ ↦ by
    rw [Function.comp_apply, eval_mul, eval_C, eval_columnP])

theorem eval_coordinateP (r l : ℕ) (t : E) : (coordinateP r l).eval t = (coordinatesAt t r).getD l 0 := by
  rw [coordinateP, eval_listSum, List.map_map, coordinatesAt, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  cases (functionals r)[l]? with
  | none => rfl
  | some row =>
    rw [Option.getD_some, Option.map_some, Option.getD_some]
    exact congrArg List.sum (List.map_congr_left fun ⟨a, m⟩ _ ↦ by
      rw [Function.comp_apply, eval_mul, eval_C, eval_pow, eval_X])

theorem eval_valuesP (S : ℕ → ℕ → E) (c : Column) (z : E) : (valuesP S c).eval z = valuesAt S c z :=
  eval_mlP_rowValue _ _ (by simp only [coordinatesAt, functionals, List.length_map, List.length_range]) z
    fun l _ ↦ eval_coordinateP c.vars l z

/-! ## Degrees of columns -/

theorem getD_mem_of_lt {α : Type} {l : List α} {i : ℕ} (d : α) (h : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

theorem vars_getD_le {l : List Column} {n : ℕ} (h : ∀ c ∈ l, c.vars ≤ n) (i : ℕ) : (l.getD i default).vars ≤ n :=
  getElem!_eq_getD l i ▸ getElem!_vars h i

theorem natDegree_list_sum_le_of {l : List E[X]} {n : ℕ} (h : ∀ p ∈ l, p.natDegree ≤ n) : l.sum.natDegree ≤ n := by
  induction l with
  | nil => rw [List.sum_nil, natDegree_zero]; exact Nat.zero_le n
  | cons p l ih =>
    rw [List.sum_cons]
    exact (natDegree_add_le _ _).trans
      (max_le (h p List.mem_cons_self) (ih fun q hq ↦ h q (List.mem_cons_of_mem p hq)))

theorem natDegree_columnP_lt (S : ℕ → ℕ → E) {c : Column} {v : ℕ} (h : c.vars ≤ v) :
    (columnP S c).natDegree < 2 ^ v :=
  (natDegree_mlP_digitP_lt _ _).trans_le (Nat.pow_le_pow_right two_pos h)

theorem natDegree_limbsP_lt (S : ℕ → ℕ → E) {limbs : Limbs} {v : ℕ} (h : ∀ c ∈ limbs, c.vars ≤ v) :
    (limbsP S limbs).natDegree < 2 ^ v :=
  Nat.lt_of_le_sub_one (by positivity) (natDegree_list_sum_le_of fun p hp ↦ by
    obtain ⟨⟨c, j⟩, hcj, rfl⟩ := List.mem_map.mp hp
    exact Nat.le_sub_one_of_lt
      ((natDegree_C_mul_le _ _).trans_lt (natDegree_columnP_lt S (h c (List.fst_mem_of_mem_zipIdx hcj)))))

theorem length_getD_functionals_le (r l : ℕ) : ((functionals r).getD l []).length ≤ r := by
  rw [List.getD_eq_getElem?_getD]
  cases hl : (functionals r)[l]? with
  | none => exact Nat.zero_le r
  | some row => rw [Option.getD_some, length_of_mem_functionals (List.mem_of_getElem? hl)]

/-- A coordinate of `r ≤ n + 1` variables has degree at most `2^n`. -/
theorem natDegree_coordinateP_le {r n : ℕ} (hr : r ≤ n + 1) (l : ℕ) : (coordinateP r l).natDegree ≤ 2 ^ n :=
  natDegree_list_sum_le_of fun p hp ↦ by
    obtain ⟨⟨a, m⟩, ham, rfl⟩ := List.mem_map.mp hp
    have hm : m < _ + 0 := List.snd_lt_of_mem_zipIdx ham
    have := length_getD_functionals_le r l
    exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (Nat.pow_le_pow_right two_pos (by omega)))

theorem natDegree_valuesP_le (S : ℕ → ℕ → E) {c : Column} {n : ℕ} (h : c.vars ≤ n + 1) :
    (valuesP S c).natDegree ≤ (n + 1) * 2 ^ n :=
  (Pi1.Ids.natDegree_mlP_le _ _ _).trans ((sum_le_sum fun l _ ↦ natDegree_coordinateP_le h l).trans (by
    rw [sum_const, card_range, smul_eq_mul]; exact Nat.mul_le_mul_right _ h))

/-! ## Digits -/

/-- `Π_(h ≤ j < G) (1 + w_j)`. -/
noncomputable def ratioP (h G : ℕ) : E[X] := ∏ j ∈ Finset.Ico h G, (1 + Pi1.Ids.digitP j)

theorem digitP_monic (r : ℕ) : (Pi1.Ids.digitP r).Monic := by
  rw [digitP_eq_digitPoly]; exact (Pi2.Piop.digitPoly_monic r).1

theorem natDegree_digitP_eq (r : ℕ) : (Pi1.Ids.digitP r).natDegree = 2 ^ r := by
  rw [digitP_eq_digitPoly]; exact (Pi2.Piop.digitPoly_monic r).2

/-- `w_G = w_h Π_(h ≤ j < G) (1 + w_j)`. -/
theorem digitP_eq_mul_ratioP {h G : ℕ} (hG : h ≤ G) : Pi1.Ids.digitP G = Pi1.Ids.digitP h * ratioP h G := by
  induction G, hG using Nat.le_induction with
  | base => rw [ratioP, Ico_self, prod_empty, mul_one]
  | succ G hG ih => rw [ratioP, prod_Ico_succ_top hG, ← ratioP, ← mul_assoc, ← ih, Pi1.Ids.digitP]; ring

theorem eval_ratioP (h G : ℕ) (t : E) : (ratioP h G).eval t = ∏ j ∈ Ico h G, (1 + digitAt t j) := by
  simp only [ratioP, eval_prod, eval_add, eval_one, digitAt_eq_eval]

/-! ## The gate identity -/

/-- Relation `k` of the gate table, the gate, then the eight masked limbs, then the fifty lanes against the raw
lanes. -/
noncomputable def relationP (S : ℕ → ℕ → E) (layout : Layout) (k : ℕ) : E[X] :=
  let op (x : ℕ) := layout.operands.getD x []
  if k = 0 then limbsP S (op 0) * limbsP S (op 1) + limbsP S (op 2) + limbsP S (op 3)
  else if k < 9 then columnP S (layout.masks.getD ((k - 1) / 2) default) *
    columnP S ((op ((k - 1) / 2)).getD (1 + (k - 1) % 2) default)
  else columnP S (layout.lanes.getD (k - 9) default) + valuesP S (layout.raw.getD (k - 9) default)

/-- The domain of relation `k`, `w_G` for the gate and the masks and `w_h` for the lanes. -/
noncomputable def divisorP (layout : Layout) (k : ℕ) : E[X] :=
  if k < 9 then Pi1.Ids.digitP layout.gateVars else Pi1.Ids.digitP (layout.packs.log + 4)

/-- `I_0` as a polynomial in `t`. -/
noncomputable def gateP (S : ℕ → ℕ → E) (layout : Layout) (γ : E) : E[X] :=
  ∑ k ∈ Finset.range 59, C (γ ^ k) * (Pi1.Ids.digitP layout.gateVars /ₘ divisorP layout k) * relationP S layout k +
    Pi1.Ids.digitP layout.gateVars * limbsP S layout.quotient

theorem divisorP_monic (layout : Layout) (k : ℕ) : (divisorP layout k).Monic := by
  unfold divisorP; split_ifs <;> exact digitP_monic _

theorem divisorP_monic_dvd (layout : Layout) (hG : layout.packs.log + 4 ≤ layout.gateVars) (k : ℕ) :
    (divisorP layout k).Monic ∧ divisorP layout k ∣ Pi1.Ids.digitP layout.gateVars := by
  refine ⟨divisorP_monic layout k, ?_⟩
  unfold divisorP
  split_ifs
  · exact dvd_rfl
  · exact ⟨_, digitP_eq_mul_ratioP hG⟩

theorem divByMonic_divisorP_of_lt (layout : Layout) {k : ℕ} (hk : k < 9) :
    Pi1.Ids.digitP layout.gateVars /ₘ divisorP layout k = 1 := by
  rw [divisorP, ite_eq_left hk]
  simpa only [mul_one] using mul_divByMonic_cancel_left (1 : E[X]) (digitP_monic layout.gateVars)

theorem divByMonic_divisorP_of_ge (layout : Layout) (hG : layout.packs.log + 4 ≤ layout.gateVars) {k : ℕ}
    (hk : ¬k < 9) :
    Pi1.Ids.digitP layout.gateVars /ₘ divisorP layout k = ratioP (layout.packs.log + 4) layout.gateVars := by
  rw [divisorP, ite_eq_right hk, digitP_eq_mul_ratioP hG, mul_divByMonic_cancel_left _ (digitP_monic _)]

theorem relationP_mask (S : ℕ → ℕ → E) (layout : Layout) {x i : ℕ} (hx : x < 4) (hi : i < 2) :
    relationP S layout (i + 2 * x + 1) = columnP S (layout.masks.getD x default) *
      columnP S ((layout.operands.getD x []).getD (1 + i) default) := by
  have hk : (i + 2 * x + 1 - 1) / 2 = x ∧ (i + 2 * x + 1 - 1) % 2 = i := by omega
  simp only [relationP]
  rw [ite_eq_right (by omega), ite_eq_left (by omega), hk.1, hk.2]

theorem relationP_lane (S : ℕ → ℕ → E) (layout : Layout) (l : ℕ) :
    relationP S layout (9 + l) = columnP S (layout.lanes.getD l default) + valuesP S (layout.raw.getD l default) := by
  simp only [relationP]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- A sum over two zipped lists of length `n` with their indices is a sum over `range n`. -/
theorem sum_zip_zipIdx {α β : Type} (f : (α × β) × ℕ → E) {l : List α} {l' : List β} {n : ℕ} (hl : l.length = n)
    (hl' : l'.length = n) (d : α) (d' : β) :
    ((l.zip l').zipIdx.map f).sum = ∑ i ∈ range n, f ((l.getD i d, l'.getD i d'), i) := by
  have hz : (l.zip l').length = n := by rw [List.length_zip, hl, hl', min_self]
  rw [sum_zipIdx, hz]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi : i < n := mem_range.mp hi
  rw [List.getElem?_eq_getElem (hz ▸ hi), Option.map_some, Option.getD_some, List.getElem_zip,
    List.getD_eq_getElem _ _ (hl ▸ hi), List.getD_eq_getElem _ _ (hl' ▸ hi), zero_add]

/-- **`gateP` at `t` is `I_0`.** -/
theorem eval_gateP (S : ℕ → ℕ → E) (layout : Layout) (hm : layout.masks.length = 4) (ho : layout.operands.length = 4)
    (hl : layout.lanes.length = 50) (hr : layout.raw.length = 50) (hG : layout.packs.log + 4 ≤ layout.gateVars)
    (α ζ γ t η : E) : (gateP S layout γ).eval t = gateIdentity S layout ⟨α, ζ, γ, t, η⟩ := by
  have hterm (k : ℕ) : (C (γ ^ k) * (Pi1.Ids.digitP layout.gateVars /ₘ divisorP layout k) *
      relationP S layout k).eval t =
      γ ^ k * (Pi1.Ids.digitP layout.gateVars /ₘ divisorP layout k).eval t * (relationP S layout k).eval t := by
    rw [eval_mul, eval_mul, eval_C]
  have hmask (x : ℕ) (hx : x ∈ range 4) : ∑ i ∈ range 2, (C (γ ^ (i + 2 * x + 1)) *
      (Pi1.Ids.digitP layout.gateVars /ₘ divisorP layout (i + 2 * x + 1)) *
        relationP S layout (i + 2 * x + 1)).eval t =
      polyAt S (layout.masks.getD x default) t *
        (γ ^ (1 + 2 * x) * polyAt S ((layout.operands.getD x []).getD 1 default) t +
          γ ^ (2 + 2 * x) * polyAt S ((layout.operands.getD x []).getD 2 default) t) := by
    have hx : x < 4 := mem_range.mp hx
    rw [sum_range_succ, sum_range_one, hterm, hterm, divByMonic_divisorP_of_lt layout (by omega),
      divByMonic_divisorP_of_lt layout (by omega), relationP_mask S layout hx (by omega),
      relationP_mask S layout hx (by omega)]
    simp only [eval_mul, eval_one, eval_columnP, Nat.reduceAdd, add_zero]
    ring
  have hlane (l : ℕ) (_ : l ∈ range 50) : (C (γ ^ (9 + l)) *
      (Pi1.Ids.digitP layout.gateVars /ₘ divisorP layout (9 + l)) * relationP S layout (9 + l)).eval t =
      γ ^ (9 + l) * (∏ j ∈ Ico (layout.packs.log + 4) layout.gateVars, (1 + digitAt t j)) *
        (polyAt S (layout.lanes.getD l default) t + valuesAt S (layout.raw.getD l default) t) := by
    rw [hterm, divByMonic_divisorP_of_ge layout hG (by omega), relationP_lane, eval_ratioP, eval_add, eval_columnP,
      eval_valuesP]
  have hzero : (C (γ ^ 0) * (Pi1.Ids.digitP layout.gateVars /ₘ divisorP layout 0) * relationP S layout 0).eval t =
      limbsAt S (layout.operands.getD 0 []) t * limbsAt S (layout.operands.getD 1 []) t +
        limbsAt S (layout.operands.getD 2 []) t + limbsAt S (layout.operands.getD 3 []) t := by
    rw [hterm, divByMonic_divisorP_of_lt layout (by omega)]
    simp only [relationP, ↓reduceIte, pow_zero, eval_one, one_mul, eval_add, eval_mul, eval_limbsP]
  rw [gateP, eval_add, eval_finsetSum, show 59 = 9 + 50 from rfl, sum_range_add, sum_range_succ',
    show 8 = 2 * 4 from rfl, sum_range_mul, sum_congr rfl hmask, sum_congr rfl hlane, hzero, eval_mul, eval_limbsP,
    ← digitAt_eq_eval]
  simp only [gateIdentity]
  rw [sum_zip_zipIdx _ hm ho default [], sum_zip_zipIdx _ hl hr default default]
  ring

/-- **`I_0` has degree below `2^(max G (m + 1) + 2)`.** The lanes need `(h − 2) 2^(h − 1) < 2^G`. -/
theorem natDegree_gateP_lt (S : ℕ → ℕ → E) (layout : Layout) (hfits : LayoutFits layout) (hm : layout.masks.length = 4)
    (ho : layout.operands.length = 4) (hl : layout.lanes.length = 50) (hr : layout.raw.length = 50)
    (hraw : ∀ c ∈ layout.raw, c.vars = layout.packs.log + 4)
    (hlanes : (layout.packs.log + 2) * 2 ^ (layout.packs.log + 3) < 2 ^ layout.gateVars) (γ : E) :
    (gateP S layout γ).natDegree < 2 ^ (max layout.gateVars (layout.records.vars + 1) + 2) := by
  have hd := hfits.digits
  set M := max layout.gateVars (layout.records.vars + 1)
  have hop (x : ℕ) (hx : x < 4) : ∀ c ∈ layout.operands.getD x [], c.vars ≤ M + 1 := fun c hc ↦
    hd c (mem_columnsAtT.mpr (.inl (List.mem_flatten.mpr ⟨_, getD_mem_of_lt _ (by omega), hc⟩)))
  have hGM : 2 ^ layout.gateVars ≤ 2 ^ M := Nat.pow_le_pow_right two_pos (le_max_left _ _)
  have hM : 2 ^ (M + 2) = 2 * 2 ^ (M + 1) := by rw [pow_succ, mul_comm]
  have hM1 : 2 ^ (M + 1) = 2 * 2 ^ M := by rw [pow_succ, mul_comm]
  refine (natDegree_add_le _ _).trans_lt (max_lt (Nat.lt_of_le_sub_one (by positivity)
    (natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_)) ?_)
  · have hk : k < 59 := mem_range.mp hk
    refine (natDegree_mul_le.trans (Nat.add_le_add_right (natDegree_C_mul_le _ _) _)).trans ?_
    rw [natDegree_divByMonic _ (divisorP_monic layout k), natDegree_digitP_eq]
    by_cases h9 : k < 9
    · rw [divisorP, ite_eq_left h9, natDegree_digitP_eq, Nat.sub_self, zero_add]
      by_cases h0 : k = 0
      · subst h0
        simp only [relationP, ↓reduceIte]
        have h0 := natDegree_limbsP_lt S (hop 0 (by omega))
        have h1 := natDegree_limbsP_lt S (hop 1 (by omega))
        have h2 := natDegree_limbsP_lt S (hop 2 (by omega))
        have h3 := natDegree_limbsP_lt S (hop 3 (by omega))
        refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
          (max_le (natDegree_mul_le.trans ?_) ?_)) ?_) <;> omega
      · simp only [relationP]
        rw [ite_eq_right h0, ite_eq_left h9]
        have hmask := natDegree_columnP_lt S
          (hd _ (mem_columnsAtT.mpr (.inr (.inl (getD_mem_of_lt (l := layout.masks) (i := (k - 1) / 2) default
            (by omega))))))
        have hcol := natDegree_columnP_lt S (vars_getD_le (hop ((k - 1) / 2) (by omega)) (1 + (k - 1) % 2))
        exact natDegree_mul_le.trans (by omega)
    · rw [divisorP, ite_eq_right h9, natDegree_digitP_eq]
      simp only [relationP]
      rw [ite_eq_right (by omega), ite_eq_right h9]
      have hlane := natDegree_columnP_lt S
        (hd _ (mem_columnsAtT.mpr (.inr (.inr (.inl (getD_mem_of_lt (l := layout.lanes) (i := k - 9) default
          (by omega)))))))
      have hvalues := natDegree_valuesP_le S (c := layout.raw.getD (k - 9) default) (n := layout.packs.log + 3)
        (by rw [hraw _ (getD_mem_of_lt _ (by omega))])
      have hsum := natDegree_add_le (columnP S (layout.lanes.getD (k - 9) default))
        (valuesP S (layout.raw.getD (k - 9) default))
      have hsplit : (layout.packs.log + 3 + 1) * 2 ^ (layout.packs.log + 3) =
          (layout.packs.log + 2) * 2 ^ (layout.packs.log + 3) + 2 * 2 ^ (layout.packs.log + 3) := by ring
      have htwo := Nat.mul_le_mul_right (2 ^ (layout.packs.log + 3)) (show 2 ≤ layout.packs.log + 2 by omega)
      have hh : 2 ^ (layout.packs.log + 4) = 2 * 2 ^ (layout.packs.log + 3) := by rw [pow_succ, mul_comm]
      omega
  · have hq := natDegree_limbsP_lt S (v := M + 1) fun c hc ↦
      hd c (mem_columnsAtT.mpr (.inr (.inr (.inr (.inl hc)))))
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_digitP_eq]
    omega

/-! ## The identities of the blocks and of the shuffle -/

theorem PolyLt.mono {a b : ℕ} {f : E → E} (hf : PolyLt a f) (h : a ≤ b) : PolyLt b f :=
  let ⟨p, hp, hpf⟩ := hf
  ⟨p, hp.trans_le h, hpf⟩

theorem PolyLt.mul {a b n : ℕ} {f g : E → E} (hf : PolyLt a f) (hg : PolyLt b g) (h : a + b ≤ n + 1) :
    PolyLt n fun z ↦ f z * g z := by
  obtain ⟨p, hp, hpf⟩ := hf
  obtain ⟨q, hq, hqg⟩ := hg
  exact ⟨p * q, natDegree_mul_le.trans_lt (by omega), fun z ↦ by rw [eval_mul, hpf, hqg]⟩

theorem polyLt_digitAt (j : ℕ) : PolyLt (2 ^ j + 1) fun z ↦ digitAt z j :=
  ⟨_, Nat.lt_succ_of_le (Pi1.Ids.natDegree_digitP j), fun z ↦ (digitAt_eq_eval z j).symm⟩

theorem polyLt_polyAt (S : ℕ → ℕ → E) {c : Column} {v : ℕ} (h : c.vars ≤ v) : PolyLt (2 ^ v) (polyAt S c) :=
  ⟨_, natDegree_columnP_lt S h, eval_columnP S c⟩

theorem polyLt_limbsAt_of_le (S : ℕ → ℕ → E) {limbs : Limbs} {v : ℕ} (h : ∀ c ∈ limbs, c.vars ≤ v) :
    PolyLt (2 ^ v) (limbsAt S limbs) :=
  ⟨_, natDegree_limbsP_lt S h, eval_limbsP S limbs⟩

/-- A column read at `(w_0(t + β), …, w_(m−1)(t + β), 1)` is a polynomial in `t` of degree below `2^(m + 1)`. -/
theorem polyLt_columnAt_shift (S : ℕ → ℕ → E) (c : Column) (m : ℕ) (β : E) :
    PolyLt (2 ^ (m + 1)) fun t ↦ columnAt S c ((List.range m).map (digitAt (t + β)) ++ [1]) := by
  let pt (l : ℕ) : E[X] := if l < m then (Pi1.Ids.digitP l).comp (X + C β) else 1
  refine ⟨Pi1.Ids.mlP (fun i ↦ S c.stack (c.offset + i)) (m + 1) pt, (Pi1.Ids.natDegree_mlP_le _ _ _).trans_lt
    ((sum_le_sum fun l _ ↦ ?_).trans_lt (Pi1.Ids.sum_two_pow_lt (m + 1))),
    fun t ↦ eval_mlP_rowValue _ _
      (by rw [List.length_append, List.length_map, List.length_range, List.length_singleton]) t fun l hl ↦ ?_⟩
  · simp only [pt]
    split_ifs
    · rw [natDegree_comp, natDegree_X_add_C, mul_one]; exact Pi1.Ids.natDegree_digitP l
    · rw [natDegree_one]; exact Nat.zero_le _
  · simp only [pt]
    split_ifs with h
    · rw [eval_comp, eval_add, eval_X, eval_C, ← digitAt_eq_eval,
        List.getD_append _ _ _ _ (by rwa [List.length_map, List.length_range]), Base.getD_map_range _ _ h]
    · rw [eval_one, List.getD_append_right _ _ _ _ (by rw [List.length_map, List.length_range]; omega),
        List.length_map, List.length_range, show l - m = 0 by omega, List.getD_cons_zero]

/-- **`I_X` of a copy block** is a polynomial in `t` of degree below `2^(max G (m + 1) + 2)`. -/
theorem polyLt_blockIdentity (S : ℕ → ℕ → E) {layout : Layout} (hfits : LayoutFits layout) {X : Block}
    (hX : X ∈ layout.blocks) (α ζ γ η : E) : PolyLt (2 ^ (max layout.gateVars (layout.records.vars + 1) + 2))
      fun t ↦ blockIdentity S ⟨α, ζ, γ, t, η⟩ X := by
  have hd := hfits.digits
  set M := max layout.gateVars (layout.records.vars + 1)
  have hc (c : Column) (hc : c ∈ X.b ++ [X.sigma] ++ X.value ++ X.q) : c.vars ≤ M + 1 :=
    hd c (mem_columnsAtT.mpr (.inr (.inr (.inr (.inr (.inl ⟨X, hX, hc⟩))))))
  have hM : 2 ^ (M + 2) = 2 * 2 ^ (M + 1) := by rw [pow_succ, mul_comm]
  have hM1 : 2 ^ (M + 1) = 2 * 2 ^ M := by rw [pow_succ, mul_comm]
  have hv : 2 ^ X.vars ≤ 2 ^ M := Nat.pow_le_pow_right two_pos (hfits.blocks X hX).1
  have hb := polyLt_limbsAt_of_le S (limbs := X.b) fun c h ↦ hc c (by simp only [List.mem_append, h, true_or])
  have hsigma := polyLt_polyAt S (hc X.sigma (by simp only [List.mem_append, List.mem_singleton, true_or, or_true]))
  have hvalue := polyLt_limbsAt_of_le S (limbs := X.value) fun c h ↦
    hc c (by simp only [List.mem_append, h, true_or, or_true])
  have hq := polyLt_limbsAt_of_le S (limbs := X.q) fun c h ↦ hc c (by simp only [List.mem_append, h, or_true])
  exact ((hb.mul ((PolyLt.const (by positivity) α).add hsigma) (by omega)).add (hvalue.mono (by omega))).add
    (((polyLt_digitAt X.vars).mono (Nat.add_le_add_right hv 1)).mul hq (by omega))

/-- **`I_T`** is a polynomial in `t` of degree below `2^(max G (m + 1) + 2)`. -/
theorem polyLt_shuffleIdentity (S : ℕ → ℕ → E) {layout : Layout} (hfits : LayoutFits layout) (α ζ γ η : E) :
    PolyLt (2 ^ (max layout.gateVars (layout.records.vars + 1) + 2))
      fun t ↦ shuffleIdentity S layout ⟨α, ζ, γ, t, η⟩ := by
  have hd := hfits.digits
  set M := max layout.gateVars (layout.records.vars + 1)
  have hc (c : Column) (hc : c ∈ layout.records.b ++ [layout.records.ord] ++ layout.records.q) : c.vars ≤ M + 1 :=
    hd c (mem_columnsAtT.mpr (.inr (.inr (.inr (.inr (.inr
      (by simpa only [List.mem_append, List.mem_singleton, or_assoc] using hc)))))))
  have hM : 2 ^ (M + 2) = 2 * 2 ^ (M + 1) := by rw [pow_succ, mul_comm]
  have hM1 : 2 ^ (M + 1) = 2 * 2 ^ M := by rw [pow_succ, mul_comm]
  have hm : 2 ^ (layout.records.vars + 1) ≤ 2 ^ M := Nat.pow_le_pow_right two_pos (le_max_right _ _)
  have hm1 : 0 < 2 ^ layout.records.vars := by positivity
  let upper (t : E) := (List.range layout.records.vars).map (digitAt (t + ofK (tag (2 ^ layout.records.vars)))) ++ [1]
  have hup (c : Column) : PolyLt (2 ^ (layout.records.vars + 1)) fun t ↦ columnAt S c (upper t) :=
    polyLt_columnAt_shift S c _ _
  have hlimbs (k : ℕ) : PolyLt (2 ^ (layout.records.vars + 1)) fun t ↦
      ((layout.records.fields.getD k []).zipIdx.map fun cj ↦ yPowers.getD cj.2 0 * columnAt S cj.1 (upper t)).sum :=
    PolyLt.list_sum (by positivity) _ _ fun cj _ ↦ (hup cj.1).const_mul _
  have hfields : PolyLt (2 ^ (layout.records.vars + 1)) fun t ↦ fieldsAt S layout ⟨α, ζ, γ, t, η⟩ (upper t) :=
    (((PolyLt.const (by positivity) 1).add ((hup layout.records.lev).const_mul ζ)).add
      ((hlimbs 0).const_mul (ζ ^ 2))).add ((hlimbs 1).const_mul (ζ ^ 3))
  have hb := polyLt_limbsAt_of_le S (limbs := layout.records.b) fun c h ↦ hc c
    (by simp only [List.mem_append, h, true_or])
  have hord := polyLt_polyAt S (hc layout.records.ord
    (by simp only [List.mem_append, List.mem_singleton, true_or, or_true]))
  have hq := polyLt_limbsAt_of_le S (limbs := layout.records.q) fun c h ↦ hc c
    (by simp only [List.mem_append, h, or_true])
  have hv : 2 ^ layout.records.vars + 1 ≤ 2 ^ M + 1 := by omega
  exact ((hb.mul ((PolyLt.const (by positivity) α).add hord) (by omega)).add (hfields.mono (by omega))).add
    (((polyLt_digitAt layout.records.vars).mono hv).mul hq (by omega))

end Pi1.Proof

end
