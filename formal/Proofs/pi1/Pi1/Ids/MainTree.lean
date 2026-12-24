-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from
-- b928045d:formal/legacy/UniKeccakSound/UniKeccakSound/IdsMain/Main.lean (`cvec_of_wPK`, `tree_of_treePK`, `root_of_rootPK`,
-- `fp_finKK`) and b928045d:formal/legacy/UniSound/UniSound/Ids/Leaf.lean (`mixP_eval_pointE`, `active_of_leaf`,
-- `padding_of_leaf`, `leaf_form`), on `Pi1.Ids.polys` (`crates/leanvm/univariate/src/verifier.rs`, steps 5 and 6).
module

public import Pi1.Ids.C1Read

@[expose] public section

/-!
# The identities as polynomials: the constraint vectors, the tree, the root, the restriction, the padded leaf

* **`cvecOf`**: row `x`'s constraint vector `M_i(ω_x) W_i(ω_x)` (`[1]` out of range); **`cvec_of_wP`**: where the
  constraint identity (`wP`, times `Z_bad ≠ 0`) is zero, `Σ_i γ^i M_i W_i` vanishes on `V_{r_W}`.
* **`tree_of_treeP`**, **`root_of_rootP`**: the tree identity on positions and `T(1) fp(init) = fp(fin)` for the heap
  values at the points `T_i = (C2's heap)(ω_i)`.
* **`mixP_eval_pointE`**: at `ω_k` a block's mixed point is the digits of `ω_{pos + k}`.
* **`active_of_leaf`**, **`padding_of_leaf`**: the padded leaf `w_r A + Z² (R + 1) = 0` as polynomials gives, where
  `w_r` and `Z` vanish, `A = 0` (`w_r' = 1`), and where only `w_r` does, `R = 1`.
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound Spec Spec.Pi1 Spec.KeccakVm Pi1.Stack Pi1.Sound.Code Finset Polynomial

/-! ## The constraint vectors -/

open Classical in
/-- **The constraint vectors** (`BusModelG.cvec`): row `x`'s `M_i(ω_x) W_i(ω_x)`; a `1` out of range. -/
noncomputable def cvecOf (D : Dep) (s : St4) (c : Stk) (x : ℕ) : List E :=
  if CountsFit D.shape s.2 then
    (constraintsP D.shape c (publicWords s.1)).map fun mw ↦ (mw.1 * mw.2).eval (pointE x)
  else [1]

/-- **The constraint vectors' length bound**: three a table (`JUMP`'s two, the counters'), one a column (the `SHA3`
lanes' copies), three public lines. -/
def ncvOf : ℕ := (tables.map fun tab ↦ 3 + tab.columns.length).sum + 3

theorem length_tableConstraintsP (S : Shape) (c : Stk) (tab : Table) :
    (tableConstraintsP S c tab).length ≤ 3 + tab.columns.length := by
  unfold tableConstraintsP
  simp only [List.length_append, List.length_singleton]
  have h1 : (if tab.opcode = opJump then [((liftP (S.heights.getD tab.opcode 0) S.constraintVars),
      c1P S c (.table tab.opcode (colIndex tab.columns "b")) + c1P S c (.table tab.opcode
        (colIndex tab.columns "v_cond")) * c1P S c (.table tab.opcode (colIndex tab.columns "w"))),
      (liftP (S.heights.getD tab.opcode 0) S.constraintVars, c1P S c (.table tab.opcode
        (colIndex tab.columns "v_cond")) * (c1P S c (.table tab.opcode (colIndex tab.columns "b")) + 1))]
      else []).length ≤ 2 := by split_ifs <;> simp
  have h2 : ∀ (l : List (Polynomial E × Polynomial E)), (if tab.opcode = opSha3 then l else []).length ≤
      l.length := fun l ↦ by split_ifs <;> simp
  refine le_trans (Nat.add_le_add (Nat.add_le_add h1 le_rfl) (h2 _)) ?_
  have h3 := List.length_filterMap_le (fun nc : String × ℕ ↦ (keccakSlot nc.1).map fun slot ↦
    (liftP (S.heights.getD tab.opcode 0) S.constraintVars, c1P S c (.table tab.opcode nc.2) + slotP S c slot +
      C (eK (keccakSlotOffset nc.1)))) tab.columns.zipIdx
  rw [List.length_zipIdx] at h3
  omega

theorem length_constraintsP (S : Shape) (c : Stk) (pw : List E) : (constraintsP S c pw).length ≤ ncvOf := by
  unfold constraintsP ncvOf linesP linesOf
  simp only [List.length_append, List.length_flatMap, List.length_map, List.length_zipIdx, List.length_cons,
    List.length_nil]
  refine Nat.add_le_add (List.sum_le_sum fun tab _ ↦ ?_) le_rfl
  exact length_tableConstraintsP S c tab

/-- `Σ_{(a, i)} ρ^(k + i) g(a)` over `l.zipIdx k`. -/
theorem eval_zipIdx_sum (g : Polynomial E × Polynomial E → Polynomial E) (θ ρ : E) :
    ∀ (l : List (Polynomial E × Polynomial E)) (k : ℕ),
      (((l.zipIdx k).map fun mw ↦ C (ρ ^ mw.2) * g mw.1).sum).eval θ =
        ρ ^ k * powComb (l.map fun a ↦ (g a).eval θ) ρ
  | [], _ => by simp [powComb]
  | a :: l, k => by
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, Polynomial.eval_add, eval_zipIdx_sum g θ ρ l (k + 1),
      List.map_cons, powComb_cons, Polynomial.eval_mul, eval_C]
    ring

/-- **The constraint vectors from the constraint identity**: where `wP` is zero and `Z_bad ≠ 0`, `Σ_i γ^i M_i W_i`
vanishes at every `ω_x`, `x < 2^{r_W}`. -/
theorem cvec_of_wP (D : Dep) (hs : D.shape ∈ Security.Pi1.shapes) (c1 c2 : Stk) (s : St4) (γ : E) (fd : Done)
    (hfit : CountsFit D.shape s.2) (hW : wP D.shape c1 c2 (publicWords s.1) γ (zb D fd) = 0) :
    ∀ x < 2 ^ D.shape.constraintVars, powComb (cvecOf D s c1 x) γ = 0 := by
  intro x hx
  unfold wP at hW
  have hin := (mul_eq_zero.mp hW).resolve_left (zb_ne_zero D hs fd)
  have hx32 : x < 2 ^ 32 :=
    lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by have := (smallShape_of hs).2.2.2.1; omega))
  have he := congrArg (Polynomial.eval (pointE x)) hin
  rw [Polynomial.eval_add, Polynomial.eval_mul,
    eval_digitP_pointE_low (by have := (smallShape_of hs).2.2.2.1; omega) hx, mul_zero, add_zero, eval_zero] at he
  have e2 := eval_zipIdx_sum (fun a ↦ a.1 * a.2) (pointE x) γ (constraintsP D.shape c1 (publicWords s.1)) 0
  simp only [pow_zero, one_mul] at e2
  unfold cvecOf
  simp only [hfit, ↓reduceIte]
  calc _ = _ := e2.symm
    _ = 0 := by simpa [mul_assoc] using he

/-! ## The tree and the root -/

/-- The heap's values at the points (`C2`'s `T`). -/
noncomputable def heapT (S : Shape) (c2 : Stk) (i : ℕ) : E := (c2P S c2 .heap digitP).eval (pointE i)

theorem c2P_eval_congr (S : Shape) (c2 : Stk) (col : Column) (P P' : ℕ → Polynomial E) (x y : E)
    (h : ∀ l, (P l).eval x = (P' l).eval y) : (c2P S c2 col P).eval x = (c2P S c2 col P').eval y :=
  colPoly_eval_congr _ _ _ P P' x y h

theorem omega_cantorN_eq {n : ℕ} (hn : n ≤ 32) {i : ℕ} (hi : i < 2 ^ n) :
    Heap.omega (cantorN n hn) i = pointE i := (pointE_eq_omega hn hi).symm

/-- **The tree from its identity.** -/
theorem tree_of_treeP (S : Shape) (c2 : Stk) (hh1 : 1 ≤ S.heap.h) (hh : S.heap.h ≤ 32)
    (ht : treeP S c2 = 0) : Heap.TreeHolds S.heap.h (heapT S c2) := by
  have hq : ∀ x : E, QuotientSecurity.sq x * ((c2P S c2 .heap digitP).eval (QuotientSecurity.sq x) +
      (c2P S c2 .heap digitP).eval x * (c2P S c2 .heap digitP).eval (x + 1)) +
      QuotientSecurity.sq^[S.heap.h] x * (c2P S c2 (.treeQuotient 0) digitP +
        digitP S.heap.h * c2P S c2 (.treeQuotient 1) digitP).eval x = 0 := by
    intro x
    have := congrArg (Polynomial.eval x) ht
    unfold treeP at this
    simp only [Polynomial.eval_add, Polynomial.eval_mul, eval_zero] at this
    rw [c2P_eval_congr _ _ _ (fun l ↦ digitP (l + 1)) digitP x (QuotientSecurity.sq x)
        (fun l ↦ (digitP_eval_sq l x).symm),
      c2P_eval_congr _ _ _ (fun l ↦ if l = 0 then digitP 0 + 1 else digitP l) digitP x (x + 1)
        (fun l ↦ (digitP_eval_add_one l x).symm)] at this
    simp only [eval_digitP, sqE_eq_sq, Function.iterate_one] at this
    simp only [Polynomial.eval_add, Polynomial.eval_mul, eval_digitP, sqE_eq_sq]
    linear_combination this
  have h1 := Heap.treeHolds_omega (cantorN S.heap.h hh) hh1
    (T := fun x ↦ (c2P S c2 .heap digitP).eval x)
    (Heap.tree_of_quotient (cantorN S.heap.h hh) (T := fun x ↦ (c2P S c2 .heap digitP).eval x)
      (Q := fun x ↦ (c2P S c2 (.treeQuotient 0) digitP +
        digitP S.heap.h * c2P S c2 (.treeQuotient 1) digitP).eval x)
      (fun x _ ↦ hq x))
  intro i hi2 hi
  have hj1 : i >>> 1 < 2 ^ S.heap.h := shiftRight_lt_of hi
  have hj2 : i ^^^ 1 < 2 ^ S.heap.h := Nat.xor_lt_two_pow hi (Nat.one_lt_two_pow (by omega))
  have := h1 i hi2 hi
  simp only at this
  unfold heapT
  rwa [omega_cantorN_eq hh hj1, omega_cantorN_eq hh hi, omega_cantorN_eq hh hj2] at this

/-- **The root from its identity**: `T(1) · init = fin`. -/
theorem root_of_rootP (S : Shape) (c2 : Stk) (weights : List E) (β : E)
    (hr : rootP S c2 weights β = 0) : heapT S c2 1 * rootInit weights β = rootFin S weights β := by
  have he := congrArg (Polynomial.eval 0) hr
  unfold rootP at he
  rw [Polynomial.eval_add, Polynomial.eval_mul, eval_C, eval_C, eval_zero,
    c2P_eval_congr _ _ _ (fun l ↦ if l = 0 then (1 : Polynomial E) else 0) digitP 0 1
      (fun l ↦ (digitP_eval_one l).symm)] at he
  unfold heapT
  rw [pointE_one, mul_comm]
  exact CharTwo.add_eq_zero.mp he

theorem ofK_g : ofK g = Spec.Pi1.gen := rfl

theorem ofK_g_pow (n : ℕ) : ofK (g ^ n) = Spec.Pi1.gpow n := by
  show algebraMap K E (g ^ n) = _
  rw [map_pow]
  exact congrArg (· ^ n) ofK_g

theorem sepStateK_eq : sepStateK = 1 := by
  unfold sepStateK Lv42.Arithmetization.channelSep
  split_ifs with h
  · exact pow_zero _
  all_goals exact absurd (Or.inr rfl) h

theorem fp_initK (ch : List E) :
    Heap.fp (fun i ↦ (expandCh ch).getD i.val 0) ((expandCh ch).getD 4 0) initK =
      rootInit (weightsOf (ch.getD 0 0)) (ch.getD 1 0) := by
  rw [fp_expand]
  simp [Fin.sum_univ_succ, initK, rootInit, sepStateK_eq, sepState]
  ring

theorem fp_finK (S : Shape) (ch : List E) :
    Heap.fp (fun i ↦ (expandCh ch).getD i.val 0) ((expandCh ch).getD 4 0) (finK S) =
      rootFin S (weightsOf (ch.getD 0 0)) (ch.getD 1 0) := by
  rw [fp_expand]
  simp [Fin.sum_univ_succ, finK, rootFin, sepStateK_eq, sepState, ofK_g_pow]
  ring

/-! ## The restriction -/

theorem shiftRight_xor (a b l : ℕ) : (a ^^^ b) >>> l = (a >>> l) ^^^ (b >>> l) :=
  Nat.eq_of_testBit_eq fun j ↦ by simp [Nat.testBit_shiftRight, Nat.testBit_xor]

/-- **The restriction at `ω_k`**: an aligned block's mixed point is the digits of `ω_{pos + k}`. -/
theorem mixP_eval_pointE (b : Block) {k : ℕ} (hal : 2 ^ b.r ∣ b.position) (hk : k < 2 ^ b.r)
    (hpk : b.position + k < 2 ^ 32) (l : ℕ) :
    (mixP b l).eval (pointE k) = (digitP l).eval (pointE (b.position + k)) := by
  have hk32 : k < 2 ^ 32 := by omega
  have hp32 : b.position < 2 ^ 32 := by omega
  rw [eval_digitP_pointE l hpk, Heap.add_eq_xor_of_dvd hal hk, shiftRight_xor,
    pointE_xor (shiftRight_lt_of hp32) (shiftRight_lt_of hk32)]
  unfold mixP
  split_ifs with hl
  · rw [Polynomial.eval_add, eval_C, eval_digitP_pointE l hk32, add_comm]
  · rw [eval_C, show k >>> l = 0 by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt (lt_of_lt_of_le hk (Nat.pow_le_pow_right (by norm_num) (by omega))),
      pointE_zero, add_zero]

/-- A block's restriction at `ω_k` is the heap at `pos + k`. -/
theorem restriction_eval (S : Shape) (c2 : Stk) (b : Block) {k : ℕ} (hal : 2 ^ b.r ∣ b.position)
    (hk : k < 2 ^ b.r) (hpk : b.position + k < 2 ^ 32) :
    (c2P S c2 .heap (mixP b)).eval (pointE k) = heapT S c2 (b.position + k) :=
  c2P_eval_congr _ _ _ _ _ _ _ fun l ↦ mixP_eval_pointE b hal hk hpk l

/-! ## The padded leaf -/

theorem derivative_sq_eq_zero (Z : Polynomial E) : derivative (Z ^ 2) = 0 := by
  rw [derivative_pow]
  have : (C ((2 : ℕ) : E)) = 0 := by
    rw [show ((2 : ℕ) : E) = 2 by norm_num, CharTwo.two_eq_zero, C_0]
  rw [this, zero_mul, zero_mul]

/-- **Where `w_r` and `Z` vanish, `A` does** (`w_r A + Z² (R + 1) = 0`, `w_r' = 1`). -/
theorem active_of_leaf (A R Z wr : Polynomial E) (θ : E) (h0 : wr * A + Z ^ 2 * (R + 1) = 0)
    (hw : wr.eval θ = 0) (hw' : (derivative wr).eval θ = 1) (hZ : Z.eval θ = 0) : A.eval θ = 0 := by
  have hd := congrArg (fun p ↦ (derivative p).eval θ) h0
  simp only [derivative_add, derivative_mul, derivative_sq_eq_zero, derivative_zero, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_pow, hw, hw', hZ, eval_zero, zero_mul, add_zero, one_mul,
    zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hd
  exact hd

/-- **Where only `w_r` vanishes, `R = 1`.** -/
theorem padding_of_leaf (A R Z wr : Polynomial E) (θ : E) (h0 : wr * A + Z ^ 2 * (R + 1) = 0)
    (hw : wr.eval θ = 0) (hZ : Z.eval θ ≠ 0) : R.eval θ = 1 := by
  have he := congrArg (Polynomial.eval θ) h0
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, hw, eval_one, zero_mul,
    zero_add, eval_zero] at he
  exact CharTwo.add_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hZ))

/-- A table's leaf identity in the form `w_r A + Z² (R + 1)`. -/
theorem leaf_form (R P P' Q Z wr : Polynomial E) :
    R * (P * wr + Z ^ 2) + Q * (wr * Z) + (P' * wr + Z ^ 2) =
      wr * (R * P + Q * Z + P') + Z ^ 2 * (R + 1) := by
  ring

/-- A pair block's leaf identity at a point where `w_r` vanishes: `R · M = M'`. -/
theorem pair_of_leaf (R M Q wr M' : Polynomial E) (θ : E) (h0 : R * M + Q * wr + M' = 0) (hw : wr.eval θ = 0) :
    R.eval θ * M.eval θ = M'.eval θ := by
  have he := congrArg (Polynomial.eval θ) h0
  simp only [Polynomial.eval_add, Polynomial.eval_mul, hw, mul_zero, add_zero, eval_zero] at he
  exact CharTwo.add_eq_zero.mp he

end Pi1.Ids

end

/-- info: 'Pi1.Ids.cvec_of_wP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.cvec_of_wP

/-- info: 'Pi1.Ids.tree_of_treeP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.tree_of_treeP
