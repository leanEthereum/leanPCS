-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from
-- b928045d:formal/legacy/UniSound/UniSound/Ids/Leaves.lean (`formP_eval`, `tupleP_eval`, `pullP_eval`, `pushP_eval`) and
-- b928045d:formal/legacy/UniKeccakSound/UniKeccakSound/IdsEval/Eval.lean (`active_evalK`), on `Pi1.Ids.blockP`
-- (`crates/leanvm/univariate/src/verifier.rs`, the leaf identities; `domain.rs`, `active_vanishing_from_bits`).
module

public import Pi1.Ids.MainTree

@[expose] public section

/-!
# The leaves' factors at the points

* **`zActP_eval_eq_zero_iff`**: at `ω_k`, `k < 2^r`, the active rows' vanishing polynomial of a count `n ≤ 2^r` (its
  bits as the verifier reads them) is zero exactly at the count's active rows (`rowActive n r k`).
* **`pullP_eval`**, **`pushP_eval`**: a table's pull and push products at a point where its columns are a row of `K`
  are the fingerprints' products of the instance's flushes of that side at the row (`rowTuplesK`), by
  `KeccakVmProofs.Tables.flushes_eq`.
* **`memPullP_eval`**: the memory's pull fingerprint at `ω_x` is the fingerprint of its tuple.
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound Spec Spec.Pi1 Spec.KeccakVm Pi1.Stack Pi1.Sound.Code Finset Polynomial
open Lv42.Protocol (Side)

/-! ## The count's bits -/

theorem eK_one : eK 1 = 1 := rfl

theorem eK_zero' : eK 0 = 0 := rfl

/-- **A bit of a count, as the verifier reads it.** -/
theorem eBits_one (x : E) {b : ℕ} (hb : b < 64) : eBits x b 1 = if x.c0.lane.toNat.testBit b then 1 else 0 := by
  have h := eBits_lane x b 1 hb (by norm_num)
  have e : eBits x b 1 = eK (eBits x b 1).c0.lane := rfl
  rw [e]
  have ht : x.c0.lane.toNat.testBit b = decide (x.c0.lane.toNat / 2 ^ b % 2 = 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
  rw [ht, pow_one] at *
  rcases Nat.mod_two_eq_zero_or_one (x.c0.lane.toNat / 2 ^ b) with h0 | h1
  · have : (eBits x b 1).c0.lane = 0 := UInt64.toNat_inj.mp (by rw [h]; simp [h0])
    rw [this, h0]; rfl
  · have : (eBits x b 1).c0.lane = 1 := UInt64.toNat_inj.mp (by rw [h]; simp [h1])
    rw [this, h1]; rfl

/-- The counts as integers. -/
def countsNatOf (ints : List E) : List ℕ := ints.map fun x ↦ x.c0.lane.toNat

theorem toNat_eK (n : ℕ) (hn : n < 2 ^ 32) : (eK n.toUInt64).c0.lane.toNat = n := by
  show (n.toUInt64).toNat = n
  rw [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

/-- **The count's bits** at a statement whose counts fit: table `t`'s bit `b ≤ r` is bit `b` of its count. -/
theorem countBits_getD (S : Shape) (hS : S.heights.length = 6) (ints : List E) (hfit : CountsFit S ints)
    {t : ℕ} (ht : t < 6) {b : ℕ} (hb : b ≤ S.heights.getD t 0) (hb64 : b < 64) :
    ((countBitsE S.heights ints).getD t []).getD b 0 =
      if ((countsNatOf ints).getD t 0).testBit b then 1 else 0 := by
  obtain ⟨hlen, -⟩ := hfit
  have htl : t < ints.length := by rw [hlen, hS]; exact ht
  have hzip : (S.heights.zip ints)[t]? = some (S.heights.getD t 0, ints.getD t 0) := by
    rw [List.getElem?_zip_eq_some]
    refine ⟨?_, ?_⟩
    · rw [List.getElem?_eq_getElem (by omega), List.getD_eq_getElem _ _ (by omega)]
    · rw [List.getElem?_eq_getElem htl, List.getD_eq_getElem _ _ htl]
  have hinner : (countBitsE S.heights ints).getD t [] =
      (List.range (S.heights.getD t 0 + 1)).map fun b ↦ eBits (ints.getD t 0) b 1 := by
    unfold countBitsE
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hzip]
    rfl
  rw [hinner, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  simp only [Option.map_some, Option.getD_some]
  rw [eBits_one _ hb64]
  have e : (countsNatOf ints).getD t 0 = (ints.getD t 0).c0.lane.toNat := by
    unfold countsNatOf
    rw [List.getD_eq_getElem _ _ (by simpa using htl), List.getElem_map, List.getD_eq_getElem _ _ htl]
  rw [e]

/-! ## The active rows' vanishing polynomial -/

theorem foldl_mul_range' {R : Type} [CommMonoid R] (f : ℕ → R) : ∀ (n : ℕ) (c : R),
    (List.range n).foldl (fun p b ↦ p * f b) c = c * ∏ b ∈ range n, f b
  | 0, c => by simp
  | n + 1, c => by
    rw [List.range_succ, List.foldl_append, foldl_mul_range' f n c, prod_range_succ]
    simp [mul_assoc]

theorem pointE_eq_zero_iff {i : ℕ} (hi : i < 2 ^ 32) : pointE i = 0 ↔ i = 0 := by
  constructor
  · intro h
    by_contra h0
    rw [pointE_eq_omega le_rfl hi] at h
    exact Heap.omega_ne_zero _ (Nat.pos_of_ne_zero h0) hi h
  · rintro rfl; exact pointE_zero

theorem pointE_add_eq_zero_iff {a m : ℕ} (ha : a < 2 ^ 32) (hm : m < 2 ^ 32) :
    pointE a + pointE m = 0 ↔ a = m := by
  rw [← pointE_xor ha hm, pointE_eq_zero_iff (Nat.xor_lt_two_pow ha hm)]
  constructor
  · intro h
    exact Nat.eq_of_testBit_eq fun j ↦ by
      have := congrArg (·.testBit j) h
      simp only [Nat.testBit_xor, Nat.zero_testBit] at this
      revert this; cases a.testBit j <;> cases m.testBit j <;> simp
  · rintro rfl; exact Nat.xor_self _

/-- **The active rows' vanishing polynomial at `ω_k`** vanishes exactly at the count's active rows. -/
theorem zActP_eval_eq_zero_iff (r n k : ℕ) (hr : r ≤ 31) (hn : n ≤ 2 ^ r) (hk : k < 2 ^ r) (bits : List E)
    (hbits : ∀ b ≤ r, bits.getD b 0 = if n.testBit b then 1 else 0) :
    (zActP bits r).eval (pointE k) = 0 ↔ rowActive n r k = true := by
  have hk32 : k < 2 ^ 32 := lt_of_lt_of_le hk (Nat.pow_le_pow_right (by norm_num) (by omega))
  unfold zActP
  rw [foldl_mul_range' (fun b ↦ 1 + C (bits.getD b 0) * (digitP b + C (cosetOffset r b + 1))),
    Polynomial.eval_mul, Polynomial.eval_prod]
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C]
  rw [eval_digitP_pointE_low (by omega) hk, zero_add, mul_one, hbits r le_rfl]
  rw [show rowActive n r k = true ↔ (n = 2 ^ r ∨ ∃ b, b < r ∧ n.testBit b = true ∧ k >>> b = 2 ^ (r - b) - 2) by
    simp [rowActive]]
  by_cases hfull : n = 2 ^ r
  · subst hfull
    simp [Nat.testBit_two_pow_self, CharTwo.add_self_eq_zero]
  · have hlt : n < 2 ^ r := lt_of_le_of_ne hn hfull
    rw [Nat.testBit_eq_false_of_lt hlt]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero, one_mul, hfull, false_or]
    have key : ∀ a c : E, (1 : E) + (a + (c + 1)) = a + c := by
      intro a c
      have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
      linear_combination h2
    rw [Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨b, hb, h0⟩
      rw [Finset.mem_range] at hb
      rw [hbits b hb.le] at h0
      split_ifs at h0 with hbit
      · refine ⟨b, hb, hbit, ?_⟩
        have hm : 2 ^ (r - b) - 2 < 2 ^ 32 :=
          lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by norm_num) (by omega))
        rw [eval_digitP_pointE b hk32, one_mul, cosetOffset, key, pointE_add_eq_zero_iff (shiftRight_lt_of hk32) hm]
          at h0
        exact h0
      · simp at h0
    · rintro ⟨b, hb, hbit, he⟩
      refine ⟨b, Finset.mem_range.mpr hb, ?_⟩
      have hm : 2 ^ (r - b) - 2 < 2 ^ 32 :=
        lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by norm_num) (by omega))
      rw [hbits b hb.le]
      simp only [hbit, ↓reduceIte]
      rw [eval_digitP_pointE b hk32, one_mul, cosetOffset, key, pointE_add_eq_zero_iff (shiftRight_lt_of hk32) hm]
      exact he

/-! ## A table's products at a row -/

/-- Every form of the six tables has monomials of at most two columns, every tuple at most sixteen forms, and each
table as many pulls as pushes. -/
def TablesShort : Prop :=
  ∀ j : Fin 6, (KeccakVmProofs.Tables.specTable j).flushes.pull.length =
      (KeccakVmProofs.Tables.specTable j).flushes.push.length ∧
    ∀ tup ∈ (KeccakVmProofs.Tables.specTable j).flushes.push ++ (KeccakVmProofs.Tables.specTable j).flushes.pull,
      tup.length ≤ 16 ∧ ∀ f ∈ tup, ∀ mc ∈ f.terms, mc.1.length ≤ 2

set_option maxRecDepth 100000 in
theorem tablesShort : TablesShort := by
  unfold TablesShort; decide +kernel

theorem foldl_add_eq {α : Type} (h : α → E) : ∀ (l : List α) (z : E),
    l.foldl (fun acc a ↦ acc + h a) z = z + (l.map h).sum
  | [], z => by simp
  | a :: l, z => by rw [List.foldl_cons, foldl_add_eq h l, List.map_cons, List.sum_cons]; ring

/-- **A form of monomials of at most two columns**, at a point where the columns are a row's values, is the form's
value on the row. -/
theorem formP_eval (f : Form) (cols : ℕ → Polynomial E) (row : List E) (θ : E)
    (hcol : ∀ i, (cols i).eval θ = row.getD i 0) (h2 : ∀ mc ∈ f.terms, mc.1.length ≤ 2) :
    (formP f cols).eval θ = f.evaluate row := by
  unfold formP Form.evaluate
  rw [eval_listSum, List.map_map]
  have e := foldl_add_eq (fun mc : List ℕ × E ↦ mc.1.foldl (fun x i ↦ x * row.getD i 0) mc.2) f.terms 0
  simp only [zero_add] at e
  refine Eq.trans ?_ e.symm
  refine congrArg List.sum (List.map_congr_left fun mc hmc ↦ ?_)
  obtain ⟨m, c⟩ := mc
  have hm := h2 _ hmc
  simp only at hm
  rcases m with _ | ⟨i, _ | ⟨j, _ | ⟨k, m⟩⟩⟩
  · simp
  · simp [hcol]
  · simp [hcol, mul_assoc]
  · simp at hm

theorem zip_sum_eq {β : Type} [Inhabited β] (g : β → E) (hg : g default = 0) :
    ∀ (l : List β) (ws : List E), l.length ≤ ws.length →
      ((l.zip ws).map fun fw ↦ fw.2 * g fw.1).sum = ∑ s ∈ range ws.length, ws.getD s 0 * g (l.getD s default)
  | [], ws, _ => by
    simp only [List.zip_nil_left, List.map_nil, List.sum_nil]
    exact (Finset.sum_eq_zero fun s _ ↦ by simp [hg]).symm
  | a :: l, w :: ws, h => by
    rw [List.zip_cons_cons, List.map_cons, List.sum_cons, zip_sum_eq g hg l ws (by simp at h; omega),
      List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring
  | _ :: _, [], h => by simp at h

/-- **A tuple of forms at a row**: `Σ_s w_s τ_s` with `τ_s` the forms' values. -/
theorem tupleP_eval (tup : List Form) (c : E) (cols : ℕ → Polynomial E) (row : List E) (θ : E)
    (hcol : ∀ i, (cols i).eval θ = row.getD i 0) (hlen : tup.length ≤ 16)
    (h2 : ∀ f ∈ tup, ∀ mc ∈ f.terms, mc.1.length ≤ 2) :
    (tupleP tup (weightsOf c) cols).eval θ =
      ∑ s : Fin 16, (weightsOf c).getD s.val 0 * (tup.getD s.val default).evaluate row := by
  unfold tupleP
  rw [eval_listSum, List.map_map]
  have hw : (weightsOf c).length = 16 := length_weights c
  have e : ∀ fw ∈ tup.zip (weightsOf c), (Polynomial.eval θ ∘ fun fw ↦ C fw.2 * formP fw.1 cols) fw =
      fw.2 * fw.1.evaluate row := by
    intro fw hfw
    simp only [Function.comp_apply, Polynomial.eval_mul, eval_C]
    rw [formP_eval _ cols row θ hcol (h2 _ (List.of_mem_zip hfw).1)]
  rw [List.map_congr_left e, zip_sum_eq (fun f : Form ↦ f.evaluate row) rfl tup
    (weightsOf c) (by rw [hw]; exact hlen), hw, ← Fin.sum_univ_eq_sum_range]

theorem fp_vec (ch : List E) (t : Vector K 16) :
    Heap.fp (fun i ↦ (expandCh ch).getD i.val 0) ((expandCh ch).getD 4 0) t =
      ch.getD 1 0 + ∑ s : Fin 16, (weightsOf (ch.getD 0 0)).getD s.val 0 * (t.map ofK)[s] := by
  rw [fp_expand]
  simp [Vector.getElem_map]

/-- **The fingerprints' product of a table side at a row** is the product over its forms. -/
theorem fpProd_rowTuples (j : Fin 6) (side : Side) (R : ℕ → K) (ch : List E) :
    Heap.fpProd (Heap.fp (fun i ↦ (expandCh ch).getD i.val 0) ((expandCh ch).getD 4 0)) (rowTuplesK j side R) =
      ((KeccakVmProofs.Tables.sideForms j side).map fun tup ↦ ch.getD 1 0 + ∑ s : Fin 16,
        (weightsOf (ch.getD 0 0)).getD s.val 0 *
          (tup.getD s.val default).evaluate (KeccakVmProofs.Tables.rowE (KeccakVmProofs.Tables.specTable j).width R)).prod := by
  have hf := KeccakVmProofs.Tables.flushes_eq j side R
  have e1 : (rowTuplesK j side R).map (fun t ↦ t.map ofK) =
      (KeccakVmProofs.Tables.sideForms j side).map fun tup ↦ Vector.ofFn fun s : Fin 16 ↦
        (tup.getD s default).evaluate (KeccakVmProofs.Tables.rowE (KeccakVmProofs.Tables.specTable j).width R) := by
    rw [hf, rowTuplesK, List.map_map]
    refine List.map_congr_left fun f _ ↦ ?_
    simp only [Function.comp_apply, Vector.map_map]
    rfl
  unfold Heap.fpProd
  rw [List.map_congr_left fun t _ ↦ fp_vec ch t]
  have e2 := congrArg (List.map fun u : Vector E 16 ↦ ch.getD 1 0 + ∑ s : Fin 16,
    (weightsOf (ch.getD 0 0)).getD s.val 0 * u[s]) e1
  rw [List.map_map, List.map_map] at e2
  rw [show (rowTuplesK j side R).map (fun t ↦ ch.getD 1 0 + ∑ s : Fin 16, (weightsOf (ch.getD 0 0)).getD s.val 0 *
      (t.map ofK)[s]) = _ from e2]
  refine congrArg List.prod (List.map_congr_left fun tup _ ↦ ?_)
  simp [Vector.getElem_ofFn]

/-- A side's forms of table `j`. -/
theorem sideForms_push (j : ℕ) : KeccakVmProofs.Tables.sideForms j .push = (tables.getD j default).flushes.push := by
  simp [KeccakVmProofs.Tables.sideForms, KeccakVmProofs.Tables.specTable]

theorem sideForms_pull (j : ℕ) : KeccakVmProofs.Tables.sideForms j .pull = (tables.getD j default).flushes.pull := by
  simp [KeccakVmProofs.Tables.sideForms, KeccakVmProofs.Tables.specTable]

theorem map_zip_fst' {α β γ : Type} (l₁ : List α) (l₂ : List β) (h : l₁.length ≤ l₂.length) (g : α → γ) :
    (l₁.zip l₂).map (fun p ↦ g p.1) = l₁.map g := by
  rw [show (fun p : α × β ↦ g p.1) = g ∘ Prod.fst from rfl, ← List.map_map, List.map_fst_zip h]

theorem map_zip_snd' {α β γ : Type} (l₁ : List α) (l₂ : List β) (h : l₂.length ≤ l₁.length) (g : β → γ) :
    (l₁.zip l₂).map (fun p ↦ g p.2) = l₂.map g := by
  rw [show (fun p : α × β ↦ g p.2) = g ∘ Prod.snd from rfl, ← List.map_map, List.map_snd_zip h]

/-- **A table's pull product at a row** is the fingerprints' product of the instance's pull flushes at the row. -/
theorem pullP_eval (j : Fin 6) (R : ℕ → K) (cols : ℕ → Polynomial E) (θ : E) (ch : List E)
    (hcol : ∀ i, (cols i).eval θ =
      (KeccakVmProofs.Tables.rowE (KeccakVmProofs.Tables.specTable j).width R).getD i 0) :
    (pullP (tables.getD j default) (weightsOf (ch.getD 0 0)) (ch.getD 1 0) cols).eval θ =
      Heap.fpProd (Heap.fp (fun i ↦ (expandCh ch).getD i.val 0) ((expandCh ch).getD 4 0))
        (rowTuplesK j .pull R) := by
  obtain ⟨hlen, htup⟩ := tablesShort j
  change (tables.getD (j : ℕ) default).flushes.pull.length = (tables.getD (j : ℕ) default).flushes.push.length
    at hlen
  change ∀ tup ∈ (tables.getD (j : ℕ) default).flushes.push ++ (tables.getD (j : ℕ) default).flushes.pull,
    tup.length ≤ 16 ∧ ∀ f ∈ tup, ∀ mc ∈ f.terms, mc.1.length ≤ 2 at htup
  rw [fpProd_rowTuples, sideForms_pull]
  unfold pullP
  rw [eval_list_prod, List.map_map]
  have hz := map_zip_fst' _ _ (le_of_eq hlen) (fun tup ↦ (C (ch.getD 1 0) + tupleP tup (weightsOf (ch.getD 0 0)) cols).eval θ)
  rw [show (Polynomial.eval θ ∘ fun fl : List Form × List Form ↦ C (ch.getD 1 0) +
    tupleP fl.1 (weightsOf (ch.getD 0 0)) cols) = fun p ↦ (C (ch.getD 1 0) +
      tupleP p.1 (weightsOf (ch.getD 0 0)) cols).eval θ from rfl]
  rw [hz]
  refine congrArg List.prod (List.map_congr_left fun tup htp ↦ ?_)
  have ht := htup tup (List.mem_append_right _ htp)
  rw [Polynomial.eval_add, eval_C, tupleP_eval tup _ cols _ θ hcol ht.1 ht.2]

/-- **A table's push product at a row.** -/
theorem pushP_eval (j : Fin 6) (R : ℕ → K) (cols : ℕ → Polynomial E) (θ : E) (ch : List E)
    (hcol : ∀ i, (cols i).eval θ =
      (KeccakVmProofs.Tables.rowE (KeccakVmProofs.Tables.specTable j).width R).getD i 0) :
    (pushP (tables.getD j default) (weightsOf (ch.getD 0 0)) (ch.getD 1 0) cols).eval θ =
      Heap.fpProd (Heap.fp (fun i ↦ (expandCh ch).getD i.val 0) ((expandCh ch).getD 4 0))
        (rowTuplesK j .push R) := by
  obtain ⟨hlen, htup⟩ := tablesShort j
  change (tables.getD (j : ℕ) default).flushes.pull.length = (tables.getD (j : ℕ) default).flushes.push.length
    at hlen
  change ∀ tup ∈ (tables.getD (j : ℕ) default).flushes.push ++ (tables.getD (j : ℕ) default).flushes.pull,
    tup.length ≤ 16 ∧ ∀ f ∈ tup, ∀ mc ∈ f.terms, mc.1.length ≤ 2 at htup
  rw [fpProd_rowTuples, sideForms_push]
  unfold pushP
  rw [eval_list_prod, List.map_map]
  have hz := map_zip_snd' _ _ (le_of_eq hlen.symm)
    (fun tup ↦ (C (ch.getD 1 0) + tupleP tup (weightsOf (ch.getD 0 0)) cols).eval θ)
  rw [show (Polynomial.eval θ ∘ fun fl : List Form × List Form ↦ C (ch.getD 1 0) +
    tupleP fl.2 (weightsOf (ch.getD 0 0)) cols) = fun p ↦ (C (ch.getD 1 0) +
      tupleP p.2 (weightsOf (ch.getD 0 0)) cols).eval θ from rfl]
  rw [hz]
  refine congrArg List.prod (List.map_congr_left fun tup htp ↦ ?_)
  have ht := htup tup (List.mem_append_left _ htp)
  rw [Polynomial.eval_add, eval_C, tupleP_eval tup _ cols _ θ hcol ht.1 ht.2]

end Pi1.Ids

end

/-- info: 'Pi1.Ids.zActP_eval_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.zActP_eval_eq_zero_iff

/-- info: 'Pi1.Ids.pullP_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.pullP_eval
