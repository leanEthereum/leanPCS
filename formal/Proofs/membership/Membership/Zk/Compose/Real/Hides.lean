-- New here: the verifier's claim points hide the data off a small set of challenges.
module

public import Membership.Zk.Compose.End.Games
public import Membership.Completeness.BadS
public import Membership.Completeness.Accept

/-!
# The claim points hide the data

The verifier's reduction (`claimsAt`) at the deployed `logRows` (`22`, `m = 24`) puts its claims at points made of
`p_k = w_k (1 + w_k)⁻¹`, `w_k = sq^[k] s` the digits of `s` (`chain`):

* the witness claim at `embedPoint ([c₀] ++ p.drop 1 ++ [t])`, `c₀ = (t + s)(1 + t + s)⁻¹`, whose data point
  (`wPointOf`, the two inserted coordinates removed) is `[c₀] ++ p.drop 1 ++ [t]`;
* the copy claim at `p.take 20 ++ [e₀, e₁, 0] ++ p.drop 20 ++ [ζ (1 + ζ)⁻¹, dd (ζ + dd)⁻¹]`, whose data point
  (`tPointOf`, the three inserted coordinates removed) is `p ++ [ζ (1 + ζ)⁻¹, dd (ζ + dd)⁻¹]`.

No `a (1 + a)⁻¹` is `1` (characteristic two), `ζ = z s` is not zero where the reduction answers, and
`p_k ∈ K → w_k ∈ K`. So both points hide the data (`wHides`) unless `t = 1` or one of `w₀, w₁, w₂` is in `K`
(`sNear`, at most `7 · 2^64` values: `w_k` is a monic polynomial of degree `2^k` in `s`, `card_sNear_le`):
**`hides_of_claimsAt`**.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset Polynomial QuotientSecurity

namespace Membership.Zk.Compose

open LeanVM.Parameters Spec.Membership
open Membership.Zk.W (wHides)
open LeanPcs (inK)

attribute [local irreducible] Spec.Membership.deployedIndex

/-! ## The challenges `s` set apart -/

/-- **The challenges `s` at which a claim's data point may not hide the data**: one of the digits `w₀, w₁, w₂` of
`s` is in `K`. -/
noncomputable def sNear : Finset E :=
  univ.filter fun s ↦ inK s = true ∨ inK (sq s) = true ∨ inK (sq (sq s)) = true

/-- The values of a monic polynomial of degree `d ≥ 1` in `K` are taken at most `d · 2^64` times. -/
theorem card_filter_inK_eval_le (P : E[X]) (hP : 1 ≤ P.natDegree) :
    (univ.filter fun s : E ↦ inK (P.eval s) = true).card ≤ P.natDegree * 2 ^ 64 := by
  classical
  have hsub : univ.filter (fun s : E ↦ inK (P.eval s) = true) ⊆
      (univ : Finset K).biUnion fun a ↦ (P - C (algebraMap K E a)).roots.toFinset := by
    intro s hs
    obtain ⟨a, ha⟩ := (LeanPcs.ZkAlg.inK_iff _).mp (mem_filter.mp hs).2
    have hne : P - C (algebraMap K E a) ≠ 0 := fun h0 ↦ by
      have := congrArg natDegree h0
      rw [natDegree_sub_C, natDegree_zero] at this
      omega
    refine mem_biUnion.mpr ⟨a, mem_univ _, Multiset.mem_toFinset.mpr ((mem_roots hne).mpr ?_)⟩
    simp [ha]
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ a : K, (P - C (algebraMap K E a)).roots.toFinset.card
      ≤ ∑ _a : K, P.natDegree := sum_le_sum fun a _ ↦
        (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (le_of_eq (natDegree_sub_C)))
    _ = P.natDegree * 2 ^ 64 := by
        rw [sum_const, card_univ, LeanVM.Protocol.Compile.Rom.card_K, smul_eq_mul, mul_comm]

/-- **At most `7 · 2^64` challenges are set apart.** -/
theorem card_sNear_le : sNear.card ≤ 2 ^ 67 := by
  classical
  have hsub : sNear ⊆ (range 3).biUnion fun k ↦
      univ.filter fun s : E ↦ inK ((digitPoly k : E[X]).eval s) = true := by
    intro s hs
    have hin : ∃ k < 3, inK (sq^[k] s) = true := by
      simp only [sNear, mem_filter, mem_univ, true_and] at hs
      rcases hs with h | h | h
      exacts [⟨0, by omega, h⟩, ⟨1, by omega, h⟩, ⟨2, by omega, h⟩]
    obtain ⟨k, hk, hin⟩ := hin
    exact mem_biUnion.mpr ⟨k, mem_range.mpr hk, mem_filter.mpr ⟨mem_univ _, by rwa [digitPoly_eval]⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  have h : ∀ k ∈ range 3, (univ.filter fun s : E ↦ inK ((digitPoly k : E[X]).eval s) = true).card ≤
      2 ^ k * 2 ^ 64 := fun k _ ↦ by
    have hd := Membership.Completeness.Novel.digit_natDegree (F := E) k
    rw [← hd]
    exact card_filter_inK_eval_le _ (by rw [hd]; exact Nat.one_le_two_pow)
  refine (sum_le_sum h).trans ?_
  simp only [sum_range_succ, sum_range_zero]
  norm_num

/-! ## Facts on the coordinates -/

/-- `a (1 + a)⁻¹` is never `1`. -/
theorem frac_ne_one (a : E) : a * (1 + a)⁻¹ ≠ 1 := by
  intro h
  by_cases h0 : 1 + a = 0
  · rw [h0, inv_zero, mul_zero] at h
    exact zero_ne_one h
  · have e := (mul_inv_eq_one₀ h0).mp h
    have : (0 : E) = 1 := by simpa using congrArg (· - a) e
    exact zero_ne_one this

/-- `b (a + b)⁻¹` is `1` only at `a = 0`. -/
theorem div_add_ne_one {a b : E} (ha : a ≠ 0) : b * (a + b)⁻¹ ≠ 1 := by
  intro h
  by_cases h0 : a + b = 0
  · rw [h0, inv_zero, mul_zero] at h
    exact zero_ne_one h
  · have e := (mul_inv_eq_one₀ h0).mp h
    exact ha (by simpa using (congrArg (· - b) e).symm)

/-- `a (1 + a)⁻¹ ∈ K → a ∈ K`. -/
theorem inK_of_frac {a : E} (h : inK (a * (1 + a)⁻¹) = true) : inK a = true := by
  obtain ⟨b, hb⟩ := (LeanPcs.ZkAlg.inK_iff _).mp h
  rw [LeanPcs.ZkAlg.inK_iff]
  by_cases h0 : 1 + a = 0
  · have : a = 1 := by rw [eq_neg_of_add_eq_zero_right h0, CharTwo.neg_eq]
    exact ⟨1, by rw [this, map_one]⟩
  · set p := a * (1 + a)⁻¹ with hpdef
    have hp : p * (1 + a) = a := by rw [hpdef, mul_assoc, inv_mul_cancel₀ h0, mul_one]
    have e1 : (1 + p) * (1 + a) = 1 := by
      rw [add_mul, one_mul, hp, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    have e2 : (1 + p)⁻¹ = 1 + a := (eq_inv_of_mul_eq_one_right e1).symm
    refine ⟨b * (1 + b)⁻¹, ?_⟩
    rw [map_mul, map_inv₀, map_add, map_one, hb, e2, hp]

/-! ## The points -/

/-- Two of the first six entries of a list outside `K`. -/
theorem two_of_six {l : List E} (hl : 6 ≤ l.length) {i j : ℕ} (hij : i < j) (hj : j < 6)
    (hi : inK (l.getD i 0) = false) (hj' : inK (l.getD j 0) = false) :
    2 ≤ ((l.take 6).filter fun x ↦ !inK x).length := by
  rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, rest⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hl <;> try omega
  interval_cases j <;> interval_cases i <;>
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hi hj' <;>
    simp only [List.take_succ_cons, List.take_zero, List.filter_cons, hi, hj', Bool.not_false,
      ↓reduceIte, List.length_cons] <;>
    split_ifs <;> simp

/-- A point's coordinates are its list's, then zeros. -/
theorem getD_toPoint {n : ℕ} (L : List E) {i : ℕ} (hi : i < n) :
    (toPoint n L).toList.getD i 0 = L.getD i 0 := by
  simp [toPoint, List.getD_eq_getElem?_getD, hi]

theorem mem_toPoint {n : ℕ} {L : List E} {x : E} (hx : x ∈ (toPoint n L).toList) : x ∈ L ∨ x = 0 := by
  simp only [toPoint, Vector.toList_ofFn, List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  rw [List.getD_eq_getElem?_getD]
  rcases h : L[i.val]? with _ | y
  · exact Or.inr rfl
  · exact Or.inl (List.mem_of_getElem? h)

/-- **A point of a list hides the data** when two of the list's first six entries are outside `K` and none is
`1`. -/
theorem wHides_toPoint {n : ℕ} (hn : 6 ≤ n) {L : List E} {i j : ℕ} (hij : i < j) (hj : j < 6)
    (hi : inK (L.getD i 0) = false) (hj' : inK (L.getD j 0) = false) (h1 : ∀ x ∈ L, x ≠ 1) :
    wHides (toPoint n L) = true := by
  unfold wHides
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨two_of_six (by simp; omega) hij hj ?_ ?_, fun x hx ↦ ?_⟩
  · rwa [getD_toPoint _ (by omega)]
  · rwa [getD_toPoint _ (by omega)]
  · rcases mem_toPoint hx with h | h
    · exact bne_iff_ne.mpr (h1 x h)
    · rw [h]; decide

/-- The reduction's `p_k = w_k (1 + w_k)⁻¹` at `m = 24`. -/
noncomputable def pts (s : E) : List E :=
  (List.range 23).map fun k ↦ (chain s 24).getD k 0 * (1 + (chain s 24).getD k 0)⁻¹

theorem length_pts (s : E) : (pts s).length = 23 := by simp [pts]

theorem pts_getD (s : E) {k : ℕ} (hk : k < 23) :
    (pts s).getD k 0 = sq^[k] s * (1 + sq^[k] s)⁻¹ := by
  have hc := Membership.Completeness.chain_getD s (show k < 24 by omega)
  rw [List.getD_eq_getElem?_getD] at hc
  rw [pts, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  simp [hc]

theorem ne_one_of_mem_pts {s x : E} (hx : x ∈ pts s) : x ≠ 1 := by
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
  exact frac_ne_one _

/-- Coordinates inserted after the first `n` and taken out again. -/
theorem take_drop_insert (L M : List E) {n : ℕ} (hn : n ≤ L.length) :
    (L.take n ++ M ++ L.drop n).take n ++ (L.take n ++ M ++ L.drop n).drop (n + M.length) = L := by
  have h1 : (L.take n).length = n := by simp; omega
  rw [List.append_assoc, List.take_left' h1, List.drop_append, h1, List.drop_eq_nil_of_le (by omega),
    List.nil_append, Nat.add_sub_cancel_left, List.drop_left, List.take_append_drop]

/-- **The claims' points at the deployed size.** -/
theorem claimsAt_points {words : List K} {α s t r x c sum nU nV : E} {cl : Claims}
    (h : claimsAt 22 words α s t r x c sum nU nV = some cl) :
    cl.witness.point = embedPoint ([(t + s) * (1 + t + s)⁻¹] ++ (pts s).drop 1 ++ [t]) ∧
      ∃ e a b, cl.copy.point = (pts s).take 20 ++ e ++ (pts s).drop 20 ++ [a, b] ∧ e.length = 3 ∧
        a ≠ 1 ∧ b ≠ 1 := by
  simp only [claimsAt, limbCoordinates, kernelBits, Nat.reduceAdd, Nat.reduceSub] at h
  split at h
  · cases h
  · rename_i hne
    obtain rfl := (Option.some.inj h).symm
    simp only [mul_eq_zero, not_or] at hne
    exact ⟨rfl, _, _, _, rfl, rfl, frac_ne_one _, div_add_ne_one (mul_ne_zero hne.2 hne.1.2)⟩

/-- Off `sNear`, `p₀, p₁, p₂` are outside `K`. -/
theorem pts_not_inK {s : E} (hs : s ∉ sNear) {k : ℕ} (hk : k < 3) : inK ((pts s).getD k 0) = false := by
  rw [pts_getD s (by omega)]
  by_contra hn
  have h1 := inK_of_frac (by simpa using hn)
  apply hs
  simp only [sNear, mem_filter, mem_univ, true_and]
  interval_cases k
  exacts [Or.inl h1, Or.inr (Or.inl h1), Or.inr (Or.inr h1)]

/-- The witness claim's data point is its list. -/
theorem wPointOf_embed {s t : E} :
    wPointOf (embedPoint ([(t + s) * (1 + t + s)⁻¹] ++ (pts s).drop 1 ++ [t])) =
      toPoint _ ([(t + s) * (1 + t + s)⁻¹] ++ (pts s).drop 1 ++ [t]) := by
  have hl : ([(t + s) * (1 + t + s)⁻¹] ++ (pts s).drop 1 ++ [t]).length = 24 := by simp [length_pts]
  rw [wPointOf, embedPoint, hl]
  simp only [inLane, laneFold, show 24 + 2 - 6 - 1 = 19 from rfl]
  exact congrArg _ (take_drop_insert _ [1, 0] (by rw [hl]; omega))

theorem witness_getD {s t : E} {k : ℕ} (hk : 1 ≤ k) (hk' : k < 23) :
    ([(t + s) * (1 + t + s)⁻¹] ++ (pts s).drop 1 ++ [t]).getD k 0 = (pts s).getD k 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [List.append_assoc, List.singleton_append, List.getD_cons_succ, List.getD_append _ _ _ _
    (by simp [length_pts]; omega), List.getD_eq_getElem?_getD, List.getElem?_drop,
    ← List.getD_eq_getElem?_getD, Nat.add_comm]

theorem witness_ne_one {s t : E} (ht : t ≠ 1) :
    ∀ y ∈ [(t + s) * (1 + t + s)⁻¹] ++ (pts s).drop 1 ++ [t], y ≠ 1 := by
  intro y hy
  simp only [List.mem_append, List.mem_singleton] at hy
  rcases hy with (hy | hy) | hy
  · rw [hy, add_assoc]
    exact frac_ne_one _
  · exact ne_one_of_mem_pts (List.mem_of_mem_drop hy)
  · rw [hy]; exact ht

/-- The witness claim's data point hides the data. -/
theorem wHides_witness {s t : E} (hs : s ∉ sNear) (ht : t ≠ 1) :
    wHides (wPointOf (embedPoint ([(t + s) * (1 + t + s)⁻¹] ++ (pts s).drop 1 ++ [t]))) = true := by
  rw [wPointOf_embed]
  refine wHides_toPoint (by decide) (i := 1) (j := 2) (by omega) (by omega) ?_ ?_ (witness_ne_one ht)
  · rw [witness_getD (by omega) (by omega)]; exact pts_not_inK hs (by omega)
  · rw [witness_getD (by omega) (by omega)]; exact pts_not_inK hs (by omega)

/-- The copy claim's data point hides the data. -/
theorem wHides_copy {s a b : E} {e : List E} (hs : s ∉ sNear) (he : e.length = 3) (ha : a ≠ 1) (hb : b ≠ 1) :
    wHides (tPointOf ((pts s).take 20 ++ e ++ (pts s).drop 20 ++ [a, b])) = true := by
  have hlen := length_pts s
  have hL : tPointOf ((pts s).take 20 ++ e ++ (pts s).drop 20 ++ [a, b]) = toPoint _ (pts s ++ [a, b]) := by
    have e1 : (pts s).take 20 = (pts s ++ [a, b]).take 20 :=
      (List.take_append_of_le_length (by omega)).symm
    have e2 : (pts s).drop 20 ++ [a, b] = (pts s ++ [a, b]).drop 20 :=
      (List.drop_append_of_le_length (by omega)).symm
    have e3 := take_drop_insert (pts s ++ [a, b]) e (n := 20) (by simp; omega)
    rw [he] at e3
    rw [tPointOf, List.append_assoc _ (List.drop 20 (pts s)), e2, e1]
    exact congrArg _ e3
  rw [hL]
  refine wHides_toPoint (by decide) (i := 0) (j := 1) (by omega) (by omega) ?_ ?_ ?_
  · simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left, hlen] using pts_not_inK hs (k := 0) (by omega)
  · simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left, hlen] using pts_not_inK hs (k := 1) (by omega)
  · intro y hy
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with hy | hy | hy
    · exact ne_one_of_mem_pts hy
    · rw [hy]; exact ha
    · rw [hy]; exact hb

/-- **The claim points hide the data** off `sNear` and `t = 1`. -/
theorem hides_of_claimsAt {words : List K} {α s t r x c sum nU nV : E} {cl : Claims}
    (h : claimsAt deployedIndex.circuit.logRows words α s t r x c sum nU nV = some cl) (hs : s ∉ sNear)
    (ht : t ≠ 1) :
    wHides (wPointOf cl.witness.point) = true ∧ wHides (tPointOf cl.copy.point) = true := by
  rw [Membership.Completeness.logRows_circuit] at h
  obtain ⟨hw, e, a, b, hc, he, ha, hb⟩ := claimsAt_points h
  rw [hw, hc]
  exact ⟨wHides_witness hs ht, wHides_copy hs he ha hb⟩

end Membership.Zk.Compose

/-- info: 'Membership.Zk.Compose.card_sNear_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Zk.Compose.card_sNear_le

/--
info: 'Membership.Zk.Compose.hides_of_claimsAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Membership.Zk.Compose.hides_of_claimsAt

/-- info: 'Membership.Zk.Compose.claimsAt_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Zk.Compose.claimsAt_points

end
