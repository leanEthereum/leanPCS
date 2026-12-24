-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from
-- b928045d:formal/legacy/UniSound/UniSound/Ids/Batch.lean (`comm_start`) and the bridges `WeightAtLinear`, `CombineEq` of
-- `UniSound/Ids/Bridges.lean`, on the code link's `weightAtE` and `combineE`.
module

public import Pi1.Ids.Model
public import Pi1.Rounds.Prob

@[expose] public section

/-!
# The batch's start

`Σ_u g(u) + target` is the combination by `λ` of each commitment's combination by `ρ` of its relations' differences
(`batch_start`), given two facts of the verifier's algebra, stated here as bridges:

* **`WeightAtLinear`**: `weightAtE` is linear in its claim's terms (each term's coefficient times the weight of the
  term alone at its point, at the cache's base id `0`; the base id only names cache entries);
* **`CombineEq`**: `combineE` is the `ρ`-combination: where the commitment has relations, its claim's value is
  `Σ_i ρ^i v_i`, and every additive reading of its terms at their points is `Σ_i ρ^i` of the relations' terms read
  at their merged points (`mergedPoint`).
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound Spec Spec.Pi1 Pi1.Sound.Code Finset

/-- Every limb's variables below `2^62` (the cache's row keys apart from its slot keys). -/
def LimbsSmall (L : StackLayout) : Prop := ∀ col, ∀ x ∈ L.limbs col, x.2.1 < 2 ^ 62

/-- **`weightAtE` is linear in its claim's terms**, at points of at most `64` coordinates (its selectors' fuel). -/
def WeightAtLinear : Prop :=
  ∀ (claim : Combined E) (L : StackLayout) (r : List E) (b : ℕ) (rm : List E), r.length ≤ 64 → LimbsSmall L →
    weightAtE claim L r b rm = (claim.terms.map fun tm ↦
      tm.2.2.2 * weightAtE ⟨[claim.points.getD tm.2.1 []], [(tm.1, 0, tm.2.2.1, 1)], 0, 1⟩ L r 0 rm).sum

/-- **`combineE` is the `ρ`-combination at the merged points.** -/
def CombineEq : Prop :=
  ∀ (rels : List (Relation E)) (c : Commitment) (ρ : E), mine rels c ≠ [] →
    ∃ cb, combineE rels c ρ = some cb ∧
      cb.value = ((mine rels c).zipIdx.map fun ri ↦ ρ ^ ri.2 * ri.1.value).sum ∧
      ∀ F : Column → List E → ℕ → E,
        (cb.terms.map fun tm ↦ tm.2.2.2 * F tm.1 (cb.points.getD tm.2.1 []) tm.2.2.1).sum =
          ((mine rels c).zipIdx.map fun ri ↦ ρ ^ ri.2 * (ri.1.terms.map fun tm ↦
            tm.coefficient * F tm.column (mergedPoint (mine rels c) tm.point) tm.twist).sum).sum

/-- **The cache's base id is not read**, given `WeightAtLinear`. -/
theorem weightBase_of_linear (hW : WeightAtLinear) (claim : Combined E) (L : StackLayout) (r : List E) (k : ℕ)
    (rm : List E) (hr : r.length ≤ 64) (hL : LimbsSmall L) : weightAtE claim L r k rm = weightAtE claim L r 0 rm := by
  rw [hW claim L r k rm hr hL, hW claim L r 0 rm hr hL]

/-! ## Powers -/

theorem powComb_nil (ρ : E) : powComb [] ρ = 0 := by simp [powComb]

theorem powComb_eq_range (a : List E) (ρ : E) :
    powComb a ρ = ∑ i ∈ range a.length, a.getD i 0 * ρ ^ i := by
  unfold powComb
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ a.getD i 0 * ρ ^ i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [List.getD_eq_getElem _ _ i.isLt]
  rfl

theorem powComb_cons (x : E) (l : List E) (ρ : E) : powComb (x :: l) ρ = x + ρ * powComb l ρ := by
  rw [powComb_eq_range, powComb_eq_range, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
  have h1 : ∀ i ∈ range l.length, (x :: l).getD (i + 1) 0 * ρ ^ (i + 1) = ρ * (l.getD i 0 * ρ ^ i) := by
    intro i _
    rw [List.getD_cons_succ, pow_succ]
    ring
  rw [Finset.sum_congr rfl h1, List.getD_cons_zero, pow_zero, mul_one, add_comm]

theorem zipIdx_sum (ρ : E) (f : Relation E → E) : ∀ (l : List (Relation E)) (n : ℕ),
    ((l.zipIdx n).map fun ri ↦ ρ ^ ri.2 * f ri.1).sum = ρ ^ n * powComb (l.map f) ρ
  | [], n => by simp [powComb_nil]
  | x :: l, n => by
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, zipIdx_sum ρ f l (n + 1), List.map_cons,
      powComb_cons, pow_succ]
    ring

theorem zipIdx_sum_zero (ρ : E) (f : Relation E → E) (l : List (Relation E)) :
    ((l.zipIdx).map fun ri ↦ ρ ^ ri.2 * f ri.1).sum = powComb (l.map f) ρ := by
  have := zipIdx_sum ρ f l 0
  rwa [pow_zero, one_mul] at this

theorem sum_list_mul {α : Type} (l : List α) (f : α → E) (c : E) :
    (l.map fun a ↦ f a * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, add_mul]

theorem sum_range_list {α : Type} (l : List α) (f : α → ℕ → E) (n : ℕ) :
    ∑ u ∈ range n, (l.map fun a ↦ f a u).sum = (l.map fun a ↦ ∑ u ∈ range n, f a u).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-! ## One commitment -/

/-- **One commitment's product and value**: its combined claim's weight against the zero-extended stack, plus its
value, is `Σ_i ρ^i` of its relations' differences. -/
theorem comm_start (hW : WeightAtLinear) (hC : CombineEq) (rels : List (Relation E)) (c : Commitment) (ρ : E)
    (L : StackLayout) (rm : List E) (V : ℕ) (Cs : Stk) (hV : V ≤ 64) (hL : LimbsSmall L) :
    ∑ u ∈ range (2 ^ V), weightAtE ((combineE rels c ρ).getD zeroClaim) L (bitsE u V) 0 rm * stE Cs L.vars u +
        ((combineE rels c ρ).getD zeroClaim).value =
      powComb ((mine rels c).map (relDiff L rm V Cs (mergedPoint (mine rels c)))) ρ := by
  by_cases hm : mine rels c = []
  · have hnone : combineE rels c ρ = none := by
      unfold combineE
      simp only [mine] at hm
      simp [hm]
    rw [hnone, hm]
    have hw : ∀ u, weightAtE zeroClaim L (bitsE u V) 0 rm = 0 := fun u ↦ by
      rw [hW _ _ _ _ _ (by simpa [bitsE] using hV) hL]
      rfl
    simp only [Option.getD_none, hw, zero_mul, Finset.sum_const_zero, zero_add, List.map_nil, powComb_nil]
    rfl
  · obtain ⟨cb, hcb, hv, hF⟩ := hC rels c ρ hm
    rw [hcb, Option.getD_some]
    have hw : ∀ u, weightAtE cb L (bitsE u V) 0 rm =
        (cb.terms.map fun tm ↦ tm.2.2.2 * termW L rm V tm.1 (cb.points.getD tm.2.1 []) tm.2.2.1 u).sum :=
      fun u ↦ hW cb L (bitsE u V) 0 rm (by simpa [bitsE] using hV) hL
    simp_rw [hw, ← sum_list_mul]
    rw [sum_range_list]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [hF (fun col pt tw ↦ ∑ u ∈ range (2 ^ V), termW L rm V col pt tw u * stE Cs L.vars u), hv,
      ← List.sum_map_add, ← zipIdx_sum_zero]
    congr 1
    refine List.map_congr_left fun ri _ ↦ ?_
    simp only [relDiff]
    ring

end Pi1.Ids

end

/-- info: 'Pi1.Ids.comm_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.comm_start
