-- New here: a combined claim's inner product from its relations' truth on the honest stacks.
module

public import Pi1.Complete.Core.Batch.Inner.Term

/-!
# A combined claim from its relations

A relation of commitment `c` is **read** by the batch (`RelReads`) when either

* it is Flock's ring-switch relation `q_flock(p) = v` at the ring twist and the ring-switch weight summed against the
  stack is `v` (`RingInnerHolds`: Flock's claim on `q_flock`, which `Pi1.Ids.ringInner_of` writes as
  `Σ_k d_k q̂(φ^k(p))`), or
* it holds on the stacks (`Pi1.Complete.Core.RelationHolds`) and each term's coefficient times its inner product with
  the stack, at its merged point, is its value (`TermReads`; for a column term `termReads_column`, from
  `termInner_column`).

**`inner_of_reads`**: when every relation of `c` is read, `c`'s combined claim holds of its stack (`InnerHolds`), which
`htarget_of_inner` and `finish_honest` take.
-/

@[expose] public section

namespace Pi1.Complete

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 UniSound UniStatement Finset Pi1.Sound.Code Pi1.Ids
open Pi1.Complete.Core

/-- **Flock's ring-switch claim on `q_flock`**: the ring-switch weight at `p` (the map `rm`) summed against the stack
is `v`. -/
def RingInnerHolds (L : StackLayout) (rm : List E) (V : ℕ) (a : Array K) (p : List E) (v : E) : Prop :=
  ∑ u ∈ range (2 ^ V), termW L rm V .qflock p ringTwist u * stE (stkOf a) L.vars u = v

/-- **A term's inner product is its value**: its coefficient times its weight (at the merged point) summed against the
stack is `termValue`. -/
def TermReads (st : Stacks) (L : StackLayout) (rm : List E) (V : ℕ) (a : Array K) (mp : List E → List E)
    (tm : Term E) : Prop :=
  tm.coefficient * ∑ u ∈ range (2 ^ V), termW L rm V tm.column (mp tm.point) tm.twist u * stE (stkOf a) L.vars u =
    termValue st tm

/-- **A relation the batch reads**: Flock's ring-switch relation with its claim, or a relation that holds whose terms
read their values. -/
def RelReads (st : Stacks) (L : StackLayout) (rm : List E) (V : ℕ) (a : Array K) (mp : List E → List E)
    (r : Relation E) : Prop :=
  (∃ p, r.terms = [⟨.qflock, p, ringTwist, 1⟩] ∧ RingInnerHolds L rm V a (mp p) r.value) ∨
    (RelationHolds st r ∧ ∀ tm ∈ r.terms, TermReads st L rm V a mp tm)

/-- **A read relation's difference vanishes.** -/
theorem relDiff_zero_of_reads (st : Stacks) (L : StackLayout) (rm : List E) (V : ℕ) (a : Array K)
    (mp : List E → List E) (r : Relation E) (h : RelReads st L rm V a mp r) :
    relDiff L rm V (stkOf a) mp r = 0 := by
  rcases h with ⟨p, hp, hring⟩ | ⟨hholds, hterms⟩
  · refine relDiff_zero_of L rm V (stkOf a) mp r (fun _ ↦ r.value) (fun tm htm ↦ ?_) ?_
    · rw [hp, List.mem_singleton] at htm
      subst htm
      unfold RingInnerHolds at hring
      simpa using hring
    · rw [hp]; simp
  · exact relDiff_zero_of L rm V (stkOf a) mp r (termValue st) hterms hholds

/-- **A commitment's combined claim holds of its stack** when every relation of it is read. -/
theorem inner_of_reads (st : Stacks) (rels : List (Relation E)) (c : Commitment) (ρ : E) (L : StackLayout)
    (rm : List E) (V : ℕ) (a : Array K) (hV : V ≤ 64) (hL : LimbsSmall L)
    (hreads : ∀ r ∈ mine rels c, RelReads st L rm V a (mergedPoint (mine rels c)) r) :
    InnerHolds V L rm ((combineE rels c ρ).getD zeroClaim) a :=
  inner_of_relDiffs rels c ρ L rm V a hV hL fun r hr ↦ relDiff_zero_of_reads st L rm V a _ r (hreads r hr)

/-- **Every combined claim holds of its stack** (`combined`, as the verifier's prefix makes it from its relations and
`ρ`: `combine` at `E` is `combineE`, `Pi1.Sound.Code.combine_eq`) when every relation of every commitment is read. -/
theorem inner_of_combined (st : Stacks) (rels : List (Relation E)) (ρ : E) (lay : Commitment → StackLayout)
    (stk : Commitment → Array K) (rm : List E) (V : ℕ) (hV : V ≤ 64) (hL : ∀ c, LimbsSmall (lay c))
    (hreads : ∀ c, ∀ r ∈ mine rels c, RelReads st (lay c) rm V (stk c) (mergedPoint (mine rels c)) r) :
    ∀ x ∈ commitments.filterMap (fun c ↦ (combineE rels c ρ).map (c, ·)),
      InnerHolds V (lay x.1) rm x.2 (stk x.1) := by
  intro x hx
  obtain ⟨c, -, hc⟩ := List.mem_filterMap.mp hx
  cases h : combineE rels c ρ with
  | none => rw [h] at hc; exact absurd hc (by simp)
  | some claim =>
    rw [h] at hc
    simp only [Option.map_some, Option.some.injEq] at hc
    subst hc
    have := inner_of_reads st rels c ρ (lay c) rm V (stk c) hV (hL c) (hreads c)
    rwa [h, Option.getD_some] at this

/-- **A column term reads its value**, on the stack of its column's commitment, its merged point extending its point
(`Pi1.Ids.mergedPoint_take`) by at least the column's variables. -/
theorem termReads_column (st : Stacks) (L : StackLayout) (rm : List E) (V : ℕ) (a : Array K) (tm : Term E)
    (mp : List E → List E) (hmp : (mp tm.point).take tm.point.length = tm.point)
    (hcol : ∀ j, tm.column ≠ .qflockSlot j) (htw : tm.twist ≠ ringTwist) (hV : V ≤ 64) (hL : LimbsSmall L)
    (hLV : L.vars ≤ V) (hblk : ColBlocks L tm.column) (hsize : a.size = 2 ^ L.vars)
    (hp : lv L tm.column ≤ tm.point.length) (hst : st tm.column.commitment = (L, a)) :
    TermReads st L rm V a mp tm := by
  unfold TermReads termValue
  have hq : ∀ k < lv L tm.column, (mp tm.point).getD k 0 = tm.point.getD k 0 := fun k hk ↦ by
    conv_rhs => rw [← hmp]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
    have : k < tm.point.length := by omega
    simp [this]
  rw [termInner_column L rm V a tm.column tm.point (mp tm.point) tm.twist hcol htw hV hL hLV hblk hsize hq hp]
  obtain ⟨col, point, twist, coefficient⟩ := tm
  cases col <;> first | exact absurd rfl (hcol _) | (simp only at hst ⊢; rw [hst])

end Pi1.Complete

end

/-- info: 'Pi1.Complete.inner_of_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.inner_of_reads

/-- info: 'Pi1.Complete.termReads_column' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.termReads_column

/-- info: 'Pi1.Complete.inner_of_combined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.inner_of_combined
