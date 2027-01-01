module

public import LeanPCS.Spec.VerifierCircuit.Universal.Merkle

/-! # The planner of the pool

`plan` fills the pool to its sizes with unused units, free claims and sinks, and `matching` sends each given claim to
an equal taken claim. Both are hint code of the witness. A pool fits its sizes (`PlanFits`) when its units fit and its
claims balance with fewer than `sizes.sinks` extra taken claims at the level word zero. Then the plan exists and its
sinks are at the level word zero (`plan_balanced`). With extra taken claims at any level the plan exists too
(`plan_isSome`). A plan balances the given and the taken claims with its units, free claims and sinks (`plan_spec`),
and `matching` sends the given claims to equal taken claims by a permutation (`matching_spec`).
-/

@[expose] public section

namespace VerifierCircuit.Proof.HashPool

open LeanPCS.Spec.VerifierCircuit.Universal.Merkle (Hint Node Sizes plan matching)
open LeanPCS.Spec.Keccak (Digest256)

/-- The claims that the units give. -/
def unitGives (units : List Node) : List Hint := units.map (·.claims.1)

/-- The claims that the units take, the left child and then the right child of each unit. -/
def unitTakes (units : List Node) : List Hint := units.flatMap fun u => [u.claims.2.1, u.claims.2.2]

/-- The openings of a pool give `gives` and take `takes`, and its units are `nodes`. The pool fits `sizes` when the
units fit, the free claims and the sinks differ by what the units and the roots take more than the entries give, and
the claims balance with some extra given claims and fewer than `sizes.sinks` extra taken claims at the level word
zero. -/
structure PlanFits (sizes : Sizes) (nodes : List Node) (gives takes : List Hint) : Prop where
  units : nodes.length ≤ sizes.units
  counts : sizes.frees + gives.length = sizes.sinks + sizes.units + takes.length
  balance : ∃ extraGives extraTakes : List Hint, extraTakes.length < sizes.sinks ∧ (∀ h ∈ extraTakes, h.level = 0) ∧
    (gives ++ unitGives nodes ++ extraGives).Perm (takes ++ unitTakes nodes ++ extraTakes)

/-- The order of `Hint` is the order of the lists of its words. -/
private instance : Std.TransOrd Hint where
  eq_swap := Std.OrientedOrd.eq_swap (α := List UInt64)
  isLE_trans := Std.TransOrd.isLE_trans (α := List UInt64)

private instance : Std.LawfulEqOrd Hint where
  compare_self := Std.ReflCmp.compare_self (cmp := (compare : List UInt64 → List UInt64 → Ordering))
  eq_of_compare {a b} h := by
    obtain ⟨digest, rest⟩ :=
      List.append_inj (Std.LawfulEqOrd.eq_of_compare (α := List UInt64) h) (by simp)
    cases a; cases b
    simp only [List.cons.injEq, and_true] at rest
    simp only [Vector.toList_inj] at digest
    simp only [digest, rest]

private theorem filter_toList {β} (t : Std.TreeMap Hint β) (k : Hint) :
    t.toList.filter (·.1 = k) = (t[k]?.map (k, ·)).toList := by
  have keys := t.distinct_keys_toList.sublist (List.filter_sublist (p := (·.1 = k)))
  have keyed : ∀ p ∈ t.toList.filter (·.1 = k), p.1 = k ∧ t[k]? = some p.2 := fun p hp => by
    obtain ⟨hp, hk⟩ := List.mem_filter.1 hp
    have hk : p.1 = k := of_decide_eq_true hk
    exact ⟨hk, hk ▸ Std.TreeMap.mem_toList_iff_getElem?_eq_some.1 hp⟩
  cases hv : t[k]? with
  | none =>
    refine List.filter_eq_nil_iff.2 fun p hp hk => ?_
    simpa [hv] using (keyed p (List.mem_filter.2 ⟨hp, hk⟩)).2
  | some v =>
    have mem : (k, v) ∈ t.toList.filter (·.1 = k) :=
      List.mem_filter.2 ⟨Std.TreeMap.mem_toList_iff_getElem?_eq_some.2 hv, decide_eq_true rfl⟩
    generalize t.toList.filter (·.1 = k) = l at keys keyed mem
    match l, keys, keyed, mem with
    | [p], _, _, mem => simp_all
    | p :: q :: _, keys, keyed, _ =>
      have hp := (keyed p (by simp)).1
      have hq := (keyed q (by simp)).1
      simp only [List.pairwise_cons, List.mem_cons] at keys
      exact absurd (hp ▸ hq ▸ Std.ReflCmp.compare_self) (keys.1 q (.inl rfl))

/-- The count of `a` in the lists of the entries of `t` when `a` is only in the lists of the key `k`. -/
private theorem count_flatMap_toList {β α} [BEq α] [LawfulBEq α] (t : Std.TreeMap Hint β)
    (F : Hint × β → List α) (a : α) (k : Hint) (hF : ∀ p ∈ t.toList, a ∈ F p → p.1 = k) :
    (t.toList.flatMap F).count a = (t[k]?.map fun v => (F (k, v)).count a).getD 0 := by
  have perm := List.filter_append_perm (fun p => decide (p.1 = k)) t.toList
  have zero : ((t.toList.filter fun p => !decide (p.1 = k)).flatMap F).count a = 0 := by
    refine List.count_eq_zero.2 fun ha => ?_
    obtain ⟨p, hp, ha⟩ := List.mem_flatMap.1 ha
    obtain ⟨hp, hk⟩ := List.mem_filter.1 hp
    simp [hF p hp ha] at hk
  rw [← (perm.flatMap_right F).count_eq, List.flatMap_append, List.count_append, filter_toList, zero]
  cases t[k]? <;> simp

/-- The balance with `change` added at `hint`, as in `plan`. -/
private def tally (change : Int) (balance : Std.TreeMap Hint Int) (hint : Hint) :
    Std.TreeMap Hint Int :=
  balance.alter hint fun before => some (before.getD 0 + change)

private theorem tally_getD (change : Int) (l : List Hint) (m : Std.TreeMap Hint Int) (h : Hint) :
    (l.foldl (tally change) m)[h]?.getD 0 = m[h]?.getD 0 + change * l.count h := by
  induction l generalizing m with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, tally, Std.TreeMap.getElem?_alter, List.count_cons]
    simp only [Std.LawfulEqCmp.compare_eq_iff_eq]
    by_cases e : a = h
    · subst e
      simp only [↓reduceIte, Option.getD_some, beq_self_eq_true, Int.natCast_add, Int.mul_add]
      omega
    · simp [e]

private def splitStep (acc : List Hint × List Hint) (hint : Hint) (change : Int) :
    List Hint × List Hint :=
  if change < 0 then (acc.1 ++ List.replicate change.natAbs hint, acc.2)
  else (acc.1, acc.2 ++ List.replicate change.natAbs hint)

private theorem splitStep_foldl (t : Std.TreeMap Hint Int) :
    t.foldl splitStep ([], []) = (t.toList.flatMap fun p => List.replicate (-p.2).toNat p.1,
      t.toList.flatMap fun p => List.replicate p.2.toNat p.1) := by
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  suffices ∀ (l : List (Hint × Int)) frees sinks, l.foldl (fun acc p => splitStep acc p.1 p.2) (frees, sinks) =
      (frees ++ l.flatMap fun p => List.replicate (-p.2).toNat p.1,
        sinks ++ l.flatMap fun p => List.replicate p.2.toNat p.1) by
    simpa using this t.toList [] []
  intro l
  induction l with
  | nil => simp
  | cons p l ih =>
    intro frees sinks
    rw [List.foldl_cons, splitStep]
    split
    · rw [ih]; simp [show (-p.2).toNat = p.2.natAbs by omega, show p.2.toNat = 0 by omega]
    · rw [ih]; simp [show (-p.2).toNat = 0 by omega, show p.2.toNat = p.2.natAbs by omega]

private theorem count_replicates (t : Std.TreeMap Hint Int) (f : Int → Nat) (f0 : f 0 = 0) (h : Hint) :
    (t.toList.flatMap fun p => List.replicate (f p.2) p.1).count h = f (t[h]?.getD 0) := by
  rw [count_flatMap_toList _ _ _ h fun p _ hp => (List.eq_of_mem_replicate hp).symm]
  cases t[h]? <;> simp [f0]

/-- The free claims and the sinks of `plan` for the given claims `gives` and the taken claims `takes`. -/
private def splitOf (gives takes : List Hint) : List Hint × List Hint :=
  (takes.foldl (tally (-1)) (gives.foldl (tally 1) ∅)).foldl splitStep ([], [])

private theorem count_splitOf (gives takes : List Hint) (h : Hint) :
    (splitOf gives takes).1.count h = ((takes.count h : Int) - gives.count h).toNat ∧
      (splitOf gives takes).2.count h = ((gives.count h : Int) - takes.count h).toNat := by
  have balance : (takes.foldl (tally (-1)) (gives.foldl (tally 1) ∅))[h]?.getD 0 = gives.count h - takes.count h := by
    simp only [tally_getD, Std.TreeMap.getElem?_emptyc, Option.getD_none]
    omega
  rw [splitOf, splitStep_foldl]
  refine ⟨?_, ?_⟩
  · rw [count_replicates _ (fun c => (-c).toNat) rfl, balance]; omega
  · rw [count_replicates _ (fun c => c.toNat) rfl, balance]

private theorem splitOf_perm (gives takes : List Hint) :
    (gives ++ (splitOf gives takes).1).Perm (takes ++ (splitOf gives takes).2) := by
  refine List.perm_iff_count.2 fun h => ?_
  simp only [List.count_append, (count_splitOf gives takes h).1, (count_splitOf gives takes h).2]
  omega

private def chainStep (acc : Array Node × Digest256) (_ : Nat) : Array Node × Digest256 :=
  let unit : Node := { children := #v[acc.2, default] }
  (acc.1.push unit, unit.claims.1.digest)

/-- The unused units of `plan` and the digest that the last of them gives. -/
private def chain (n : Nat) : Array Node × Digest256 := (List.range n).foldl chainStep (#[], default)

private theorem plan_eq (sizes : Sizes) (nodes : List Node) (gives takes : List Hint) :
    plan sizes nodes gives takes = do
      guard (nodes.length ≤ sizes.units)
      let units := nodes ++ (chain (sizes.units - nodes.length)).1.toList
      let split := splitOf (gives ++ unitGives units) (takes ++ unitTakes units)
      guard (split.1.length ≤ sizes.frees ∧ split.2.length ≤ sizes.sinks ∧
        sizes.frees - split.1.length = sizes.sinks - split.2.length)
      return (units, split.1 ++ List.replicate (sizes.frees - split.1.length) default,
        split.2 ++ List.replicate (sizes.sinks - split.2.length) default) := by
  simp only [plan, unitGives, unitTakes, List.map_map, List.flatMap_map]
  rfl

private theorem failure_eq {α} : (failure : Option α) = none := rfl

private theorem chainStep_claims (d : Digest256) :
    ({ children := #v[d, default] } : Node).claims.2 = ({ digest := d }, { index := 1 }) := by
  have zero : (LeanPCS.Spec.Field.K.ofLane 0 * LeanPCS.Spec.Field.g).lane = 0 := by decide
  simp only [Node.claims, zero]
  rfl

private theorem chain_spec (n : Nat) : (chain n).1.toList.length = n ∧
    (unitGives (chain n).1.toList ++ ({} : Hint) :: List.replicate n { index := 1 }).Perm
      (unitTakes (chain n).1.toList ++ [{ digest := (chain n).2 }]) := by
  induction n with
  | zero => simp [chain, unitGives, unitTakes]
  | succ n ih =>
    rw [chain, List.range_succ, List.foldl_append, ← chain, List.foldl_cons, List.foldl_nil]
    obtain ⟨len, perm⟩ := ih
    generalize chain n = c at len perm
    have claims := chainStep_claims c.2
    simp only [chainStep, Array.toList_push, List.length_append, len, List.length_singleton, true_and]
    refine List.perm_iff_count.2 fun h => ?_
    have := (List.perm_iff_count.1 perm) h
    simp only [unitGives, unitTakes, List.map_append, List.flatMap_append, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, claims, List.replicate_succ',
      List.count_append, List.count_cons, List.count_nil] at this ⊢
    have give : ({ children := #v[c.2, default] } : Node).claims.1 =
      { digest := ({ children := #v[c.2, default] } : Node).claims.1.digest } := rfl
    rw [← give]
    omega

private theorem length_unitTakes (units : List Node) : (unitTakes units).length = 2 * units.length := by
  induction units with
  | nil => rfl
  | cons u units ih =>
    simp only [unitTakes, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

private theorem length_le_of_count_le {l₁ l₂ : List Hint} (h : ∀ a, l₁.count a ≤ l₂.count a) :
    l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a l ih =>
    have mem : a ∈ l₂ := List.count_pos_iff.1 (by have := h a; rw [List.count_cons_self] at this; omega)
    have := ih (l₂ := l₂.erase a) fun b => by
      have := h b
      rw [List.count_erase]
      simp only [List.count_cons] at this
      by_cases e : a = b
      · subst e
        simp only [beq_self_eq_true, ↓reduceIte] at this ⊢
        omega
      · simp only [beq_iff_eq, e, ↓reduceIte] at this ⊢
        omega
    rw [List.length_erase_of_mem mem] at this
    have := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega

/-- A plan keeps the units `nodes` first, fills the units, the free claims and the sinks to their sizes, and balances
the given claims and the taken claims. -/
theorem plan_spec {sizes : Sizes} {nodes : List Node} {gives takes : List Hint}
    {units : List Node} {frees sinks : List Hint} (h : plan sizes nodes gives takes = some (units, frees, sinks)) :
    units.length = sizes.units ∧ nodes <+: units ∧ frees.length = sizes.frees ∧ sinks.length = sizes.sinks ∧
      (gives ++ unitGives units ++ frees).Perm (takes ++ unitTakes units ++ sinks) := by
  rw [plan_eq] at h
  dsimp only at h
  have len := (chain_spec (sizes.units - nodes.length)).1
  generalize chain (sizes.units - nodes.length) = c at h len
  have perm := splitOf_perm (gives ++ unitGives (nodes ++ c.1.toList)) (takes ++ unitTakes (nodes ++ c.1.toList))
  generalize splitOf (gives ++ unitGives (nodes ++ c.1.toList)) (takes ++ unitTakes (nodes ++ c.1.toList)) = s
    at h perm
  by_cases hn : nodes.length ≤ sizes.units
  · by_cases hs : s.1.length ≤ sizes.frees ∧ s.2.length ≤ sizes.sinks ∧
        sizes.frees - s.1.length = sizes.sinks - s.2.length
    · simp only [guard, hn, hs, and_self, ↓reduceIte, Option.pure_def] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨by simp only [List.length_append, len]; omega, List.prefix_append _ _,
        by simp only [List.length_append, List.length_replicate]; omega,
        by simp only [List.length_append, List.length_replicate]; omega, ?_⟩
      simpa only [List.append_assoc] using perm.append_right (List.replicate (sizes.sinks - s.2.length) default)
    · simp [guard, hs, failure_eq] at h
  · simp [guard, hn, failure_eq] at h

/-- The plan of a pool whose units fit and whose claims balance with fewer than `sizes.sinks` extra taken claims. Each
sink is an extra taken claim or is at the level word zero. -/
private theorem plan_of_balance {sizes : Sizes} {nodes : List Node} {gives takes extraGives extraTakes : List Hint}
    (fit : nodes.length ≤ sizes.units) (counts : sizes.frees + gives.length = sizes.sinks + sizes.units + takes.length)
    (short : extraTakes.length < sizes.sinks)
    (balance : (gives ++ unitGives nodes ++ extraGives).Perm (takes ++ unitTakes nodes ++ extraTakes)) :
    ∃ units frees sinks, plan sizes nodes gives takes = some (units, frees, sinks) ∧
      ∀ h ∈ sinks, h ∈ extraTakes ∨ h.level = 0 := by
  rw [plan_eq]
  dsimp only
  obtain ⟨len, chainPerm⟩ := chain_spec (sizes.units - nodes.length)
  generalize chain (sizes.units - nodes.length) = c at len chainPerm ⊢
  have perm := splitOf_perm (gives ++ unitGives (nodes ++ c.1.toList)) (takes ++ unitTakes (nodes ++ c.1.toList))
  have count := count_splitOf (gives ++ unitGives (nodes ++ c.1.toList)) (takes ++ unitTakes (nodes ++ c.1.toList))
  generalize splitOf (gives ++ unitGives (nodes ++ c.1.toList)) (takes ++ unitTakes (nodes ++ c.1.toList)) = s
    at perm count ⊢
  have sinkCount (h : Hint) : s.2.count h ≤ (extraTakes ++ [({ digest := c.2 } : Hint)]).count h := by
    have sinks := (count h).2
    have balance := balance.count_eq h
    have chain := chainPerm.count_eq h
    simp only [unitGives, unitTakes, List.map_append, List.flatMap_append, List.count_append,
      List.count_cons] at sinks balance chain ⊢
    omega
  have sinks := length_le_of_count_le sinkCount
  have lengths := perm.length_eq
  simp only [List.length_append, List.length_cons, List.length_nil, unitGives, List.length_map,
    length_unitTakes] at sinks lengths
  have guards : s.1.length ≤ sizes.frees ∧ s.2.length ≤ sizes.sinks ∧
      sizes.frees - s.1.length = sizes.sinks - s.2.length := by
    omega
  refine ⟨_, _, _, by simp only [guard, fit, guards, and_self, ↓reduceIte, Option.pure_def]; rfl, ?_⟩
  intro h mem
  rcases List.mem_append.1 mem with mem | mem
  · by_cases extra : h ∈ extraTakes
    · exact .inl extra
    · have := sinkCount h
      rw [List.count_append, List.count_eq_zero_of_not_mem extra] at this
      have := List.count_pos_iff.2 mem
      rw [List.mem_singleton.1 (List.count_pos_iff.1 (show 0 < [({ digest := c.2 } : Hint)].count h by omega))]
      exact .inr rfl
  · rw [List.eq_of_mem_replicate mem]
    exact .inr rfl

/-- A pool that fits its sizes has a plan, and its sinks are at the level word zero. -/
theorem plan_balanced {sizes : Sizes} {nodes : List Node} {gives takes : List Hint}
    (fits : PlanFits sizes nodes gives takes) :
    ∃ units frees sinks, plan sizes nodes gives takes = some (units, frees, sinks) ∧ ∀ h ∈ sinks, h.level = 0 := by
  obtain ⟨extraGives, extraTakes, short, dead, balance⟩ := fits.balance
  obtain ⟨units, frees, sinks, h, sunk⟩ := plan_of_balance fits.units fits.counts short balance
  exact ⟨units, frees, sinks, h, fun hint mem => (sunk hint mem).elim (dead hint) id⟩

/-- A pool whose units fit and whose claims balance with fewer than `sizes.sinks` extra taken claims has a plan. -/
theorem plan_isSome {sizes : Sizes} {nodes : List Node} {gives takes : List Hint}
    (units : nodes.length ≤ sizes.units)
    (counts : sizes.frees + gives.length = sizes.sinks + sizes.units + takes.length)
    (balance : ∃ extraGives extraTakes : List Hint, extraTakes.length < sizes.sinks ∧
      (gives ++ unitGives nodes ++ extraGives).Perm (takes ++ unitTakes nodes ++ extraTakes)) :
    (plan sizes nodes gives takes).isSome := by
  obtain ⟨extraGives, extraTakes, short, balance⟩ := balance
  obtain ⟨_, _, _, h, -⟩ := plan_of_balance units counts short balance
  rw [h]
  rfl

private theorem values_eq {β} (t : Std.TreeMap Hint β) : t.values = t.toList.map (·.2) := by
  simp only [Std.TreeMap.values, Std.TreeMap.toList, Std.DTreeMap.values, Std.DTreeMap.Const.toList,
    Std.DTreeMap.Internal.Impl.values_eq_map_snd, Std.DTreeMap.Internal.Impl.Const.toList_eq_toListModel_map,
    List.map_map]
  rfl

private def placeStep (entry : Hint × Nat) (places : Std.TreeMap Hint (List Nat)) : Std.TreeMap Hint (List Nat) :=
  places.alter entry.1 fun slots => some (entry.2 :: slots.getD [])

private def matchStep (state : Std.TreeMap Hint (List Nat) × Array (Option Nat)) (give : Hint) :
    Std.TreeMap Hint (List Nat) × Array (Option Nat) :=
  match state.1[give]? with
  | some (slot :: rest) => (state.1.insert give rest, state.2.push (some slot))
  | _ => (state.1, state.2.push none)

private def fillStep (state : Array Nat × List Nat) (slot : Option Nat) : Option (Array Nat × List Nat) :=
  match slot, state.2 with
  | some slot, _ => some (state.1.push slot, state.2)
  | none, slot :: rest => some (state.1.push slot, rest)
  | none, [] => none

private theorem matching_eq (gives takes : List Hint) : matching gives takes = do
    let state := gives.foldl matchStep (takes.zipIdx.foldr placeStep ∅, #[])
    let (dest, _) ← state.2.toList.foldlM fillStep (#[], state.1.values.flatten)
    return dest.toList := by
  simp only [matching]
  rfl

private theorem fill_isSome (matched : List (Option Nat)) (dest : Array Nat) (left : List Nat)
    (h : matched.count none ≤ left.length) : (matched.foldlM fillStep (dest, left)).isSome := by
  induction matched generalizing dest left with
  | nil => rfl
  | cons x matched ih =>
    rw [List.foldlM_cons]
    cases x with
    | some s =>
      simp only [List.count_cons, reduceCtorEq, beq_iff_eq, ↓reduceIte, Nat.add_zero] at h
      exact ih _ _ h
    | none =>
      cases left with
      | nil => simp at h
      | cons s rest =>
        simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, List.length_cons] at h
        exact ih _ _ (by omega)

private theorem fill_some (slots : List Nat) (dest : Array Nat) (left : List Nat) :
    (slots.map some).foldlM fillStep (dest, left) = some (dest ++ slots.toArray, left) := by
  induction slots generalizing dest with
  | nil => simp
  | cons s slots ih =>
    rw [List.map_cons, List.foldlM_cons]
    simp [fillStep, ih]

/-- The slots of the hint `h` after `placeStep` from slot `i`. -/
private theorem places_spec (l : List Hint) (i : Nat) (h : Hint) :
    let slots := ((l.zipIdx i).foldr placeStep ∅)[h]?.getD []
    (∀ s ∈ slots, i ≤ s ∧ l[s - i]? = some h) ∧ slots.Nodup ∧ slots.length = l.count h ∧
      ∀ s, i ≤ s → l[s - i]? = some h → s ∈ slots := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    obtain ⟨below, nodup, length, mem⟩ := ih (i + 1)
    simp only [List.zipIdx_cons, List.foldr_cons, placeStep, Std.TreeMap.getElem?_alter]
    simp only [Std.LawfulEqCmp.compare_eq_iff_eq]
    have shift {s} (hs : i + 1 ≤ s) : (a :: l)[s - i]? = l[s - (i + 1)]? := by
      rw [show s - i = s - (i + 1) + 1 by omega, List.getElem?_cons_succ]
    by_cases e : a = h
    · subst e
      simp only [↓reduceIte, Option.getD_some, List.count_cons_self, List.length_cons]
      generalize ((l.zipIdx (i + 1)).foldr placeStep ∅)[a]?.getD [] = slots at below nodup length mem ⊢
      refine ⟨fun s hs => ?_, List.nodup_cons.2 ⟨fun hi => by have := (below i hi).1; omega, nodup⟩,
        by rw [length], fun s hs hl => ?_⟩
      · rcases List.mem_cons.1 hs with rfl | hs
        · simp
        · exact ⟨by have := (below s hs).1; omega, (shift (below s hs).1).trans (below s hs).2⟩
      · by_cases si : s = i
        · exact si ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem s (by omega) ((shift (by omega)).symm.trans hl))
    · simp only [e, ↓reduceIte, List.count_cons, beq_iff_eq, Nat.add_zero]
      generalize ((l.zipIdx (i + 1)).foldr placeStep ∅)[h]?.getD [] = slots at below nodup length mem ⊢
      refine ⟨fun s hs => ⟨by have := (below s hs).1; omega, (shift (below s hs).1).trans (below s hs).2⟩,
        nodup, length, fun s hs hl => ?_⟩
      by_cases si : s = i
      · subst si
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hl
        exact absurd hl e
      · exact mem s (by omega) ((shift (by omega)).symm.trans hl)

/-- The state of `matchStep` after the given claims `P`. Each slot of `takes` is once in the free slots of its hint or
in the matched slots. When no hint is more often in `gives` than in `takes`, each given claim gets an equal taken
claim. -/
private structure Matched (gives takes P : List Hint)
    (state : Std.TreeMap Hint (List Nat) × Array (Option Nat)) : Prop where
  slots : ∀ (h : Hint), ∀ s ∈ state.1[h]?.getD [], takes[s]? = some h
  once : ∀ (s : Nat) (h : Hint), takes[s]? = some h → (state.1[h]?.getD []).count s + state.2.toList.count (some s) = 1
  outside : ∀ s : Nat, takes[s]? = none → state.2.toList.count (some s) = 0
  length : state.2.size = P.length
  enough : ∀ h : Hint, takes.count h ≤ (state.1[h]?.getD []).length + P.count h
  equal : (∀ h, gives.count h ≤ takes.count h) → state.2.toList.map (·.bind (takes[·]?)) = P.map some

private theorem matched_start (gives takes : List Hint) :
    Matched gives takes [] (takes.zipIdx.foldr placeStep ∅, #[]) where
  slots h s hs := by simpa using ((places_spec takes 0 h).1 s hs).2
  once s h hs := by
    obtain ⟨-, nodup, -, mem⟩ := places_spec takes 0 h
    simp [nodup.count, mem s (Nat.zero_le _) (by simpa using hs)]
  outside _ _ := rfl
  length := rfl
  enough h := by simp [(places_spec takes 0 h).2.2.1]
  equal _ := rfl

private theorem matched_step {gives takes P rest : List Hint} {g : Hint} {state}
    (before : P ++ g :: rest = gives) (inv : Matched gives takes P state) :
    Matched gives takes (P ++ [g]) (matchStep state g) := by
  obtain ⟨places, matched⟩ := state
  obtain ⟨slots, once, outside, length, enough, equal⟩ := inv
  dsimp only at slots once outside length enough equal
  unfold matchStep
  dsimp only
  split
  · rename_i slot left hg
    have slotTake : takes[slot]? = some g := slots g slot (by simp [hg])
    have get (h : Hint) : (places.insert g left)[h]?.getD [] = if g = h then left else places[h]?.getD [] := by
      rw [Std.TreeMap.getElem?_insert]
      simp only [Std.LawfulEqCmp.compare_eq_iff_eq]
      split <;> rfl
    have pushed (s : Nat) : (matched.push (some slot)).toList.count (some s) =
        matched.toList.count (some s) + if slot = s then 1 else 0 := by
      simp only [Array.toList_push, List.count_append, List.count_singleton, beq_iff_eq, Option.some.injEq]
    constructor
    · intro h s hs
      rw [get] at hs
      split at hs
      · subst h
        exact slots g s (by simp [hg, hs])
      · exact slots h s hs
    · intro s h hs
      have once := once s h hs
      rw [get, pushed]
      split
      · subst h
        simp only [hg, Option.getD_some, List.count_cons, beq_iff_eq] at once
        omega
      · rename_i other
        have : slot ≠ s := fun e => other (Option.some.inj ((e ▸ slotTake).symm.trans hs))
        simp only [this, ↓reduceIte, Nat.add_zero, once]
    · intro s hs
      have : slot ≠ s := fun e => nomatch (e ▸ slotTake).symm.trans hs
      simp only [pushed, outside s hs, this, ↓reduceIte]
    · simp [length]
    · intro h
      have enough := enough h
      rw [get]
      simp only [List.count_append, List.count_singleton, beq_iff_eq]
      split
      · subst h
        simp only [hg, Option.getD_some, List.length_cons] at enough
        omega
      · omega
    · intro balanced
      simp [equal balanced, slotTake]
  · rename_i none
    have empty : places[g]?.getD [] = [] := by
      cases hp : places[g]? with
      | none => rfl
      | some l => cases l with
        | nil => rfl
        | cons x xs => exact absurd hp (none x xs)
    constructor
    · exact slots
    · intro s h hs
      simpa using once s h hs
    · intro s hs
      simpa using outside s hs
    · simp [length]
    · intro h
      have := enough h
      simp only [List.count_append]
      omega
    · intro balanced
      have balanced := balanced g
      have enough := enough g
      rw [← before] at balanced
      simp only [empty, List.length_nil, List.count_append, List.count_cons_self] at balanced enough
      omega

private theorem matched_foldl {gives takes : List Hint} :
    ∀ (rest P : List Hint) state, P ++ rest = gives → Matched gives takes P state →
      Matched gives takes gives (rest.foldl matchStep state)
  | [], P, state, before, inv => by simpa [← before] using inv
  | g :: rest, P, state, before, inv =>
    matched_foldl rest (P ++ [g]) _ (by simp [← before]) (matched_step before inv)

private theorem count_map_some (l : List Nat) (s : Nat) : (l.map some).count (some s) = l.count s := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.count_cons, ih]

private theorem count_none_map_some (l : List Nat) : (l.map some).count none = 0 :=
  List.count_eq_zero.2 (by simp)

/-- At the end each slot of `takes` is once in the free slots or in the matched slots. -/
private theorem count_free {gives takes : List Hint} {state} (inv : Matched gives takes gives state) (s : Nat) :
    state.1.values.flatten.count s + state.2.toList.count (some s) = if s < takes.length then 1 else 0 := by
  rw [values_eq, ← List.flatMap_def]
  have slot {p : Hint × List Nat} (hp : p ∈ state.1.toList) (hs : s ∈ p.2) : takes[s]? = some p.1 :=
    inv.slots p.1 s (by rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some.1 hp]; exact hs)
  cases hs : takes[s]? with
  | none =>
    have : ¬s < takes.length := fun lt => by simp [List.getElem?_eq_getElem lt] at hs
    rw [List.count_eq_zero.2 fun mem => ?_, inv.outside s hs]
    · simp [this]
    obtain ⟨p, hp, hs'⟩ := List.mem_flatMap.1 mem
    have := slot hp hs'
    simp [hs] at this
  | some h =>
    simp only [(List.getElem?_eq_some_iff.1 hs).1, ↓reduceIte]
    rw [← inv.once s h hs,
      count_flatMap_toList _ _ _ h fun p hp hs' => Option.some.inj ((slot hp hs').symm.trans hs)]
    cases state.1[h]? <;> rfl

/-- The matching of lists of one length exists. -/
theorem matching_isSome {gives takes : List Hint} (h : gives.length = takes.length) :
    (matching gives takes).isSome := by
  rw [matching_eq]
  have inv := matched_foldl (gives := gives) gives [] _ (List.nil_append gives) (matched_start gives takes)
  generalize gives.foldl matchStep (takes.zipIdx.foldr placeStep ∅, #[]) = state at inv ⊢
  have perm : (state.1.values.flatten.map some ++ state.2.toList).Perm
      ((List.range takes.length).map some ++ List.replicate (state.2.toList.count none) none) := by
    refine List.perm_iff_count.2 fun x => ?_
    cases x with
    | none =>
      rw [List.count_append, List.count_append, count_none_map_some, count_none_map_some,
        List.count_replicate_self]
    | some s =>
      rw [List.count_append, List.count_append, count_map_some, count_map_some, count_free inv s, List.count_range,
        List.count_eq_zero.2 (by simp), Nat.add_zero]
  have lengths := perm.length_eq
  simp only [List.length_append, List.length_map, List.length_range, List.length_replicate, Array.length_toList,
    inv.length] at lengths
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (fill_isSome state.2.toList #[] state.1.values.flatten (by omega))
  simp only [hr]
  rfl

/-- The matching of claims that balance sends the given claims to equal taken claims, each taken claim once. -/
theorem matching_spec {gives takes : List Hint} (h : gives.Perm takes) :
    ∃ dest, matching gives takes = some dest ∧ dest.Nodup ∧ dest.map (takes[·]?) = gives.map some := by
  rw [matching_eq]
  have inv := matched_foldl (gives := gives) gives [] _ (List.nil_append gives) (matched_start gives takes)
  generalize gives.foldl matchStep (takes.zipIdx.foldr placeStep ∅, #[]) = state at inv ⊢
  have equal := inv.equal fun g => Nat.le_of_eq (h.count_eq g)
  have matched : state.2.toList = (state.2.toList.map (·.getD 0)).map some := by
    rw [List.map_map]
    refine (List.map_id _).symm.trans (List.map_congr_left fun o mem => ?_)
    obtain ⟨g, -, hg⟩ :=
      List.mem_map.1 (equal ▸ List.mem_map_of_mem (f := fun o : Option Nat => o.bind (takes[·]?)) mem)
    cases o with
    | none => simp at hg
    | some s => rfl
  have count := count_free inv
  generalize state.2.toList.map (·.getD 0) = dest at matched
  refine ⟨dest, by simp [matched, fill_some], List.nodup_iff_count.2 fun s => ?_, ?_⟩
  · have := count s
    rw [matched, count_map_some] at this
    split at this <;> omega
  · rw [matched, List.map_map] at equal
    exact equal

end VerifierCircuit.Proof.HashPool
