module

public import Pi1.Proof.WitnessSetup

/-!
# The copy cycles of π1's setup

The uses of the nodes are the rows of the blocks with a node (`mem_usesOf`), at distinct positions
(`usesOf_nodup`). `σ` takes each use to the next use of its node (**`sigma_next`**), by an invariant of the steps that
build it (`ChainInv`).
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters Spec.Pi1 Pi1.Statement
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit (Circuit)

variable (c : Circuit)

/-! ## The positions -/

theorem allLists_getElem! {b : ℕ} (hb : b < 63) : (allLists c)[b]! = rowsOf (varsAt c b) (nodeAt c b) := by
  rw [List.getElem!_eq_getElem?_getD, allLists_getElem? c hb, Option.getD_some]

theorem placed_sizes {b : ℕ} (hb : b < 63) : ((allLists c).map (·.1))[b]! = varsAt c b := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, allLists_getElem? c hb]
  rfl

theorem placed_length : (placed c).1.length = 63 := by
  rw [placed, (place_spec 0 0 _).1, List.length_map, allLists_length]

theorem offsets_eq {b : ℕ} (hb : b < 63) : (offsetsOf c)[b]! = (placed c).1[b]!.offset := by
  simp only [offsetsOf, List.getElem!_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (show b < (placed c).1.length by rw [placed_length]; exact hb)]
  rfl

/-- **Block `b`** has its positions before the end. -/
theorem block_end {b : ℕ} (hb : b < 63) : (offsetsOf c)[b]! + 2 ^ varsAt c b ≤ (placed c).2 := by
  have h := ((place_spec 0 0 ((allLists c).map (·.1))).2.1 b (by simp only [List.length_map, allLists_length, hb])).2.2
  rwa [placed_sizes c hb, ← placed, ← offsets_eq c hb] at h

/-- **Two blocks** have disjoint positions. -/
theorem block_apart {b b' : ℕ} (hb : b < 63) (hb' : b' < 63) (hne : b ≠ b') :
    (offsetsOf c)[b]! + 2 ^ varsAt c b ≤ (offsetsOf c)[b']! ∨
      (offsetsOf c)[b']! + 2 ^ varsAt c b' ≤ (offsetsOf c)[b]! := by
  have h := (place_spec 0 0 ((allLists c).map (·.1))).2.2 b (by simp only [List.length_map, allLists_length, hb]) b'
    (by simp only [List.length_map, allLists_length, hb']) hne
  have hv := (place_spec 0 0 ((allLists c).map (·.1))).2.1
  rw [ColumnsApart, (hv b (by simp [allLists_length, hb])).2.1, (hv b' (by simp [allLists_length, hb'])).2.1,
    placed_sizes c hb, placed_sizes c hb', ← placed, ← offsets_eq c hb, ← offsets_eq c hb'] at h
  exact h

/-! ## The uses -/

theorem zipIdx_map_range {α : Type} (n : ℕ) (g : ℕ → α) :
    ((List.range n).map g).zipIdx = (List.range n).map fun i ↦ (g i, i) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n <;> simp [hi]

theorem orderOf_perm : (orderOf c).Perm (List.range 63) := by
  rw [← allLists_length c]
  exact List.mergeSort_perm _ _

theorem usesOf_eq : usesOf c = (orderOf c).flatMap fun b ↦
    (List.range (2 ^ varsAt c b)).filterMap fun i ↦ (nodeAt c b i).map ((offsetsOf c)[b]! + i, ·) := by
  refine List.flatMap_congr fun b hb ↦ ?_
  have hb' : b < 63 := List.mem_range.mp ((orderOf_perm c).mem_iff.mp hb)
  rw [allLists_getElem! c hb', rowsOf, zipIdx_map_range, List.filterMap_map]
  rfl

/-- **The uses** are the rows of the blocks with a node. -/
theorem mem_usesOf {p : ℕ} {n : Node} : (p, n) ∈ usesOf c ↔
    ∃ b < 63, ∃ i < 2 ^ varsAt c b, nodeAt c b i = some n ∧ p = (offsetsOf c)[b]! + i := by
  rw [usesOf_eq]
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range, (orderOf_perm c).mem_iff, Option.map_eq_some_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨b, hb, i, hi, n', hn', rfl, rfl⟩
    exact ⟨b, hb, i, hi, hn', rfl⟩
  · rintro ⟨b, hb, i, hi, hn, rfl⟩
    exact ⟨b, hb, i, hi, n, hn, rfl, rfl⟩

/-- **The uses have distinct positions.** -/
theorem usesOf_nodup : ((usesOf c).map Prod.fst).Nodup := by
  rw [usesOf_eq, List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun b _ ↦ ?_, ?_⟩
  · rw [List.map_filterMap]
    refine List.nodup_range.filterMap fun i i' p hp hp' ↦ ?_
    simp only [Option.map_map, Option.mem_def, Option.map_eq_some_iff, Function.comp_apply] at hp hp'
    obtain ⟨_, -, rfl⟩ := hp
    obtain ⟨_, -, h⟩ := hp'
    omega
  · refine List.Pairwise.imp_of_mem (R := (· ≠ ·)) (fun {b b'} hb hb' hne ↦ ?_)
      ((orderOf_perm c).nodup_iff.mpr List.nodup_range)
    have hb63 := List.mem_range.mp ((orderOf_perm c).mem_iff.mp hb)
    have hb63' := List.mem_range.mp ((orderOf_perm c).mem_iff.mp hb')
    intro p hp hp'
    simp only [List.map_filterMap, List.mem_filterMap, List.mem_range, Option.map_map, Function.comp_apply,
      Option.map_eq_some_iff] at hp hp'
    obtain ⟨i, hi, _, -, rfl⟩ := hp
    obtain ⟨i', hi', _, -, h⟩ := hp'
    rcases block_apart c hb63 hb63' hne with h1 | h1 <;> omega

theorem usesOf_lt {u : ℕ × Node} (hu : u ∈ usesOf c) : u.1 < (placed c).2 := by
  obtain ⟨b, hb, i, hi, -, h⟩ := (mem_usesOf c).mp hu
  have := block_end c hb
  omega

instance : Inhabited Node := ⟨.element 0⟩

section Lookup

variable {α β : Type} [BEq α] [LawfulBEq α] (l : List (α × β))

theorem lookup_some_mem {a : α} {b : β} (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => simp only [List.lookup, reduceCtorEq] at h
  | cons e l ih =>
    obtain ⟨k, v⟩ := e
    by_cases hk : a = k
    · subst hk
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      simp only [h, List.mem_cons, true_or]
    · simp only [List.lookup, beq_eq_false_iff_ne.mpr hk] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem lookup_eq_none {a : α} : l.lookup a = none ↔ ∀ e ∈ l, e.1 ≠ a := by
  induction l with
  | nil => simp only [List.lookup, List.not_mem_nil, ne_eq, IsEmpty.forall_iff, implies_true]
  | cons e l ih =>
    obtain ⟨k, v⟩ := e
    by_cases hk : a = k
    · subst hk
      simp only [List.lookup, BEq.rfl, reduceCtorEq, List.mem_cons, ne_eq, forall_eq_or_imp, not_true_eq_false,
        Prod.forall, false_and]
    · simp only [List.lookup, beq_eq_false_iff_ne.mpr hk, ih, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun h ↦ ⟨fun h' ↦ hk h'.symm, h⟩, fun h ↦ h.2⟩

theorem lookup_map_ne {a n : α} (f : α × β → α × β) (hf : ∀ e, (f e).1 = n) (hne : a ≠ n) :
    (l.map fun e ↦ if e.1 == n then f e else e).lookup a = l.lookup a := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨k, v⟩ := e
    by_cases hk : k = n
    · subst hk
      have h1 : (f (k, v)).1 = k := hf _
      rw [List.map_cons, ite_eq_left (by simp only [BEq.rfl])]
      generalize f (k, v) = e' at h1
      obtain ⟨k', v'⟩ := e'
      simp only at h1
      subst h1
      simp only [List.lookup, beq_eq_false_iff_ne.mpr hne]
      exact ih
    · simp only [List.map_cons, beq_eq_false_iff_ne.mpr hk, Bool.false_eq_true, ite_false, List.lookup]
      split <;> simp_all

end Lookup

/-- One step of `chainOf`. -/
def chainStep (state : Array ℕ × List (Node × ℕ × ℕ)) (use : ℕ × Node) : Array ℕ × List (Node × ℕ × ℕ) :=
  match state.2.lookup use.2 with
  | some (first, last) =>
    (state.1.set! last use.1, state.2.map fun e ↦ if e.1 == use.2 then (use.2, first, use.1) else e)
  | none => (state.1, state.2 ++ [(use.2, use.1, use.1)])

theorem chainOf_eq : chainOf c = (usesOf c).foldl chainStep (Array.range (placed c).2, []) := rfl

section Chain

variable (U : List (ℕ × Node)) (N : ℕ)

/-- What `chainStep` keeps after the first `k` uses. It keeps the size of `σ`, the nodes not seen yet, the last use
of each node seen, and `σ` from each use to the next use of its node. -/
def ChainInv (k : ℕ) (state : Array ℕ × List (Node × ℕ × ℕ)) : Prop :=
  state.1.size = N ∧ (∀ n, state.2.lookup n = none → ∀ j < k, U[j]!.2 ≠ n) ∧
    (∀ e ∈ state.2, ∃ j < k, U[j]! = (e.2.2, e.1) ∧ ∀ i, j < i → i < k → U[i]!.2 ≠ e.1) ∧
    ∀ j j', j < j' → j' < k → U[j]!.2 = U[j']!.2 → (∀ i, j < i → i < j' → U[i]!.2 ≠ U[j']!.2) →
      state.1[U[j]!.1]! = U[j']!.1

variable {U N}

theorem chainInv_step (hlt : ∀ j < U.length, U[j]!.1 < N)
    (hinj : ∀ j < U.length, ∀ j' < U.length, U[j]!.1 = U[j']!.1 → j = j') {k : ℕ} (hk : k < U.length)
    {state : Array ℕ × List (Node × ℕ × ℕ)} (h : ChainInv U N k state) :
    ChainInv U N (k + 1) (chainStep state U[k]!) := by
  obtain ⟨hsize, hnone, hends, hpairs⟩ := h
  unfold chainStep
  split
  · next first last hl =>
    obtain ⟨jl, hjl, hjlu, hjll⟩ := hends _ (lookup_some_mem _ hl)
    have hjl1 : U[jl]!.1 = last := by rw [hjlu]
    have hjl2 : U[jl]!.2 = U[k]!.2 := by rw [hjlu]
    refine ⟨by simp [hsize], fun n hn j hj ↦ ?_, fun e he ↦ ?_, fun j j' hjj hj' hn hbt ↦ ?_⟩
    · have hne : n ≠ U[k]!.2 := by
        rintro rfl
        have := (lookup_eq_none _).mp hn (U[k]!.2, first, U[k]!.1)
        simp only [List.mem_map] at this
        exact this ⟨(U[k]!.2, first, last), lookup_some_mem _ hl, by simp⟩ rfl
      rw [lookup_map_ne _ (fun _ ↦ (U[k]!.2, first, U[k]!.1)) (fun _ ↦ rfl) hne] at hn
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact hnone n hn j hj
      · exact fun h ↦ hne h.symm
    · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
      by_cases h0 : e0.1 = U[k]!.2
      · simp only [h0, beq_self_eq_true, ite_true]
        exact ⟨k, Nat.lt_succ_self k, rfl, fun i h1 h2 ↦ absurd h2 (by omega)⟩
      · simp only [beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ite_false]
        obtain ⟨j, hj, hju, hjl'⟩ := hends e0 he0
        refine ⟨j, Nat.lt_succ_of_lt hj, hju, fun i h1 h2 ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2 | rfl
        · exact hjl' i h1 h2
        · exact fun h ↦ h0 h.symm
    · have hj'len : j' < U.length := by omega
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hj' | rfl
      · rw [getElem!_set!, ite_eq_right, hpairs j j' hjj hj' hn hbt]
        rintro ⟨h1, -⟩
        have := hinj jl (by omega) j (by omega) (hjl1.trans h1)
        subst this
        exact hjll j' hjj hj' (hn.symm.trans hjl2) |>.elim
      · have hjjl : j = jl := by
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with h1 | h1
          · exact hbt jl h1 hjl hjl2
          · exact hjll j h1 hjj hn |>.elim
        subst hjjl
        rw [hjl1, getElem!_set!, ite_eq_left ⟨rfl, by rw [hsize, ← hjl1]; exact hlt _ (by omega)⟩]
  · next hl =>
    refine ⟨hsize, fun n hn j hj ↦ ?_, fun e he ↦ ?_, fun j j' hjj hj' hn hbt ↦ ?_⟩
    · have hn' := (lookup_eq_none _).mp hn
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact hnone n ((lookup_eq_none _).mpr fun e he ↦ hn' e (List.mem_append_left _ he)) j hj
      · exact hn' _ (List.mem_append_right _ (List.mem_singleton_self _))
    · rcases List.mem_append.mp he with he' | he'
      · obtain ⟨j, hj, hju, hjl'⟩ := hends e he'
        refine ⟨j, Nat.lt_succ_of_lt hj, hju, fun i h1 h2 ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2 | h2
        · exact hjl' i h1 h2
        · subst h2
          exact fun h ↦ (lookup_eq_none _).mp hl e he' h.symm
      · obtain rfl := List.mem_singleton.mp he'
        exact ⟨k, Nat.lt_succ_self k, rfl, fun i h1 h2 ↦ absurd h2 (by omega)⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hj' | rfl
      · exact hpairs j j' hjj hj' hn hbt
      · exact absurd hn (hnone _ hl j hjj)

theorem chainInv_foldl (hlt : ∀ j < U.length, U[j]!.1 < N)
    (hinj : ∀ j < U.length, ∀ j' < U.length, U[j]!.1 = U[j']!.1 → j = j') :
    ∀ k ≤ U.length, ChainInv U N k ((U.take k).foldl chainStep (Array.range N, []))
  | 0, _ => ⟨by simp, fun _ _ _ h ↦ absurd h (Nat.not_lt_zero _), by simp,
      fun _ _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | k + 1, hk => by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, List.foldl_append,
      List.foldl_cons, List.foldl_nil, ← getElem!_pos U k (by omega)]
    exact chainInv_step hlt hinj (by omega) (chainInv_foldl hlt hinj k (by omega))

end Chain

theorem foldl_set!_getElem! (q : ℕ) : ∀ (L : List (Node × ℕ × ℕ)) (sigma : Array ℕ), (∀ e ∈ L, e.2.2 ≠ q) →
    (L.foldl (fun sigma e ↦ sigma.set! e.2.2 e.2.1) sigma)[q]! = sigma[q]!
  | [], _, _ => rfl
  | e :: L, sigma, h => by
    rw [List.foldl_cons, foldl_set!_getElem! q L _ fun e' he' ↦ h e' (List.mem_cons_of_mem _ he'), getElem!_set!,
      ite_eq_right fun h' ↦ h e List.mem_cons_self h'.1]

/-- **`σ` takes a use to the next use of its node.** -/
theorem sigma_next {j j' : ℕ} (hj' : j' < (usesOf c).length) (hjj : j < j')
    (hn : (usesOf c)[j]!.2 = (usesOf c)[j']!.2)
    (hbt : ∀ i, j < i → i < j' → (usesOf c)[i]!.2 ≠ (usesOf c)[j']!.2) :
    (sigmaOf c)[(usesOf c)[j]!.1]! = (usesOf c)[j']!.1 := by
  set U := usesOf c
  have hmem : ∀ i < U.length, U[i]! ∈ U := fun i hi ↦ by rw [getElem!_pos U i hi]; exact List.getElem_mem hi
  have hlt : ∀ i < U.length, U[i]!.1 < (placed c).2 := fun i hi ↦ usesOf_lt c (hmem i hi)
  have hinj : ∀ i < U.length, ∀ i' < U.length, U[i]!.1 = U[i']!.1 → i = i' := fun i hi i' hi' h ↦ by
    have hnd := usesOf_nodup c
    rw [getElem!_pos U i hi, getElem!_pos U i' hi'] at h
    exact (List.Nodup.getElem_inj_iff hnd (i := i) (j := i') (hi := by simpa only [List.length_map] using hi)
      (hj := by simpa only [List.length_map] using hi')).mp (by simpa only [List.getElem_map] using h)
  obtain ⟨-, -, hends, hpairs⟩ := chainInv_foldl hlt hinj U.length le_rfl
  rw [List.take_length, ← chainOf_eq] at hends hpairs
  unfold sigmaOf
  rw [foldl_set!_getElem!]
  · exact hpairs j j' hjj hj' hn hbt
  · intro e he hq
    obtain ⟨i, hi, hiu, hil⟩ := hends e he
    have hij : i = j := hinj i (by omega) j (by omega) (by rw [hiu, hq])
    subst hij
    exact hil j' hjj hj' (by rw [← hn, hiu])



end Pi1.Proof

end
