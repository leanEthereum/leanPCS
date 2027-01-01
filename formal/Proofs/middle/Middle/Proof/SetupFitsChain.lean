module

public import Middle.Proof.WitnessChain

/-!
# `σ` permutes the positions

`σ` takes the last use of each node to its first use (`sigma_last`), by an invariant of the steps that build it beyond
`ChainInv` (`FirstInv`), and fixes each word that no use has (`sigma_unused`). With `sigma_next` it maps the uses to
uses injectively (`sigma_use_inj`), so it permutes each finite set of words below the end that holds the uses
(**`sigma_bijOn`**).
-/

open LeanPCS

@[expose] public section

namespace Middle.Proof

open Spec.Middle Middle.Statement
open LeanPCS.Spec.VerifierCircuit (Circuit)

section Chain

variable (U : List (ℕ × Node)) (N : ℕ)

/-- What `chainStep` keeps beyond `ChainInv` after the first `k` uses. The entry of each node seen holds its first
use, and `σ` fixes each word below `N` that no use has. -/
def FirstInv (k : ℕ) (state : Array ℕ × List (Node × ℕ × ℕ)) : Prop :=
  (∀ e ∈ state.2, ∃ j < k, U[j]! = (e.2.1, e.1) ∧ ∀ i < j, U[i]!.2 ≠ e.1) ∧
    ∀ q < N, (∀ j < U.length, U[j]!.1 ≠ q) → state.1[q]! = q

variable {U N}

theorem firstInv_step {k : ℕ} (hk : k < U.length) {state : Array ℕ × List (Node × ℕ × ℕ)}
    (hc : ChainInv U N k state) (h : FirstInv U N k state) : FirstInv U N (k + 1) (chainStep state U[k]!) := by
  obtain ⟨-, hnone, hends, -⟩ := hc
  obtain ⟨hfirst, hfix⟩ := h
  unfold chainStep
  split
  · next first last hl =>
    refine ⟨fun e he ↦ ?_, fun q hq hu ↦ ?_⟩
    · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
      by_cases h0 : e0.1 = U[k]!.2
      · simp only [h0, beq_self_eq_true, ite_true]
        obtain ⟨j, hj, hju, hjf⟩ := hfirst _ (lookup_some_mem _ hl)
        exact ⟨j, by omega, hju, hjf⟩
      · simp only [beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ite_false]
        obtain ⟨j, hj, hju, hjf⟩ := hfirst e0 he0
        exact ⟨j, by omega, hju, hjf⟩
    · obtain ⟨jl, hjl, hjlu, -⟩ := hends _ (lookup_some_mem _ hl)
      have hne : last ≠ q := fun h' ↦ hu jl (by omega) (by rw [hjlu, h'])
      rw [getElem!_set!, ite_eq_right fun h' ↦ hne h'.1]
      exact hfix q hq hu
  · next hl =>
    refine ⟨fun e he ↦ ?_, hfix⟩
    rcases List.mem_append.mp he with he | he
    · obtain ⟨j, hj, hju, hjf⟩ := hfirst e he
      exact ⟨j, by omega, hju, hjf⟩
    · obtain rfl := List.mem_singleton.mp he
      exact ⟨k, by omega, rfl, fun i hi ↦ hnone _ hl i hi⟩

theorem firstInv_foldl (hlt : ∀ j < U.length, U[j]!.1 < N)
    (hinj : ∀ j < U.length, ∀ j' < U.length, U[j]!.1 = U[j']!.1 → j = j') :
    ∀ k ≤ U.length, FirstInv U N k ((U.take k).foldl chainStep (Array.range N, []))
  | 0, _ => ⟨fun e he ↦ by simp only [List.take_zero, List.foldl_nil, List.not_mem_nil] at he, fun q hq _ ↦ by
      rw [List.take_zero, List.foldl_nil, getElem!_pos _ q (by simpa only [Array.size_range] using hq),
        Array.getElem_range]⟩
  | k + 1, hk => by
    have h := chainInv_foldl hlt hinj k (by omega)
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, List.foldl_append,
      List.foldl_cons, List.foldl_nil, ← getElem!_pos U k (by omega)]
    exact firstInv_step (by omega) h (firstInv_foldl hlt hinj k (by omega))

end Chain

/-- A fold of writes whose writes at `q` all write `v` gives `v` at `q`. -/
theorem foldl_set!_last {q v : ℕ} : ∀ (L : List (Node × ℕ × ℕ)) (sigma : Array ℕ), q < sigma.size →
    (∀ e ∈ L, e.2.2 = q → e.2.1 = v) → (∃ e ∈ L, e.2.2 = q) →
    (L.foldl (fun sigma e ↦ sigma.set! e.2.2 e.2.1) sigma)[q]! = v
  | [], _, _, _, h => by simp only [List.not_mem_nil, false_and, exists_false] at h
  | e :: L, sigma, hq, hv, h => by
    rw [List.foldl_cons]
    by_cases hL : ∃ e' ∈ L, e'.2.2 = q
    · exact foldl_set!_last L _ (by simpa only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds] using hq)
        (fun e' he' ↦ hv e' (List.mem_cons_of_mem _ he')) hL
    · have he : e.2.2 = q := by
        obtain ⟨e', he', hq'⟩ := h
        rcases List.mem_cons.mp he' with rfl | he'
        · exact hq'
        · exact absurd ⟨e', he', hq'⟩ hL
      rw [foldl_set!_getElem! q L _ fun e' he' hq' ↦ hL ⟨e', he', hq'⟩, getElem!_set!, ite_eq_left ⟨he, he ▸ hq⟩]
      exact hv e List.mem_cons_self he

/-! ## `σ` of the setup -/

variable (c : Circuit)

theorem uses_lt : ∀ j < (usesOf c).length, (usesOf c)[j]!.1 < (placed c).2 := fun j hj ↦
  usesOf_lt c (by rw [getElem!_pos _ j hj]; exact List.getElem_mem hj)

theorem uses_inj : ∀ j < (usesOf c).length, ∀ j' < (usesOf c).length, (usesOf c)[j]!.1 = (usesOf c)[j']!.1 →
    j = j' := fun j hj j' hj' h ↦ by
  rw [getElem!_pos _ j hj, getElem!_pos _ j' hj'] at h
  exact (List.Nodup.getElem_inj_iff (usesOf_nodup c) (hi := by simpa only [List.length_map] using hj)
    (hj := by simpa only [List.length_map] using hj')).mp (by simpa only [List.getElem_map] using h)

/-- **`σ` takes the last use of a node to its first use.** -/
theorem sigma_last {j j0 : ℕ} (hj : j < (usesOf c).length)
    (hlast : ∀ i, j < i → i < (usesOf c).length → (usesOf c)[i]!.2 ≠ (usesOf c)[j]!.2)
    (hj0 : (usesOf c)[j0]!.2 = (usesOf c)[j]!.2) (hfirst : ∀ i < j0, (usesOf c)[i]!.2 ≠ (usesOf c)[j]!.2) :
    (sigmaOf c)[(usesOf c)[j]!.1]! = (usesOf c)[j0]!.1 := by
  set U := usesOf c
  obtain ⟨hsize, hnone, hends, -⟩ := chainInv_foldl (uses_lt c) (uses_inj c) U.length le_rfl
  obtain ⟨hfirsts, -⟩ := firstInv_foldl (uses_lt c) (uses_inj c) U.length le_rfl
  rw [List.take_length, ← chainOf_eq] at hsize hnone hends hfirsts
  obtain ⟨⟨first, last⟩, hl⟩ : ∃ fl, (chainOf c).2.lookup U[j]!.2 = some fl :=
    Option.ne_none_iff_exists'.mp fun h ↦ hnone _ h j hj rfl
  unfold sigmaOf
  refine foldl_set!_last _ _ (by rw [hsize]; exact uses_lt c j hj) (fun e he hq ↦ ?_) ⟨_, lookup_some_mem _ hl, ?_⟩
  · obtain ⟨i, hi, hiu, -⟩ := hends e he
    have hij : i = j := uses_inj c i (by omega) j hj (by rw [hiu, hq])
    subst hij
    obtain ⟨i0, -, hi0u, hi0f⟩ := hfirsts e he
    have he1 : e.1 = U[i]!.2 := by rw [hiu]
    have : i0 = j0 := by
      rcases lt_trichotomy i0 j0 with h | h | h
      · exact absurd (by rw [hi0u, he1]) (hfirst i0 h)
      · exact h
      · exact absurd (by rw [hj0, he1]) (hi0f j0 h)
    rw [← this, hi0u]
  · obtain ⟨i, hi, hiu, hil⟩ := hends _ (lookup_some_mem _ hl)
    have : i = j := by
      rcases lt_trichotomy i j with h | h | h
      · exact absurd rfl (hil j h hj)
      · exact h
      · exact absurd (by rw [hiu]) (hlast i h hi)
    show last = U[j]!.1
    rw [← this, hiu]

/-- **`σ` fixes each word that no use has.** -/
theorem sigma_unused {q : ℕ} (hq : q < (placed c).2) (hu : ∀ j < (usesOf c).length, (usesOf c)[j]!.1 ≠ q) :
    (sigmaOf c)[q]! = q := by
  obtain ⟨-, -, hends, -⟩ := chainInv_foldl (uses_lt c) (uses_inj c) (usesOf c).length le_rfl
  obtain ⟨-, hfix⟩ := firstInv_foldl (uses_lt c) (uses_inj c) (usesOf c).length le_rfl
  rw [List.take_length, ← chainOf_eq] at hends hfix
  unfold sigmaOf
  rw [foldl_set!_getElem! q _ _ fun e he hq' ↦ ?_]
  · exact hfix q hq hu
  · obtain ⟨i, hi, hiu, -⟩ := hends e he
    exact hu i hi (by rw [hiu]; exact hq')

/-- Use `t` follows use `j` in the cycle of their node. It is the next use, or the first when `j` is the last. -/
def NextUse (U : List (ℕ × Node)) (j t : ℕ) : Prop :=
  (j < t ∧ ∀ i, j < i → i < t → U[i]!.2 ≠ U[j]!.2) ∨
    ((∀ i, j < i → i < U.length → U[i]!.2 ≠ U[j]!.2) ∧ ∀ i < t, U[i]!.2 ≠ U[j]!.2)

/-- **`σ` takes a use to the use after it** in the cycle of its node. -/
theorem sigma_use {j : ℕ} (hj : j < (usesOf c).length) : ∃ t < (usesOf c).length,
    (usesOf c)[t]!.2 = (usesOf c)[j]!.2 ∧ (sigmaOf c)[(usesOf c)[j]!.1]! = (usesOf c)[t]!.1 ∧
      NextUse (usesOf c) j t := by
  classical
  set U := usesOf c
  by_cases hnext : ∃ t, j < t ∧ t < U.length ∧ U[t]!.2 = U[j]!.2
  · obtain ⟨h1, h2, h3⟩ := Nat.find_spec hnext
    have hmin : ∀ i, j < i → i < Nat.find hnext → U[i]!.2 ≠ U[j]!.2 :=
      fun i hi1 hi2 hi3 ↦ Nat.find_min hnext hi2 ⟨hi1, by omega, hi3⟩
    exact ⟨_, h2, h3, sigma_next c h2 h1 h3.symm (fun i hi1 hi2 ↦ by rw [h3]; exact hmin i hi1 hi2),
      Or.inl ⟨h1, hmin⟩⟩
  · have hex : ∃ t : ℕ, U[t]!.2 = U[j]!.2 := ⟨j, rfl⟩
    have hlast : ∀ i, j < i → i < U.length → U[i]!.2 ≠ U[j]!.2 := fun i h1 h2 h3 ↦ hnext ⟨i, h1, h2, h3⟩
    have hmin : ∀ i < Nat.find hex, U[i]!.2 ≠ U[j]!.2 := fun i hi ↦ Nat.find_min hex hi
    exact ⟨_, lt_of_le_of_lt (Nat.find_min' hex rfl) hj, Nat.find_spec hex,
      sigma_last c hj hlast (Nat.find_spec hex) hmin, Or.inr ⟨hlast, hmin⟩⟩

theorem nextUse_lt {U : List (ℕ × Node)} {j k t : ℕ} (hjk : j < k) (hk : k < U.length) (hn : U[j]!.2 = U[k]!.2)
    (hj : NextUse U j t) (hk' : NextUse U k t) : False := by
  rcases hj with ⟨h1, h2⟩ | ⟨h1, -⟩
  · rcases hk' with ⟨h1', -⟩ | ⟨-, h2'⟩
    · exact h2 k hjk h1' hn.symm
    · exact h2' j h1 hn
  · exact h1 k hjk hk hn.symm

theorem sigma_use_inj {j k : ℕ} (hj : j < (usesOf c).length) (hk : k < (usesOf c).length)
    (h : (sigmaOf c)[(usesOf c)[j]!.1]! = (sigmaOf c)[(usesOf c)[k]!.1]!) : j = k := by
  obtain ⟨t, ht, htn, hσ, hcase⟩ := sigma_use c hj
  obtain ⟨t', ht', htn', hσ', hcase'⟩ := sigma_use c hk
  obtain rfl : t = t' := uses_inj c t ht t' ht' (by rw [← hσ, ← hσ', h])
  have hn : (usesOf c)[j]!.2 = (usesOf c)[k]!.2 := htn.symm.trans htn'
  rcases lt_trichotomy j k with hjk | hjk | hjk
  · exact (nextUse_lt hjk hk hn hcase hcase').elim
  · exact hjk
  · exact (nextUse_lt hjk hj hn.symm hcase' hcase).elim

/-- **`σ` permutes each finite set of words below the end that holds the uses.** -/
theorem sigma_bijOn {P : Set ℕ} (hP : P.Finite) (hlt : ∀ p ∈ P, p < (placed c).2)
    (huse : ∀ j < (usesOf c).length, (usesOf c)[j]!.1 ∈ P) : Set.BijOn (fun p ↦ (sigmaOf c)[p]!) P P := by
  set U := usesOf c
  refine (hP.injOn_iff_bijOn_of_mapsTo fun p hp ↦ ?_).mp fun p hp q hq h ↦ ?_
  · by_cases hu : ∃ j < U.length, U[j]!.1 = p
    · obtain ⟨j, hj, rfl⟩ := hu
      obtain ⟨t, ht, -, hσ, -⟩ := sigma_use c hj
      rw [hσ]
      exact huse t ht
    · rw [sigma_unused c (hlt p hp) fun j hj h ↦ hu ⟨j, hj, h⟩]
      exact hp
  · have hσ (r : ℕ) (hr : r ∈ P) (hu : ¬ ∃ j < U.length, U[j]!.1 = r) : (sigmaOf c)[r]! = r :=
      sigma_unused c (hlt r hr) fun j hj h ↦ hu ⟨j, hj, h⟩
    have hmix (j : ℕ) (hj : j < U.length) (r : ℕ) (hr : r ∈ P) (hu : ¬ ∃ k < U.length, U[k]!.1 = r)
        (h : (sigmaOf c)[U[j]!.1]! = (sigmaOf c)[r]!) : False := by
      obtain ⟨t, ht, -, hσt, -⟩ := sigma_use c hj
      rw [hσ r hr hu, hσt] at h
      exact hu ⟨t, ht, h⟩
    by_cases hu : ∃ j < U.length, U[j]!.1 = p <;> by_cases hv : ∃ k < U.length, U[k]!.1 = q
    · obtain ⟨j, hj, rfl⟩ := hu
      obtain ⟨k, hk, rfl⟩ := hv
      rw [sigma_use_inj c hj hk h]
    · obtain ⟨j, hj, rfl⟩ := hu
      exact (hmix j hj q hq hv h).elim
    · obtain ⟨k, hk, rfl⟩ := hv
      exact (hmix k hk p hp hu h.symm).elim
    · rwa [hσ p hp hu, hσ q hq hv] at h

end Middle.Proof

end
