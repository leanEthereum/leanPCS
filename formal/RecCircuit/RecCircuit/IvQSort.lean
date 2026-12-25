-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import RecCircuit.Expand
import RecGraph.Values
import Batteries.Tactic.OpenPrivate

open private Array.qpartition.loop Array.qsort.sort from Init.Data.Array.QSort.Basic

/-!
# `Array.qsort` filtering under unique keys, and unique seed in `RecCircuit.expand`

1. `qsort_filter_of_nodup`: for an array `a` whose keys `key : α → ℕ` are pairwise distinct,
   filtering by a key predicate `p` commutes with `Array.qsort (fun x y => key x < key y)`.
2. `expand_unique_seed`: in `expand g = .ok (nodes, map)`, node `0` is `.seed` and no node `id > 0`
   is `.seed`.
-/

namespace RecCircuit

namespace IvSim

/-! ## `Array.qsort` filtering under unique keys -/

private theorem vector_getElem_swap {α : Type} {n : ℕ} (v : Vector α n) (i j k : ℕ)
    (hi : i < n) (hj : j < n) (hk : k < n) :
    (v.swap i j)[k] = if k = i then v[j] else if k = j then v[i] else v[k] := by
  by_cases hki : k = i
  · subst hki
    by_cases hij : k = j
    · subst hij; simp
    · simp
  · by_cases hkj : k = j
    · subst hkj; simp [hki]
    · simp [hki, hkj]

private theorem vector_swap_perm {α : Type} {n : ℕ} (v : Vector α n) (i j : ℕ)
    (hi : i < n) (hj : j < n) : (v.swap i j).toList.Perm v.toList := by
  classical
  rw [List.perm_iff_count]
  intro x
  have hcnt : ∀ (w : Vector α n), w.toList.count x = ((List.range n).filter fun k => decide (w[k]? = some x)).length := by
    intro w
    have hto : w.toList.map some = (List.range n).map fun k => w[k]? := by
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        have hkn : k < n := by simpa using hk1
        simp [hkn]
    have h1 : w.toList.count x = (w.toList.map some).count (some x) := by
      rw [List.count_eq_length_filter, List.count_eq_length_filter, List.filter_map, List.length_map]
      congr 1
    rw [h1, hto, List.count_eq_length_filter, List.filter_map, List.length_map]
    congr 1; apply List.filter_congr; intro k _; dsimp only [Function.comp]; by_cases h : w[k]? = some x <;> simp [h]
  by_cases hij : i = j
  · subst hij
    have heq : v.swap i i = v := by
      ext k hk; rw [vector_getElem_swap v i i k hi hi hk]; split_ifs <;> simp_all
    rw [heq]
  · have hbij : ∀ (L : List ℕ), L.Nodup → (∀ k ∈ L, k < n) → (i ∈ L ↔ j ∈ L) →
        (L.filter fun k => decide ((v.swap i j)[k]? = some x)).length =
          (L.filter fun k => decide (v[k]? = some x)).length := by
      intro L hnd hlt hmem
      have hinv : ∀ k, (fun k => if k = i then j else if k = j then i else k)
          ((fun k => if k = i then j else if k = j then i else k) k) = k := by
        intro k; by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp_all
      have hinj : Function.Injective (fun k => if k = i then j else if k = j then i else k) :=
        Function.LeftInverse.injective (g := fun k => if k = i then j else if k = j then i else k) hinv
      have hnd2 : (L.map fun k => if k = i then j else if k = j then i else k).Nodup :=
        hnd.map hinj
      have hperm : L.Perm (L.map fun k => if k = i then j else if k = j then i else k) :=
        (List.perm_ext_iff_of_nodup hnd hnd2).mpr fun k => by
          simp only [List.mem_map]
          constructor
          · intro hk
            refine ⟨if k = i then j else if k = j then i else k, ?_, hinv k⟩
            by_cases h1 : k = i
            · subst h1; simp [hmem.mp hk]
            · by_cases h2 : k = j
              · subst h2; simp [h1, hmem.mpr hk]
              · simp [h1, h2, hk]
          · rintro ⟨a, ha, rfl⟩
            by_cases h1 : a = i
            · subst h1; simp [hmem.mp ha]
            · by_cases h2 : a = j
              · subst h2; simp [h1, hmem.mpr ha]
              · simp [h1, h2, ha]
      have hfl := (hperm.filter (fun k => decide (v[k]? = some x))).length_eq
      rw [hfl, List.filter_map]
      simp only [List.length_map]
      congr 1
      apply List.filter_congr
      intro k hk
      have hkn := hlt k hk
      simp only [Function.comp, Vector.getElem?_eq_getElem hkn, vector_getElem_swap v i j k hi hj hkn]
      by_cases h1 : k = i
      · subst h1; simp [Vector.getElem?_eq_getElem hj]
      · by_cases h2 : k = j
        · subst h2; simp [h1, Vector.getElem?_eq_getElem hi]
        · simp [h1, h2, Vector.getElem?_eq_getElem hkn]
    rw [hcnt, hcnt]
    exact hbij (List.range n) List.nodup_range (fun _ hk => List.mem_range.mp hk)
      ⟨fun _ => List.mem_range.mpr hj, fun _ => List.mem_range.mpr hi⟩

private theorem qpartition_spec {α : Type} {n : ℕ} (key : α → ℕ)
    (as : Vector α n) (lo hi : ℕ) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) :
    let lt := fun (a b : α) => decide (key a < key b)
    let res := Array.qpartition as lt lo hi w hlo hhi
    let m := res.1.1
    let bs := res.2
    bs.toList.Perm as.toList ∧
    (∀ k (hk : k < n), k < lo ∨ hi < k → bs[k] = as[k]) ∧
    (lo < hi → m < hi) ∧
    (∀ k (hk : k < n), lo ≤ k → k < m → key bs[k] < key (bs[m]'(by have := res.1.2.2; omega))) ∧
    (∀ k (hk : k < n), m < k → k ≤ hi → key (bs[m]'(by have := res.1.2.2; omega)) ≤ key bs[k]) := by
  intro lt
  unfold Array.qpartition
  dsimp only
  set mid := (lo + hi) / 2
  have hmid_lo : lo ≤ mid := by omega
  have hmid_hi : mid ≤ hi := by omega
  have hmid_n : mid < n := by omega
  set a1 := if lt as[mid] as[lo] = true then as.swap lo mid else as
  set a2 := if lt a1[hi] a1[lo] = true then a1.swap lo hi else a1
  set a3 := if lt a2[mid] a2[hi] = true then a2.swap mid hi else a2
  have hstep : ∀ (v : Vector α n) (b : Bool) (x y : ℕ) (hx : x < n) (hy : y < n),
      lo ≤ x → x ≤ hi → lo ≤ y → y ≤ hi →
      (if b = true then v.swap x y else v).toList.Perm v.toList ∧
      ∀ k (hk : k < n), k < lo ∨ hi < k → (if b = true then v.swap x y else v)[k] = v[k] := by
    intro v b x y hx hy hx1 hx2 hy1 hy2
    cases b
    · exact ⟨List.Perm.refl _, fun _ _ _ => rfl⟩
    · refine ⟨vector_swap_perm v x y hx hy, fun k hk hout => ?_⟩
      simp only [↓reduceIte]
      rw [vector_getElem_swap v x y k hx hy hk]
      have h1 : k ≠ x := by omega
      have h2 : k ≠ y := by omega
      simp [h1, h2]
  obtain ⟨hp1, ho1⟩ := hstep as (lt as[mid] as[lo]) lo mid hlo hmid_n (Nat.le_refl _) (by omega) hmid_lo hmid_hi
  obtain ⟨hp2, ho2⟩ := hstep a1 (lt a1[hi] a1[lo]) lo hi hlo hhi (Nat.le_refl _) w (by omega) (Nat.le_refl _)
  obtain ⟨hp3, ho3⟩ := hstep a2 (lt a2[mid] a2[hi]) mid hi hmid_n hhi hmid_lo hmid_hi (by omega) (Nat.le_refl _)
  have ha3_perm : a3.toList.Perm as.toList := hp3.trans (hp2.trans hp1)
  have ha3_out : ∀ k (hk : k < n), k < lo ∨ hi < k → a3[k] = as[k] := fun k hk hout =>
    (ho3 k hk hout).trans ((ho2 k hk hout).trans (ho1 k hk hout))
  have ha3_mid : key a3[hi] ≤ key a3[mid] := by
    dsimp only [a3]
    by_cases hlt : lt a2[mid] a2[hi] = true
    · simp only [hlt, ↓reduceIte]
      rw [vector_getElem_swap a2 mid hi hi hmid_n hhi hhi, vector_getElem_swap a2 mid hi mid hmid_n hhi hmid_n]
      have hlt' : key a2[mid] < key a2[hi] := of_decide_eq_true hlt
      by_cases hmh : hi = mid
      · simp [hmh]
      · simp [hmh]; omega
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
      have hge : ¬ (key a2[mid] < key a2[hi]) := fun h => hlt (decide_eq_true h)
      omega
  set pivot := a3[hi]
  have hLoop : ∀ (rem : ℕ) (v : Vector α n) (i k : ℕ)
      (ilo : lo ≤ i) (ik : i ≤ k) (khi : k ≤ hi),
      hi - k = rem →
      v.toList.Perm a3.toList →
      (∀ t (ht : t < n), t < lo ∨ hi < t → v[t] = a3[t]) →
      v[hi] = pivot →
      (∀ t (ht : t < n), lo ≤ t → t < i → key v[t] < key pivot) →
      (∀ t (ht : t < n), i ≤ t → t < k → key pivot ≤ key v[t]) →
      (lo < hi → (k ≤ mid ∧ key pivot ≤ key v[mid]) ∨ i < k) →
      let res := Array.qpartition.loop lt lo hi hhi pivot v i k ilo ik khi
      res.2.toList.Perm a3.toList ∧
      (∀ t (ht : t < n), t < lo ∨ hi < t → res.2[t] = a3[t]) ∧
      (lo < hi → res.1.1 < hi) ∧
      (∀ t (ht : t < n), lo ≤ t → t < res.1.1 → key res.2[t] < key (res.2[res.1.1]'(by have := res.1.2.2; omega))) ∧
      (∀ t (ht : t < n), res.1.1 < t → t ≤ hi → key (res.2[res.1.1]'(by have := res.1.2.2; omega)) ≤ key res.2[t]) := by
    intro rem
    induction rem with
    | zero =>
      intro v i k ilo ik khi hrem hperm hout hpiv hlt_i hge_ik hstrict
      have hkeq : k = hi := by omega
      dsimp only
      unfold Array.qpartition.loop
      have hnot : ¬ (k < hi) := by omega
      simp only [hnot, ↓reduceDIte]
      have hi_n : i < n := by omega
      refine ⟨(vector_swap_perm v i hi hi_n hhi).trans hperm, ?_, ?_, ?_, ?_⟩
      · intro t ht ht_out
        rw [vector_getElem_swap v i hi t hi_n hhi ht]
        have h1 : t ≠ i := by omega
        have h2 : t ≠ hi := by omega
        simp [h1, h2, hout t ht ht_out]
      · intro hlh
        rcases hstrict hlh with ⟨h1, _⟩ | h2
        · omega
        · omega
      · intro t ht ht1 ht2
        rw [vector_getElem_swap v i hi t hi_n hhi ht, vector_getElem_swap v i hi i hi_n hhi hi_n]
        have h1 : t ≠ i := by omega
        have h2 : t ≠ hi := by omega
        simp only [h1, h2, ↓reduceIte, hpiv]
        exact hlt_i t ht ht1 ht2
      · intro t ht ht1 ht2
        rw [vector_getElem_swap v i hi t hi_n hhi ht, vector_getElem_swap v i hi i hi_n hhi hi_n]
        have h1 : t ≠ i := by omega
        simp only [h1, ↓reduceIte, hpiv]
        by_cases h2 : t = hi
        · subst h2; simp only [↓reduceIte]; exact hge_ik i hi_n (Nat.le_refl _) (by omega)
        · simp only [h2, ↓reduceIte]; exact hge_ik t ht (by omega) (by omega)
    | succ rem ih =>
      intro v i k ilo ik khi hrem hperm hout hpiv hlt_i hge_ik hstrict
      have hk_lt : k < hi := by omega
      have hk_n : k < n := by omega
      have hi_n : i < n := by omega
      dsimp only
      unfold Array.qpartition.loop
      simp only [hk_lt, ↓reduceDIte]
      by_cases hcmp : lt v[k] pivot = true
      · simp only [hcmp, ↓reduceIte]
        have hcmp' : key v[k] < key pivot := of_decide_eq_true hcmp
        refine ih (v.swap i k) (i + 1) (k + 1) (by omega) (by omega) (by omega) (by omega)
          ((vector_swap_perm v i k hi_n hk_n).trans hperm) ?_ ?_ ?_ ?_ ?_
        · intro t ht ht_out
          rw [vector_getElem_swap v i k t hi_n hk_n ht]
          have h1 : t ≠ i := by omega
          have h2 : t ≠ k := by omega
          simp [h1, h2, hout t ht ht_out]
        · rw [vector_getElem_swap v i k hi hi_n hk_n hhi]
          have h1 : hi ≠ i := by omega
          have h2 : hi ≠ k := by omega
          simp [h1, h2, hpiv]
        · intro t ht ht1 ht2
          rw [vector_getElem_swap v i k t hi_n hk_n ht]
          by_cases hti : t = i
          · subst hti; simp [hcmp']
          · have htk : t ≠ k := by omega
            simp [hti, htk]; exact hlt_i t ht ht1 (by omega)
        · intro t ht ht1 ht2
          rw [vector_getElem_swap v i k t hi_n hk_n ht]
          have hti : t ≠ i := by omega
          by_cases htk : t = k
          · subst htk; simp only [hti, ↓reduceIte]; exact hge_ik i hi_n (Nat.le_refl _) (by omega)
          · simp only [hti, htk, ↓reduceIte]; exact hge_ik t ht (by omega) (by omega)
        · intro hlh
          rcases hstrict hlh with ⟨hkm, hmv⟩ | hik
          · left
            have hkm_ne : k ≠ mid := fun h => by subst h; omega
            refine ⟨by omega, ?_⟩
            rw [vector_getElem_swap v i k mid hi_n hk_n hmid_n]
            have hmi : mid ≠ i := by omega
            simp [hmi, Ne.symm hkm_ne, hmv]
          · right; omega
      · simp only [hcmp, Bool.false_eq_true, ↓reduceIte]
        have hge : key pivot ≤ key v[k] := by
          have : ¬ (key v[k] < key pivot) := fun h => hcmp (decide_eq_true h)
          omega
        refine ih v i (k + 1) ilo (by omega) (by omega) (by omega) hperm hout hpiv hlt_i ?_ ?_
        · intro t ht ht1 ht2
          by_cases htk : t = k
          · subst htk; exact hge
          · exact hge_ik t ht ht1 (by omega)
        · intro hlh; right; omega
  obtain ⟨hp, ho, hst, hl, hr⟩ := hLoop (hi - lo) a3 lo lo (Nat.le_refl _) (Nat.le_refl _) w rfl
    (List.Perm.refl _) (fun _ _ _ => rfl) rfl (fun _ _ h1 h2 => by omega) (fun _ _ h1 h2 => by omega)
    (fun hlh => .inl ⟨by omega, ha3_mid⟩)
  exact ⟨hp.trans ha3_perm, fun k hk hout => (ho k hk hout).trans (ha3_out k hk hout), hst, hl, hr⟩

private theorem qsort_sort_spec {α : Type} {n : ℕ} (key : α → ℕ) :
    ∀ (d : ℕ) (as : Vector α n) (lo hi : ℕ) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n),
      hi - lo ≤ d →
      let lt := fun (a b : α) => decide (key a < key b)
      let bs := Array.qsort.sort lt as lo hi w hlo hhi
      bs.toList.Perm as.toList ∧
      (∀ k (hk : k < n), k < lo ∨ hi < k → bs[k] = as[k]) ∧
      (∀ i j (hi' : i < n) (hj' : j < n), lo ≤ i → i < j → j ≤ hi → key bs[i] ≤ key bs[j]) := by
  intro d
  induction d with
  | zero =>
    intro as lo hi w hlo hhi hd
    have heq : lo = hi := by omega
    subst heq
    unfold Array.qsort.sort
    have hnot : ¬ (lo < lo) := Nat.lt_irrefl _
    simp only [hnot, ↓reduceDIte]
    exact ⟨List.Perm.refl _, fun _ _ _ => trivial, fun _ _ _ _ h1 h2 h3 => by omega⟩
  | succ d ih =>
    intro as lo hi w hlo hhi hd
    dsimp only
    unfold Array.qsort.sort
    by_cases h1 : lo < hi
    · simp only [h1, ↓reduceDIte]
      set res := Array.qpartition as (fun a b => decide (key a < key b)) lo hi w hlo hhi
      have hpart := qpartition_spec key as lo hi w hlo hhi
      obtain ⟨hp1, ho1, hm_lt, hlt_m, hge_m⟩ := hpart
      have hnot_ge : ¬ (res.1.1 ≥ hi) := Nat.not_le_of_lt (hm_lt h1)
      have hnot_ge' : ¬ ((Array.qpartition as (fun a b => decide (key a < key b)) lo hi w hlo hhi).1.1 ≥ hi) := hnot_ge
      simp only [hnot_ge', ↓reduceDIte]
      have hm_lo : lo ≤ res.1.1 := res.1.2.1
      have hm_hi : res.1.1 < hi := hm_lt h1
      have hm_n : res.1.1 < n := by omega
      have hmp1_n : res.1.1 + 1 < n := by omega
      set aL := Array.qsort.sort (fun a b => decide (key a < key b)) res.2 lo res.1.1 hm_lo hlo hm_n
      obtain ⟨hpL, hoL, hsL⟩ := ih res.2 lo res.1.1 hm_lo hlo hm_n (by omega)
      set aR := Array.qsort.sort (fun a b => decide (key a < key b)) aL (res.1.1 + 1) hi (by omega) hmp1_n hhi
      obtain ⟨hpR, hoR, hsR⟩ := ih aL (res.1.1 + 1) hi (by omega) hmp1_n hhi (by omega)
      refine ⟨hpR.trans (hpL.trans hp1), ?_, ?_⟩
      · intro k hk hout
        rw [hoR k hk (by omega), hoL k hk (by omega), ho1 k hk hout]
      · -- Every element in `aL[lo..m]` is `≤ key res.2[m]` and every element in `aR[m+1..hi]` is `≥ key res.2[m]`.
        have hsub_perm : ∀ (v1 v2 : Vector α n) (a b : ℕ), a ≤ b → b < n →
            v2.toList.Perm v1.toList →
            (∀ k (hk : k < n), k < a ∨ b < k → v2[k] = v1[k]) →
            ∀ k (hk : k < n), a ≤ k → k ≤ b → ∃ k' : ℕ, ∃ hk' : k' < n, a ≤ k' ∧ k' ≤ b ∧ v2[k] = v1[k'] := by
          intro v1 v2 a b hab hbn hpm hout k hk hka hkb
          have hpref : (v2.toList.take a) = (v1.toList.take a) := by
            apply List.ext_getElem
            · simp [show a ≤ n by omega]
            · intro t ht1 ht2
              have hta : t < a := by simp at ht1; omega
              have htn : t < n := by omega
              simp [hout t htn (.inl hta)]
          have hsuf : (v2.toList.drop (b + 1)) = (v1.toList.drop (b + 1)) := by
            apply List.ext_getElem
            · simp
            · intro t ht1 ht2
              have htn : b + 1 + t < n := by simp at ht1; omega
              simp [hout (b + 1 + t) htn (.inr (by omega))]
          have hsp : ∀ (L : List α), L = L.take a ++ (L.drop a).take (b + 1 - a) ++ L.drop (b + 1) := fun L => by
            have h1' := (List.take_append_drop (b + 1 - a) (L.drop a)).symm
            rw [List.drop_drop, show a + (b + 1 - a) = b + 1 by omega] at h1'
            rw [List.append_assoc, ← h1', List.take_append_drop]
          have hmid_perm : ((v2.toList.drop a).take (b + 1 - a)).Perm ((v1.toList.drop a).take (b + 1 - a)) := by
            have h2 := hsp v2.toList
            have h1' := hsp v1.toList
            rw [h2, h1', hpref, hsuf] at hpm
            exact (List.perm_append_left_iff _).mp ((List.perm_append_right_iff _).mp hpm)
          have hmem : v2[k] ∈ (v2.toList.drop a).take (b + 1 - a) := by
            have hidx : k - a < ((v2.toList.drop a).take (b + 1 - a)).length := by simp; omega
            have hget : ((v2.toList.drop a).take (b + 1 - a))[k - a] = v2[k] := by
              simp [show a + (k - a) = k by omega]
            rw [← hget]; exact List.getElem_mem hidx
          have hmem1 := hmid_perm.subset hmem
          obtain ⟨t, ht, hteq⟩ := List.getElem_of_mem hmem1
          have ht_lt : t < b + 1 - a := by simp at ht; omega
          have htn : a + t < n := by omega
          refine ⟨a + t, htn, by omega, by omega, ?_⟩
          have hg : ((v1.toList.drop a).take (b + 1 - a))[t] = v1[a + t] := by simp
          rw [← hteq, hg]
        intro i j hi' hj' hlo_i hij hj_hi
        by_cases hj_le : j ≤ res.1.1
        · rw [hoR i hi' (.inl (by omega)), hoR j hj' (.inl (by omega))]
          exact hsL i j hi' hj' hlo_i hij hj_le
        · by_cases hi_gt : res.1.1 < i
          · exact hsR i j hi' hj' (by omega) hij hj_hi
          · rw [hoR i hi' (.inl (by omega))]
            obtain ⟨i', hi'n, hi'1, hi'2, hieq⟩ := hsub_perm res.2 aL lo res.1.1 hm_lo hm_n hpL hoL i hi' hlo_i (by omega)
            obtain ⟨j', hj'n, hj'1, hj'2, hjeq⟩ := hsub_perm aL aR (res.1.1 + 1) hi (by omega) hhi hpR hoR j hj' (by omega) hj_hi
            rw [hieq, hjeq, hoL j' hj'n (.inr (by omega))]
            have hle1 : key res.2[i'] ≤ key res.2[res.1.1] := by
              by_cases heq : i' = res.1.1
              · subst heq; exact Nat.le_refl _
              · exact Nat.le_of_lt (hlt_m i' hi'n hi'1 (by dsimp only [res] at hi'2 heq; omega))
            have hle2 : key res.2[res.1.1] ≤ key res.2[j'] := hge_m j' hj'n (by dsimp only [res] at hj'1; omega) hj'2
            exact Nat.le_trans hle1 hle2
    · simp only [h1, ↓reduceDIte]
      exact ⟨List.Perm.refl _, fun _ _ _ => trivial, fun _ _ _ _ h1' h2' h3' => by omega⟩

private theorem list_perm_eq_of_pairwise_lt {α : Type} (key : α → ℕ) :
    ∀ {l1 l2 : List α}, l1.Perm l2 →
      l1.Pairwise (fun a b => key a < key b) →
      l2.Pairwise (fun a b => key a < key b) →
      l1 = l2 := by
  intro l1
  induction l1 with
  | nil => intro l2 hp _ _; exact hp.nil_eq
  | cons x xs ih =>
    intro l2 hp h1 h2
    cases l2 with
    | nil => exact absurd hp.symm.nil_eq.symm (List.cons_ne_nil _ _)
    | cons y ys =>
      rw [List.pairwise_cons] at h1 h2
      have hx_in : x ∈ y :: ys := hp.subset List.mem_cons_self
      have hy_in : y ∈ x :: xs := hp.symm.subset List.mem_cons_self
      have hxy : x = y := by
        rcases List.mem_cons.mp hx_in with hxy | hxys
        · exact hxy
        · rcases List.mem_cons.mp hy_in with hyx | hyxs
          · exact hyx.symm
          · have h1' := h1.1 y hyxs
            have h2' := h2.1 x hxys
            omega
      subst hxy
      congr 1
      exact ih ((List.perm_cons x).mp hp) h1.2 h2.2

/-- Filtering by a key predicate commutes with `Array.qsort` on keys when keys are pairwise distinct. -/
theorem qsort_filter_of_nodup {α : Type} (key : α → ℕ) (a : Array α) (p : ℕ → Bool)
    (hnodup : (a.toList.map key).Nodup) :
    (a.filter fun e => p (key e)).qsort (fun x y => decide (key x < key y)) =
      (a.qsort (fun x y => decide (key x < key y))).filter fun e => p (key e) := by
  have hqsort : ∀ (b : Array α), (b.toList.map key).Nodup →
      let sb := b.qsort (fun x y => decide (key x < key y))
      sb.toList.Perm b.toList ∧ sb.toList.Pairwise (fun x y => key x < key y) := by
    intro b hnd
    unfold Array.qsort
    dsimp only
    by_cases h0 : b.size = 0
    · simp only [h0, ↓reduceDIte]
      have he : b.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using h0)
      rw [he]; exact ⟨List.Perm.refl _, List.Pairwise.nil⟩
    · simp only [h0, ↓reduceDIte]
      have hpos : 0 < b.size := Nat.pos_of_ne_zero h0
      have hspec := qsort_sort_spec key (b.size - 1) b.toVector (min 0 (b.size - 1))
        (max (min 0 (b.size - 1)) (min (b.size - 1) (b.size - 1))) (by omega) (by omega) (by omega) (by omega)
      obtain ⟨hperm, _, hsort⟩ := hspec
      set sb := Array.qsort.sort (fun x y => decide (key x < key y)) b.toVector
        (min 0 (b.size - 1)) (max (min 0 (b.size - 1)) (min (b.size - 1) (b.size - 1))) (by omega) (by omega) (by omega)
      have hperm' : sb.toArray.toList.Perm b.toList := by
        simpa [Vector.toList_toArray] using hperm
      have hnd_s : (sb.toArray.toList.map key).Nodup := (hperm'.map key).nodup_iff.mpr hnd
      refine ⟨hperm', List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_⟩
      have hi' : i < b.size := by simpa using hi
      have hj' : j < b.size := by simpa using hj
      have hle : key sb[i] ≤ key sb[j] := hsort i j hi' hj' (by omega) hij (by omega)
      have hne : key sb[i] ≠ key sb[j] := by
        have hnd' := List.pairwise_iff_getElem.mp hnd_s
        have hne' := hnd' i j (by simpa using hi') (by simpa using hj') hij
        simpa [List.getElem_map] using hne'
      have hgi : sb.toArray.toList[i] = sb[i] := rfl
      have hgj : sb.toArray.toList[j] = sb[j] := rfl
      rw [hgi, hgj]; omega
  obtain ⟨hp1, hpw1⟩ := hqsort a hnodup
  have hnd2 : ((a.filter fun e => p (key e)).toList.map key).Nodup := by
    rw [Array.toList_filter]
    exact hnodup.sublist ((List.filter_sublist).map key)
  obtain ⟨hp2, hpw2⟩ := hqsort (a.filter fun e => p (key e)) hnd2
  apply Array.toList_inj.mp
  rw [Array.toList_filter]
  have hperm_both : ((a.filter fun e => p (key e)).qsort (fun x y => decide (key x < key y))).toList.Perm
      ((a.qsort (fun x y => decide (key x < key y))).toList.filter fun e => p (key e)) := by
    refine hp2.trans ?_
    rw [Array.toList_filter]
    exact hp1.symm.filter _
  exact list_perm_eq_of_pairwise_lt key hperm_both hpw2 (hpw1.filter _)

/-! ## Unique seed in `RecCircuit.expand` -/

private structure SeedUnique (st : RecGraph.RecState) : Prop where
  pos : 0 < st.nodes.size
  zeroSeed : st.nodes.getD 0 default = RecGraph.Node.seed
  idxZero : st.index[RecGraph.Node.seed]? = some 0
  noOther : ∀ i, 0 < i → i < st.nodes.size → st.nodes.getD i default ≠ RecGraph.Node.seed

private theorem seedUnique_start : SeedUnique RecGraph.RecState.start := by
  unfold RecGraph.RecState.start RecGraph.RecState.new
  simp only [Std.HashMap.getElem?_empty, Array.size_empty]
  refine ⟨by decide, by decide, ?_, fun i h1 h2 => by simp at h2; omega⟩
  simp

private theorem seedUnique_new {st : RecGraph.RecState} (h : SeedUnique st) (n : RecGraph.Node) :
    SeedUnique (st.new n).2 := by
  unfold RecGraph.RecState.new
  cases hlk : st.index[n]? with
  | some i => simpa [hlk] using h
  | none =>
    have hne : n ≠ RecGraph.Node.seed := by intro heq; subst heq; rw [h.idxZero] at hlk; cases hlk
    refine ⟨by simp, ?_, ?_, ?_⟩
    · have hz := h.zeroSeed
      simp [Array.getD, h.pos] at hz
      simp [Array.getD, h.pos, Nat.lt_succ_of_lt h.pos, Array.getElem_push_lt, hz]
    · simp only [Std.HashMap.getElem?_insert, beq_iff_eq, hne, ↓reduceIte]
      exact h.idxZero
    · intro i h1 h2
      simp only [Array.size_push] at h2
      by_cases hlt : i < st.nodes.size
      · have hno := h.noOther i h1 hlt
        simp [Array.getD, hlt] at hno
        simp [Array.getD, hlt, Nat.lt_succ_of_lt hlt, Array.getElem_push_lt, hno]
      · have heq : i = st.nodes.size := by omega
        subst heq
        simp [Array.getD, hne]

private theorem seedUnique_constant {st : RecGraph.RecState} (h : SeedUnique st) (x : Primitives.F192) :
    SeedUnique (st.constant x).2 := seedUnique_new h _

private theorem seedUnique_add {st : RecGraph.RecState} (h : SeedUnique st) (a b : ℕ) :
    SeedUnique (st.add a b).2 := by
  unfold RecGraph.RecState.add
  split
  · exact seedUnique_constant h _
  · split
    · exact h
    · split
      · exact h
      · split
        · exact seedUnique_constant h _
        · exact seedUnique_new h _

private theorem seedUnique_mul {st : RecGraph.RecState} (h : SeedUnique st) (a b : ℕ) :
    SeedUnique (st.mul a b).2 := by
  unfold RecGraph.RecState.mul
  split
  · exact seedUnique_constant h _
  · split
    · exact seedUnique_constant h _
    · split
      · exact h
      · split
        · exact h
        · exact seedUnique_new h _

private theorem seedUnique_bits {st : RecGraph.RecState} (h : SeedUnique st) (v s w : ℕ) :
    SeedUnique (st.bits v s w).2 := by
  unfold RecGraph.RecState.bits
  split
  · exact seedUnique_constant h _
  · exact seedUnique_new h _

private theorem seedUnique_sm_bind {α β : Type} {m : SM α} {f : α → SM β}
    (hm : ∀ st, SeedUnique st → SeedUnique (m.run st).2)
    (hf : ∀ a st, SeedUnique st → SeedUnique ((f a).run st).2) :
    ∀ st, SeedUnique st → SeedUnique ((m >>= f).run st).2 :=
  fun st h => hf (m.run st).1 (m.run st).2 (hm st h)

private theorem seedUnique_sm_forIn_list {α β : Type} (xs : List α) (init : β) (f : α → β → SM (ForInStep β))
    (hf : ∀ x b st, SeedUnique st → SeedUnique ((f x b).run st).2) :
    ∀ st, SeedUnique st → SeedUnique ((forIn xs init f).run st).2 := by
  induction xs generalizing init with
  | nil => intro st h; exact h
  | cons x xs ih =>
    intro st h
    rw [List.forIn_cons]
    have h1 := hf x init st h
    simp only [StateT.run, bind, StateT.bind, Pure.pure] at h1 ⊢
    cases hstep : f x init st with
    | mk r s1 =>
      rw [hstep] at h1
      cases r with
      | done b => exact h1
      | yield b => exact ih b s1 h1

private theorem seedUnique_sm_forIn_range {β : Type} (r : Std.Legacy.Range) (init : β) (f : ℕ → β → SM (ForInStep β))
    (hf : ∀ i b st, SeedUnique st → SeedUnique ((f i b).run st).2) :
    ∀ st, SeedUnique st → SeedUnique ((forIn r init f).run st).2 := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact seedUnique_sm_forIn_list _ init f hf

private theorem seedUnique_sm_mapM {α β : Type} (xs : List α) (f : α → SM β)
    (hf : ∀ x st, SeedUnique st → SeedUnique ((f x).run st).2) :
    ∀ st, SeedUnique st → SeedUnique ((xs.mapM f).run st).2 := by
  have hgo : ∀ (ys : List α) (acc : List β) (st : RecGraph.RecState),
      SeedUnique st → SeedUnique ((List.mapM.loop f ys acc).run st).2 := by
    intro ys
    induction ys with
    | nil => intro acc st h; exact h
    | cons y ys ih =>
      intro acc st h
      exact ih (((f y).run st).1 :: acc) ((f y).run st).2 (hf y st h)
  exact fun st h => hgo xs [] st h

private theorem seedUnique_frobeniusM (v : ℕ) (t : ℕ) :
    ∀ st, SeedUnique st → SeedUnique ((frobeniusM symMul v t).run st).2 := by
  induction t generalizing v with
  | zero => intro st h; exact h
  | succ t ih =>
    intro st h
    exact ih (st.mul v v).1 (st.mul v v).2 (seedUnique_mul h v v)

private theorem seedUnique_weightRun (st : RecGraph.RecState) (h : SeedUnique st) (p o m : List ℕ) :
    SeedUnique (weightRun st p o m).2 := by
  unfold weightRun weightSym weightAtM
  refine seedUnique_sm_bind (m := weightGs symAdd symMul symOne p o) ?_ (fun g => ?_) st h
  · unfold weightGs
    refine seedUnique_sm_bind (seedUnique_sm_forIn_range _ _ _ fun k s => ?_) (fun _ _ h' => h')
    have hTail : ∀ (chain : List ℕ), ∀ st', SeedUnique st' → SeedUnique ((do
        let acc ← symOne
        let acc ← forIn (chain.zip o) acc fun x acc => match x with
          | (c, a) => do let s ← symAdd a c; let acc ← symMul acc s; pure (ForInStep.yield acc)
        pure (ForInStep.yield (chain, s.2.push acc))).run st').2 := fun chain =>
      seedUnique_sm_bind (fun _ h' => seedUnique_constant h' 1) fun acc0 =>
        seedUnique_sm_bind (seedUnique_sm_forIn_list _ acc0 _ fun x acc =>
          match x with
          | (c, a) => seedUnique_sm_bind (fun _ h' => seedUnique_add h' a c) fun s =>
              seedUnique_sm_bind (fun _ h' => seedUnique_mul h' acc s) fun _ _ h' => h')
          fun _ _ h' => h'
    by_cases hk : k > 0
    · simp only [hk, ↓reduceIte]
      exact seedUnique_sm_bind (seedUnique_sm_mapM s.1 _ fun c _ h' => seedUnique_mul h' c c) hTail
    · simp only [hk, ↓reduceIte]; exact hTail s.1
  · refine seedUnique_sm_bind (m := forIn m (g, 0) _) (seedUnique_sm_forIn_list m (g, 0) _ fun f s => ?_) (fun _ _ h' => h')
    refine seedUnique_sm_bind (seedUnique_sm_forIn_range _ _ _ fun t s' => ?_) (fun _ _ h' => h')
    have hTail : ∀ (power : ℕ), ∀ st', SeedUnique st' → SeedUnique ((do
        let t' ← symMul power (s'.1.getD (t * (2 * 2 ^ s.2) + 2 ^ s.2) 0)
        let s'' ← symAdd (s'.1.getD (t * (2 * 2 ^ s.2)) 0) t'
        pure (ForInStep.yield (s'.1.set! (t * (2 * 2 ^ s.2)) s'', power))).run st').2 := fun power =>
      seedUnique_sm_bind (fun _ h' => seedUnique_mul h' power _) fun t' =>
        seedUnique_sm_bind (fun _ h' => seedUnique_add h' _ t') fun _ _ h' => h'
    by_cases hk : t * (2 * 2 ^ s.2) > 0
    · simp only [hk, ↓reduceIte]
      exact seedUnique_sm_bind (seedUnique_frobeniusM s'.2 _) hTail
    · simp only [hk, ↓reduceIte]; exact hTail s'.2

private theorem seedUnique_expandNode (kernels : Array (List ℕ)) (map : Array ℕ) {st st' : RecGraph.RecState}
    {i : ℕ} {node : Node} (h : SeedUnique st) (he : expandNode kernels map st node = .ok (i, st')) :
    SeedUnique st' := by
  have ok_snd : ∀ {p : ℕ × RecGraph.RecState}, (pure p : Except String (ℕ × RecGraph.RecState)) = .ok (i, st') → st' = p.2 :=
    fun hp => (congrArg Prod.snd (Except.ok.inj hp)).symm
  unfold expandNode at he
  cases node with
  | const c0 c1 c2 => rw [ok_snd he]; exact seedUnique_constant h _
  | statement _ | input _ _ | seed | hash _ _ _ | low _ | narrow _ | wide _ _ =>
    rw [ok_snd he]; exact seedUnique_new h _
  | add _ _ => rw [ok_snd he]; exact seedUnique_add h _ _
  | mul _ _ => rw [ok_snd he]; exact seedUnique_mul h _ _
  | bits v shift width =>
    dsimp only at he
    cases hca : st.constAt (map.getD v 0) with
    | none => rw [hca] at he; rw [ok_snd he]; exact seedUnique_bits h _ _ _
    | some x =>
      rw [hca] at he; dsimp only at he
      split at he
      · rw [ok_snd he]; exact seedUnique_bits h _ _ _
      · cases he
  | ringWeight k n =>
    dsimp only at he
    split at he
    · rw [ok_snd he]; exact seedUnique_weightRun st h _ _ _
    · cases he

private theorem seedUnique_expandList (kernels : Array (List ℕ)) (ns : List Node)
    {st st' : RecGraph.RecState} {map map' : Array ℕ} (h : SeedUnique st)
    (he : expandList kernels ns (st, map) = .ok (st', map')) : SeedUnique st' := by
  induction ns generalizing st map with
  | nil => simp only [expandList, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at he; rcases he with ⟨rfl, _⟩; exact h
  | cons n ns ih =>
    unfold expandList at he
    cases h1 : expandNode kernels map st n with
    | error e => rw [h1] at he; cases he
    | ok p =>
      simp only [h1, bind, Except.bind] at he
      exact ih (seedUnique_expandNode kernels map h h1) he

/-- In `expand g = .ok (nodes, map)`, node `0` is `.seed` and every node `id > 0` is not `.seed`. -/
theorem expand_unique_seed {g : Graph} {nodes : Array Node} {map : Array ℕ}
    (he : expand g = .ok (nodes, map)) :
    0 < nodes.size ∧ nodes.getD 0 default = .seed ∧
      ∀ id, 0 < id → id < nodes.size → nodes.getD id default ≠ .seed := by
  unfold expand at he
  split at he
  · cases he
  · cases hl : expandList g.kernels g.nodes.toList (RecGraph.RecState.start, #[]) with
    | error _ => simp [hl] at he
    | ok p =>
      simp only [hl, bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at he
      rcases he with ⟨rfl, rfl⟩
      have hu := seedUnique_expandList g.kernels g.nodes.toList seedUnique_start hl
      refine ⟨by simpa using hu.pos, ?_, ?_⟩
      · have h0 : p.1.nodes.getD 0 default = RecGraph.Node.seed := hu.zeroSeed
        simp [Array.getD, hu.pos] at h0
        simp [Array.getD, hu.pos, h0, ofRGNode]
      · intro id h1 h2
        have h2' : id < p.1.nodes.size := by simpa using h2
        have hne := hu.noOther id h1 h2'
        simp [Array.getD, h2'] at hne
        simp [Array.getD, h2']
        intro hEq
        have := congrArg toRGNode hEq
        rw [toRG_ofRG] at this
        exact hne this

end IvSim

end RecCircuit
