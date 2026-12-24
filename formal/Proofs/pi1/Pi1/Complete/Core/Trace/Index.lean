-- New here: the honest trace's address indices are the machine's address search.
module

public import Spec.Pi1.Prover.Trace
public import KeccakVmProofs.Bridge

/-!
# The honest trace's indices

`Spec.Pi1.Prover.traceOf` looks addresses up in a hash map of the powers `g^0 … g^(n − 1)` (`powerIndex (gPowers n)`)
where the machine searches (`Spec.KeccakVm.gLog?`). On at most `2^32` words they agree (`powerIndex_gPowers`): the
powers are distinct (`g` has order `2^64 − 1`, `LeanVM.Parameters.gpow_injOn`).
-/

@[expose] public section

namespace Pi1.Complete.Core.Trace

open LeanVM.Parameters Spec.Pi1.Prover

/-- **The powers**: `gPowers n` is `g^0, …, g^(n − 1)`. -/
theorem gPowers_eq (n : ℕ) : gPowers n = ((List.range n).map (g ^ ·)).toArray := by
  have h : ∀ n, (List.range n).foldl (fun (p : Array K × K) _ ↦ (p.1.push p.2, p.2 * g)) ((#[] : Array K), (1 : K)) =
      (((List.range n).map (g ^ ·)).toArray, g ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, ih]
      simp [pow_succ]
  unfold gPowers
  rw [h]

/-- The first `m` of `n ≥ m` powers of `g` are `gPowers m`. -/
theorem gPowers_extract {m n : ℕ} (h : m ≤ n) : (gPowers n).extract 0 m = gPowers m := by
  rw [gPowers_eq, gPowers_eq]
  apply Array.ext
  · simp; omega
  · intro i h1 h2
    simp at h1 h2 ⊢

/-- A hash map filled by `insert` from a list whose keys are distinct: a key's value is its pair's. -/
theorem foldl_insert_getElem? {α : Type} (key : α → UInt64) (value : α → ℕ) :
    ∀ (L : List α) (m : Std.HashMap UInt64 ℕ) (k : UInt64), (L.map key).Nodup →
      (L.foldl (fun m x ↦ m.insert (key x) (value x)) m)[k]? =
        match L.find? (key · == k) with
        | some x => some (value x)
        | none => m[k]?
  | [], m, k, _ => by simp
  | x :: L, m, k, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.foldl_cons, foldl_insert_getElem? key value L _ k hnd.2, List.find?_cons]
    by_cases hx : key x = k
    · have hn : L.find? (key · == k) = none := by
        rw [List.find?_eq_none]
        intro y hy hk
        exact hnd.1 (hx ▸ (beq_iff_eq.mp hk) ▸ List.mem_map_of_mem hy)
      simp [hn, hx]
    · have : (key x == k) = false := by simpa using hx
      rw [this]
      cases L.find? (key · == k) <;> simp [Std.HashMap.getElem?_insert, hx]

/-- The lanes of the powers `g^0 … g^(n − 1)` are distinct, `n ≤ 2^64 − 1`. -/
theorem nodup_lanes {n : ℕ} (hn : n ≤ 2 ^ 64 - 1) : ((List.range n).map fun i ↦ (g ^ i).lane).Nodup := by
  rw [List.nodup_map_iff_inj_on (List.nodup_range)]
  intro i hi j hj h
  rw [List.mem_range] at hi hj
  have : g ^ i = g ^ j := by cases e1 : g ^ i; cases e2 : g ^ j; simp_all
  exact gpow_injOn (show i < 2 ^ 64 - 1 by omega) (show j < 2 ^ 64 - 1 by omega) this

/-- **The index of the powers** on `2^κ` words, `κ ≤ 32`, is the machine's address search. -/
theorem powerIndex_gPowers {κ : ℕ} (hκ : κ ≤ 32) (a : K) :
    (powerIndex (gPowers (2 ^ κ)))[a.lane]? = Spec.KeccakVm.gLog? κ a := by
  have hb : 2 ^ κ ≤ 2 ^ 64 - 1 :=
    le_trans (Nat.pow_le_pow_right (by norm_num) hκ) (by norm_num)
  unfold powerIndex
  rw [gPowers_eq, ← Array.foldl_toList]
  have hz : ((List.range (2 ^ κ)).map (g ^ ·)).toArray.zipIdx.toList =
      (List.range (2 ^ κ)).map fun i ↦ (g ^ i, i) := by
    apply List.ext_getElem <;> simp
  rw [hz]
  refine (foldl_insert_getElem? (fun p : K × ℕ ↦ p.1.lane) (fun p ↦ p.2) _ ∅ a.lane (by
    rw [List.map_map]; exact nodup_lanes hb)).trans ?_
  have e : Spec.KeccakVm.gLog? κ a = Spec.KeccakVm.findIndex a (2 ^ κ) 0 (g ^ 0) := by rw [pow_zero]; rfl
  rw [e]
  cases hf : List.find? (fun p : K × ℕ ↦ p.1.lane == a.lane) ((List.range (2 ^ κ)).map fun i ↦ (g ^ i, i)) with
  | some p =>
    obtain ⟨hp, hmem⟩ := List.find?_some hf, List.mem_of_find?_eq_some hf
    rw [List.mem_map] at hmem
    obtain ⟨i, hi, rfl⟩ := hmem
    rw [List.mem_range] at hi
    have ha : g ^ i = a := by
      have := beq_iff_eq.mp hp
      cases e1 : g ^ i; cases a; simp_all
    exact (KeccakVmProofs.findIndex_of (show i < 2 ^ 64 - 1 by omega) ha _ 0 (Nat.zero_le _) (by omega)).symm
  | none =>
    simp only [Std.HashMap.getElem?_empty]
    cases h' : Spec.KeccakVm.findIndex a (2 ^ κ) 0 (g ^ 0) with
    | none => rfl
    | some i =>
      obtain ⟨-, h2, h3⟩ := KeccakVmProofs.findIndex_some _ 0 i h'
      have := List.find?_eq_none.mp hf (g ^ i, i) (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)
      simp [h3] at this

end Pi1.Complete.Core.Trace

end

/-- info: 'Pi1.Complete.Core.Trace.powerIndex_gPowers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Trace.powerIndex_gPowers
