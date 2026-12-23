-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Rate.Defs
public import Pi1.Graph.Bytes

/-!
# Counting rate blocks by their challenges

A wide draw of `count ≤ 5` challenges reads them from disjoint 24-byte windows of the rate, bytes `8 + 24 k` to
`32 + 24 k` (`chalAtRate`), each read as a scalar of `E` injectively (`Pi1.Graph.scalarBytes_scalarOfBytes`). So a
rate block is its challenges and its other `136 − 24 count` bytes, and **`card_chals_le`**: the rate blocks whose
challenges fall in a set of `c` tuples are at most `c · 2^(1088 − 192 count)`. With `freshRate_le`, a wide draw falls
in a set of `c` tuples of `E^count` with probability at most `Q · c · 2^(1088 − 192 count) / 2^1088 + Q²/2^508`,
`Q · c / 2^(192 count)` up to the collision term.
-/

@[expose] public section

/- The enumerations of the byte vectors must never be unfolded by unification. -/
attribute [local irreducible] instFintypeVector

namespace Pi1.Sound.Rate

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.RpmVcv LeanPcs

/-- The challenges of a wide draw of `count`, read off a rate block. -/
def chalsOf (count : ℕ) (a : RateAns) : List E := (List.range count).map (chalAtRate a)

/-- The 24-byte window challenge `k` is read from. -/
def window (L : Bytes) (k : ℕ) : Bytes := (L.drop (8 + 24 * k)).take 24

/-- The bytes of a rate block outside the windows of `count` challenges: bytes `0 … 7`, then from `8 + 24 count`. -/
def restOf (count : ℕ) (a : RateAns) : Vector UInt8 (136 - 24 * count) :=
  Vector.ofFn fun j ↦ ((rateOf a)[if j.val < 8 then j.val else j.val + 24 * count]?).getD 0

/-- **A list of 136 bytes is its first 8 bytes, its windows and its bytes past them.** -/
theorem eq_of_windows {count : ℕ} {L L' : Bytes}
    (h0 : ∀ i < 8, L[i]? = L'[i]?) (h1 : ∀ i, 8 + 24 * count ≤ i → L[i]? = L'[i]?)
    (hw : ∀ k < count, window L k = window L' k) : L = L' := by
  refine List.ext_getElem? fun i ↦ ?_
  by_cases ha : i < 8
  · exact h0 i ha
  by_cases hb : 8 + 24 * count ≤ i
  · exact h1 i hb
  have hk : (i - 8) / 24 < count := by omega
  have e := congrArg (·[(i - 8) % 24]?) (hw _ hk)
  simp only [window, List.getElem?_take, List.getElem?_drop, show (i - 8) % 24 < 24 from Nat.mod_lt _ (by omega),
    ↓reduceIte] at e
  have hi : 8 + 24 * ((i - 8) / 24) + (i - 8) % 24 = i := by omega
  rwa [hi] at e

theorem length_window {L : Bytes} (hL : L.length = 136) {k : ℕ} (hk : k < 5) : (window L k).length = 24 := by
  simp only [window, List.length_take, List.length_drop, hL]
  omega

/-- A rate block is its 136 bytes. -/
theorem rateOf_injective : Function.Injective rateOf := by
  intro a a' h
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
  exact Prod.ext (Vector.toList_inj.mp h1) (Vector.toList_inj.mp h2)

/-- **A rate block is its challenges and its other bytes.** -/
theorem chalsOf_restOf_injective {count : ℕ} (hc : count ≤ 5) :
    Function.Injective fun a ↦ (chalsOf count a, restOf count a) := by
  intro a a' h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hch, hrest⟩ := h
  apply rateOf_injective
  have hL := length_rateOf a
  have hL' := length_rateOf a'
  have hr : ∀ j < 136 - 24 * count, ((rateOf a)[if j < 8 then j else j + 24 * count]?).getD 0 =
      ((rateOf a')[if j < 8 then j else j + 24 * count]?).getD 0 := fun j hj ↦ by
    have := congrArg (·[j]'hj) hrest
    simpa [restOf] using this
  have hidx : ∀ i < 136, ((rateOf a)[i]?).getD 0 = ((rateOf a')[i]?).getD 0 → (rateOf a)[i]? = (rateOf a')[i]? :=
    fun i hi he ↦ by
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at he ⊢
      simpa using he
  refine eq_of_windows (count := count) (fun i hi ↦ ?_) (fun i hi ↦ ?_) (fun k hk ↦ ?_)
  · refine hidx i (by omega) ?_
    have := hr i (by omega)
    simpa [hi] using this
  · by_cases hi' : i < 136
    · refine hidx i hi' ?_
      have := hr (i - 24 * count) (by omega)
      simpa only [show ¬ (i - 24 * count < 8) from by omega, ↓reduceIte,
        show i - 24 * count + 24 * count = i from by omega] using this
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · have e : chalAtRate a k = chalAtRate a' k := by
      have := congrArg (·[k]?) hch
      simpa [chalsOf, List.getElem?_map, List.getElem?_range hk] using this
    have hw : ∀ b : RateAns, window (rateOf b) k = Spec.Pi1.scalarBytes (chalAtRate b k) := fun b ↦
      (Pi1.Graph.scalarBytes_scalarOfBytes (length_window (length_rateOf b) (by omega))).symm
    rw [hw, hw, e]

open Classical in
/-- **The rate blocks whose `count ≤ 5` challenges fall in a set of `c` tuples are at most
`c · 2^(1088 − 192 count)`.** -/
theorem card_chals_le {count : ℕ} (hc : count ≤ 5) (S : Finset (List E)) :
    (Finset.univ.filter fun a : RateAns ↦ chalsOf count a ∈ S).card ≤ S.card * 2 ^ (1088 - 192 * count) := by
  calc _ ≤ (S ×ˢ (Finset.univ : Finset (Vector UInt8 (136 - 24 * count)))).card :=
        Finset.card_le_card_of_injOn (fun a ↦ (chalsOf count a, restOf count a))
          (fun a ha ↦ Finset.mem_coe.mpr (Finset.mem_product.mpr
            ⟨(Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2, Finset.mem_univ _⟩))
          (fun a _ a' _ h ↦ chalsOf_restOf_injective hc h)
    _ = S.card * 2 ^ (1088 - 192 * count) := by
        rw [Finset.card_product, Finset.card_univ, Common.card_vector_uInt8, show (256 : ℕ) = 2 ^ 8 from rfl,
          ← pow_mul, show 8 * (136 - 24 * count) = 1088 - 192 * count by omega]

end Pi1.Sound.Rate

/-- info: 'Pi1.Sound.Rate.card_chals_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.Rate.card_chals_le

end
