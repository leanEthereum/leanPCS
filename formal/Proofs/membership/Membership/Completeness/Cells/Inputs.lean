-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Membership.F0.Deployed

@[expose] public section

/-!
# A witness's input bits

* `inputs_x`, `inputs_level`: the bits `membershipInputs` lays out, `x`'s `256`, then each level's sibling's `320`
  and its direction; `membershipInputs_length`: `10528` bits;
* **`secretOfBits_inputs`**: the secret those bits spell (`PcsCircuit.secretOfBits`) is the witness, for a witness of
  a statement; `secretOfBits_congr`: it reads only the first `10528` bits;
* `secret_y`, `secret_root`: that secret's `y` and root are the statement's.
-/

namespace Membership.Completeness.Honest

open Spec.Membership Membership.F0

/-- Entry `t < n` of `(List.range n).map f` is `f t`. -/
theorem mapRange_getD {α : Type} (f : ℕ → α) (n t : ℕ) (d : α) (ht : t < n) :
    ((List.range n).map f).getD t d = f t := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht]
  rfl

theorem bitsOf_length (n : ℕ) (bytes : Spec.Bytes) : (Spec.Membership.bitsOfBytes n bytes).length = 8 * n := by
  simp [Spec.Membership.bitsOfBytes]

theorem bitsOf_getD (n : ℕ) (bytes : Spec.Bytes) (t : ℕ) (ht : t < 8 * n) :
    (Spec.Membership.bitsOfBytes n bytes).getD t false = (bytes.getD (t / 8) 0).toNat.testBit (t % 8) := by
  unfold Spec.Membership.bitsOfBytes
  rw [mapRange_getD _ _ _ _ ht, Bool.eq_iff_iff, decide_eq_true_iff]
  exact ChiBridge.u8_bit _ _ (Nat.mod_lt _ (by norm_num))

theorem length_flatMap_range (g : ℕ → List Bool) (m : ℕ) (hg : ∀ j, (g j).length = m) :
    ∀ n, ((List.range n).flatMap g).length = m * n
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, length_flatMap_range g m hg n]
    simp [hg]
    ring

theorem getD_flatMap_range (g : ℕ → List Bool) (m : ℕ) (hg : ∀ j, (g j).length = m) :
    ∀ n i t, i < n → t < m → ((List.range n).flatMap g).getD (m * i + t) false = (g i).getD t false
  | 0, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, t, hi, ht => by
    rw [List.range_succ, List.flatMap_append]
    have hl := length_flatMap_range g m hg n
    rcases Nat.lt_or_ge i n with hin | hin
    · rw [List.getD_append _ _ _ _ (by rw [hl]; nlinarith)]
      exact getD_flatMap_range g m hg n i t hin ht
    · have hi' : i = n := by omega
      subst hi'
      rw [List.getD_append_right _ _ _ _ (by rw [hl]; omega), hl]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      congr 1
      omega

/-- A witness lays out `10528` input bits. -/
theorem membershipInputs_length (w : Witness) : (membershipInputs w).length = 10528 := by
  unfold membershipInputs
  rw [List.length_append, bitsOf_length,
    length_flatMap_range _ 321 (fun j => by simp [bitsOf_length]) depth]
  rfl

theorem inputs_x (w : Witness) (t : ℕ) (ht : t < 256) :
    (membershipInputs w).getD t false = (w.x.getD (t / 8) 0).toNat.testBit (t % 8) := by
  unfold membershipInputs
  rw [List.getD_append _ _ _ _ (by rw [bitsOf_length]; omega), bitsOf_getD _ _ _ (by omega)]

theorem inputs_level (w : Witness) (i t : ℕ) (hi : i < 32) (ht : t < 321) :
    (membershipInputs w).getD (256 + 321 * i + t) false =
      (Spec.Membership.bitsOfBytes 40 (w.siblings.getD i []) ++ [w.directions.testBit i]).getD t false := by
  unfold membershipInputs
  rw [List.getD_append_right _ _ _ _ (by rw [bitsOf_length]; omega), bitsOf_length,
    show 256 + 321 * i + t - 8 * 32 = 321 * i + t by omega]
  exact getD_flatMap_range _ 321 (fun j => by simp [bitsOf_length]) depth i t hi ht

theorem byteOfBits_testBit_self (b : UInt8) : PcsCircuit.byteOfBits (fun t => b.toNat.testBit t) = b := by
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < 8
  · rw [PcsCircuit.byteOfBits_testBit _ _ ht]
  · have h1 : (PcsCircuit.byteOfBits fun t => b.toNat.testBit t).toNat < 2 ^ 8 := UInt8.toNat_lt _
    have h2 : b.toNat < 2 ^ 8 := UInt8.toNat_lt _
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-- The `n` bytes whose bits are a list's own are the list. -/
theorem bytesOfBits_eq {n : ℕ} (b : Spec.Bytes) (hb : b.length = n) (f : ℕ → Bool)
    (hf : ∀ t < 8 * n, f t = (b.getD (t / 8) 0).toNat.testBit (t % 8)) : PcsCircuit.bytesOfBits n f = b := by
  unfold PcsCircuit.bytesOfBits
  apply List.ext_getElem (by simp [hb])
  intro p h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range]
  rw [ChiBridge.byteOfBits_congr (g := fun t => (b.getD p 0).toNat.testBit t) fun t ht => by
    rw [hf _ (by omega), show (8 * p + t) / 8 = p by omega, show (8 * p + t) % 8 = t by omega]]
  rw [byteOfBits_testBit_self, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rfl

/-- **The secret a witness's input bits spell is the witness**, for a witness of a statement. -/
theorem secretOfBits_inputs {st : Statement} {w : Witness} (h : Relation st w) :
    PcsCircuit.secretOfBits (fun k => (membershipInputs w).getD k false) = ⟨w.x, w.siblings, w.directions⟩ := by
  obtain ⟨hx, hs, hs32, hd, -, -⟩ := h
  have ex : PcsCircuit.bytesOfBits 32 (fun k => (membershipInputs w).getD k false) = w.x :=
    bytesOfBits_eq _ hx _ fun t ht => inputs_x w t ht
  have es : (List.range PcsCircuit.depth).map (fun i => PcsCircuit.bytesOfBits 40 fun j =>
      (membershipInputs w).getD (256 + 321 * i + j) false) = w.siblings := by
    apply List.ext_getElem (by simp [hs, PcsCircuit.depth, depth])
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have hi : i < 32 := by simpa [PcsCircuit.depth] using h1
    have hsl : w.siblings.getD i [] = w.siblings[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
      rfl
    refine bytesOfBits_eq _ (hs32 _ (List.getElem_mem h2)) _ fun t ht => ?_
    rw [inputs_level w i t hi (by omega), List.getD_append _ _ _ _ (by rw [bitsOf_length]; exact ht),
      bitsOf_getD _ _ _ ht, hsl]
  have ed : PcsCircuit.bitsToNat ((List.range PcsCircuit.depth).map fun i =>
      (membershipInputs w).getD (256 + 321 * i + 320) false) = w.directions := by
    apply Nat.eq_of_testBit_eq
    intro t
    rw [PcsCircuit.bitsToNat_testBit]
    by_cases ht : t < 32
    · rw [mapRange_getD _ _ _ _ (show t < PcsCircuit.depth from ht), inputs_level w t 320 ht (by norm_num),
        List.getD_append_right _ _ _ _ (by rw [bitsOf_length]), bitsOf_length]
      rfl
    · rw [List.getD_eq_default _ _ (by simp [PcsCircuit.depth]; omega),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hd (Nat.pow_le_pow_right (by norm_num)
          (show depth ≤ t by unfold depth; omega)))]
  show PcsCircuit.Secret.mk (PcsCircuit.bytesOfBits 32 fun k => (membershipInputs w).getD k false)
    ((List.range PcsCircuit.depth).map fun i => PcsCircuit.bytesOfBits 40 fun j =>
      (membershipInputs w).getD (256 + 321 * i + j) false)
    (PcsCircuit.bitsToNat ((List.range PcsCircuit.depth).map fun i =>
      (membershipInputs w).getD (256 + 321 * i + 320) false)) = _
  rw [ex, es, ed]

/-- **The secret of bits reads only the first `10528` bits.** -/
theorem secretOfBits_congr {B B' : ℕ → Bool} (h : ∀ k < 10528, B k = B' k) :
    PcsCircuit.secretOfBits B = PcsCircuit.secretOfBits B' := by
  have e1 : PcsCircuit.bytesOfBits 32 B = PcsCircuit.bytesOfBits 32 B' :=
    ChiBridge.bytesOfBits_congr fun t ht => h t (by omega)
  have e2 : (List.range PcsCircuit.depth).map (fun i => PcsCircuit.bytesOfBits 40 fun j => B (256 + 321 * i + j)) =
      (List.range PcsCircuit.depth).map (fun i => PcsCircuit.bytesOfBits 40 fun j => B' (256 + 321 * i + j)) := by
    refine List.map_congr_left fun i hi => ChiBridge.bytesOfBits_congr fun j hj => h _ ?_
    have := List.mem_range.mp hi
    unfold PcsCircuit.depth at this
    omega
  have e3 : (List.range PcsCircuit.depth).map (fun i => B (256 + 321 * i + 320)) =
      (List.range PcsCircuit.depth).map (fun i => B' (256 + 321 * i + 320)) := by
    refine List.map_congr_left fun i hi => h _ ?_
    have := List.mem_range.mp hi
    unfold PcsCircuit.depth at this
    omega
  unfold PcsCircuit.secretOfBits
  rw [e1, e2, e3]

/-- The witness's secret hashes to the statement's `y`. -/
theorem secret_y {st : Statement} {w : Witness} (h : Relation st w) :
    (PcsCircuit.Secret.mk w.x w.siblings w.directions).y = st.y := by
  rw [h.2.2.2.2.1]
  rfl

/-- The witness's secret hashes to the statement's root. -/
theorem secret_root {st : Statement} {w : Witness} (h : Relation st w) :
    (PcsCircuit.Secret.mk w.x w.siblings w.directions).root = st.root := by
  rw [secret_root_eq _ h.2.1, h.2.2.2.2.2]

end Membership.Completeness.Honest

end
