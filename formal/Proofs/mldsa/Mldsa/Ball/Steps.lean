-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Ball.Circuit
public import Mldsa.Ball.Scan

/-!
# The circuit's steps are FIPS 204's

Given `j_t ≤ 196 + t` whose bits are the step's `jb t`, the circuit's 60 steps compute FIPS 204's `c` as `K` values
(`enc`: `0 ↦ 0`, `1 ↦ x`, `−1 ↦ 1`; `stepsAfter_eq`). The pieces: the decoder is the one-hot of `j` (`decoder_getD`,
most significant bit first, through `getD_flatMap_pair`); `old = Σ_{k<i} onehot[k]·c[k]` is `c[j]` for `j < i` and
`0` for `j = i`, which is FIPS's `c_i` since position `i` is still `0` (`old_eq`); the sign row is `enc (±1)`
(`signCell_eq`); one step (`cStep_eq`). FIPS's updates by a list of picks are a fold over the step index
(`applyPicks_eq`).
-/

open LeanPCS

@[expose] public section

namespace Mldsa.Ball

open Spec.Field Mldsa.Bits

/-- A coefficient of `c ∈ {−1, 0, 1}` as the circuit's `K` value: `0` for `0`, `2 = x` for `+1`, `1` for `−1`. -/
def enc (v : Int) : K := if v = 1 then K.ofBits 2 else if v = -1 then 1 else 0

/-- `enc 0 = 0`. -/
theorem enc_zero : enc 0 = 0 := rfl

/-! ## The decoder -/

/-- Entry `m` of a list of pairs `[F e, G e]`: `F` of entry `m / 2` at even `m`, `G` of it at odd `m`. -/
theorem getD_flatMap_pair (L : List K) (F G : K → K) (hF : F 0 = 0) (hG : G 0 = 0) (m : Nat) :
    (L.flatMap (fun e ↦ [F e, G e])).getD m 0 =
      if m % 2 = 0 then F (L.getD (m / 2) 0) else G (L.getD (m / 2) 0) := by
  induction L generalizing m with
  | nil => simp only [List.flatMap_nil, List.getD_nil, hF, hG, ite_self]
  | cons e L ih =>
    rw [List.flatMap_cons]
    rcases m with _ | _ | m
    · rfl
    · rfl
    · simp only [List.cons_append, List.nil_append]
      rw [List.getD_cons_succ, List.getD_cons_succ, ih m,
        show (m + 2) % 2 = m % 2 by omega, show (m + 2) / 2 = m / 2 + 1 by omega, List.getD_cons_succ]

/-- The decoder of `n` bits is the one-hot of the number they spell. -/
theorem decoder_getD (f : Nat → Bool) (k n m : Nat) :
    (decoder (fun i ↦ bitF (f i)) k n).getD m 0 = bitF (decide (m = bitsFrom f k n)) := by
  induction n generalizing k m with
  | zero =>
    rcases m with _ | m
    · rfl
    · simp only [decoder, List.getD_cons_succ, List.getD_nil, bitsFrom, Nat.add_one_ne_zero, decide_false,
        bitF_false]
  | succ n ih =>
    simp only [decoder]
    rw [getD_flatMap_pair _ _ _ (by rw [andnG_eq, mul_zero])
      (by rw [andG_eq, zero_mul]), ih, bitsFrom]
    generalize bitsFrom f (k + 1) n = v
    split
    · rw [andnG_bit]
      congr 1
      cases f k <;>
        simp only [Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte] <;>
        first
          | exact decide_eq_decide.mpr (by omega)
          | exact (decide_eq_false (by omega)).symm
    · rw [andG_bit]
      congr 1
      cases f k <;> simp only [Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] <;>
        first
          | exact decide_eq_decide.mpr (by omega)
          | exact (decide_eq_false (by omega)).symm

/-! ## One step -/

/-- `old` on a one-hot: `c[j]` if `j < i`, else `0`. -/
theorem old_eq (j : Nat) (c oh : Nat → K) (hoh : ∀ k, oh k = bitF (decide (k = j))) (i : Nat) :
    (List.range i).foldl (fun acc k ↦ xorG acc (andG (oh k) (c k))) 0 = if j < i then c j else 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, hoh i, andG_bitF_left]
    by_cases hji : j < i
    · rw [ite_eq_left hji, decide_eq_false (show ¬ i = j by omega), ite_eq_right Bool.false_ne_true,
        xorG_zero_right, ite_eq_left (show j < i + 1 by omega)]
    · by_cases hj : j = i
      · subst hj
        rw [ite_eq_right hji, decide_eq_true rfl, ite_eq_left rfl, xorG_zero_left,
          ite_eq_left (Nat.lt_succ_self j)]
      · rw [ite_eq_right hji, decide_eq_false (Ne.symm hj), ite_eq_right Bool.false_ne_true, xorG_zero_left,
          ite_eq_right (show ¬ j < i + 1 by omega)]

/-- The sign row `row(sign, 1, 3)` is `enc ((−1)^sign)`. -/
theorem signCell_eq (b : Bool) : gate (bitF b) 1 Spec.Membership.three = enc (if b then -1 else 1) := by
  cases b <;> decide

/-- One step of the circuit is one of FIPS's, `j ≤ i` spelled by the step's bits, position `i` still `0`. -/
theorem cStep_eq (s : Nat → Bool) (jb : Nat → Bool) (i j : Nat) (c : Nat → K) (fc : Nat → Int) (hj : j ≤ i)
    (hjb : bitsFrom jb 0 8 = j) (hc : ∀ k, c k = enc (fc k)) (hz : fc i = 0) (k : Nat) :
    cStep (s (i + 60 - 256)) jb i c k = enc (fipsStep s i fc j k) := by
  have hoh : ∀ k, (decoder (fun k ↦ bitF (jb k)) 0 8).getD k 0 = bitF (decide (k = j)) := fun k ↦ by
    rw [decoder_getD, hjb]
  have hold : (List.range i).foldl (fun acc k ↦ xorG acc (andG (bitF (decide (k = j))) (c k))) 0 = enc (fc j) := by
    rw [old_eq j c _ (fun _ ↦ rfl) i]
    by_cases hji : j < i
    · rw [ite_eq_left hji, hc j]
    · rw [ite_eq_right hji, show j = i by omega, hz, enc_zero]
  unfold cStep
  simp only [hoh, hold, signCell_eq, fipsStep, Function.update_apply]
  by_cases hki : k ≤ i
  · rw [ite_eq_left hki, muxG_bit]
    by_cases hkj : k = j
    · simp only [hkj, decide_true, ↓reduceIte]
    · simp only [hkj, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hk : k = i
      · simp only [hk, ↓reduceIte]
      · simp only [hk, ↓reduceIte, hc k]
  · have hkj : ¬ k = j := by omega
    have hk : ¬ k = i := by omega
    simp only [hki, hkj, hk, ↓reduceIte, hc k]

/-! ## All steps -/

/-- FIPS's updates by a list of picks, as a fold over the step index. -/
theorem applyPicks_eq (s : Nat → Bool) (js : List Nat) (i : Nat) (c : Nat → Int) :
    applyPicks s i c js = (List.range js.length).foldl (fun c t ↦ fipsStep s (i + t) c (js.getD t 0)) c := by
  induction js generalizing i c with
  | nil => rfl
  | cons j js ih =>
    rw [applyPicks, ih, List.length_cons, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    refine congrArg (fun f ↦ List.foldl f (fipsStep s i c j) (List.range js.length)) ?_
    funext c' t
    rw [List.getD_cons_succ, show i + 1 + t = i + (t + 1) by omega]

/-- FIPS's `c` after the first `n` picks of `js`. -/
def fipsAfter (s : Nat → Bool) (js : List Nat) (n : Nat) : Nat → Int :=
  (List.range n).foldl (fun c t ↦ fipsStep s (196 + t) c (js.getD t 0)) (fun _ ↦ 0)

/-- The circuit's steps compute FIPS's `c`, given picks `j_t ≤ 196 + t` spelled by the steps' bits. -/
theorem stepsAfter_eq (s : Nat → Bool) (jb : Nat → Nat → Bool) (js : List Nat)
    (hle : ∀ t < 60, js.getD t 0 ≤ 196 + t) (hjb : ∀ t < 60, bitsFrom (jb t) 0 8 = js.getD t 0) (n : Nat)
    (hn : n ≤ 60) :
    (∀ k, stepsAfter s jb n k = enc (fipsAfter s js n k)) ∧ ∀ k, 196 + n ≤ k → fipsAfter s js n k = 0 := by
  induction n with
  | zero => exact ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hS : stepsAfter s jb (n + 1) = cStep (s n) (jb n) (196 + n) (stepsAfter s jb n) := by
      simp only [stepsAfter, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hF : fipsAfter s js (n + 1) = fipsStep s (196 + n) (fipsAfter s js n) (js.getD n 0) := by
      simp only [fipsAfter, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hsign : s n = s (196 + n + 60 - 256) := by rw [show 196 + n + 60 - 256 = n by omega]
    refine ⟨fun k ↦ ?_, fun k hk ↦ ?_⟩
    · rw [hS, hF, hsign]
      exact cStep_eq s (jb n) (196 + n) _ _ _ (hle n (by omega)) (hjb n (by omega)) ih1 (ih2 _ le_rfl) k
    · have hj := hle n (by omega)
      rw [hF, fipsStep, Function.update_apply, Function.update_apply, ite_eq_right (show ¬ k = js.getD n 0 by omega),
        ite_eq_right (show ¬ k = 196 + n by omega), ih2 k (by omega)]

end Mldsa.Ball
