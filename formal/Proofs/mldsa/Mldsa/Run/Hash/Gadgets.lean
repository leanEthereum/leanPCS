-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Run.Hash.Shake
public import Mldsa.Ball.Sound

/-!
# SampleInBall's gadgets on the builder: `gt`, `pack`, and arrays

The builder's `Gb.gt` and `Gb.pack` read as `Mldsa.Ball`'s value gadgets (`Mldsa.Ball.gGt`, `Mldsa.Ball.gPackFrom`) of
their inputs' values, under every satisfying valuation: `spec_gt` (rows alone, `ForcedR`), `spec_pack` (`Forced`:
Horner's rows read the constant three, `x + 1`). With them the array facts the SampleInBall proofs use (`getD_set_hash`,
`getD_extract`, `getD_map_range`, `getD_replicate`) and the congruences of `Mldsa.Ball`'s `gGt` and `gPackFrom`.
-/

open LeanPCS

@[expose] public section

namespace Mldsa.Run

open Spec.Field Spec.Membership Spec.Mldsa.Circuit Mldsa.Link

/-! ## Arrays -/

/-- Entry `j` after `set! i v`, `i` in bounds. -/
theorem getD_set_hash (a : Array Src) {i : Nat} (hi : i < a.size) (v : Src) (j : Nat) :
    (a.set! i v).getD j .zero = if j = i then v else a.getD j .zero := by
  simp only [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases h : j = i
  · subst h
    rw [ite_eq_left rfl, ite_eq_left hi, ite_eq_left rfl, Option.getD_some]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

/-- Entry `k` of `extract s e`, within it. -/
theorem getD_extract (a : Array Src) {s e k : Nat} (hk : s + k < e) (he : e ≤ a.size) :
    (a.extract s e).getD k .zero = a.getD (s + k) .zero := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  rw [ite_eq_left (by omega)]

/-- Entry `k < n` of `(range n).map f`. -/
theorem getD_map_range (f : Nat → Src) {n k : Nat} (hk : k < n) : ((Array.range n).map f).getD k .zero = f k := by
  simp [Array.getD_eq_getD_getElem?, hk]

/-- Every entry of `replicate n zero` is `zero`. -/
theorem getD_replicate (n k : Nat) : (Array.replicate n Src.zero).getD k .zero = .zero := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

/-! ## `Mldsa.Ball`'s gadgets -/

/-- `gPackFrom` from `k + 1` is `gPackFrom` of the shifted bits from `k`. -/
theorem gPackFrom_succ (f : Nat → K) (k n : Nat) :
    Ball.gPackFrom f (k + 1) n = Ball.gPackFrom (fun i => f (i + 1)) k n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [Ball.gPackFrom]
    rw [ih (k + 1)]

/-- `gPackFrom` reads only its `n` bits. -/
theorem gPackFrom_congr {f f' : Nat → K} {k n : Nat} (h : ∀ i, k ≤ i → i < k + n → f i = f' i) :
    Ball.gPackFrom f k n = Ball.gPackFrom f' k n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [Ball.gPackFrom]
    rw [h k le_rfl (by omega), ih fun i hi hi' => h i (by omega) (by omega)]

/-! ## `gt` and `pack` -/

/-- **`gt`** reads `Mldsa.Ball`'s `gGt` of its inputs' values on the shorter length. -/
theorem spec_gt (x y : Array Src) (g : Gb) :
    GSpecAt (Gb.gt x y) g fun o g' => ForcedR g' fun val =>
      val o = Ball.gGt (fun k => val (x.getD k .zero)) (fun k => val (y.getD k .zero)) (min x.size y.size) := by
  unfold Gb.gt
  dsimp only
  refine (GSpecAt.forIn_range 0 (min x.size y.size) Src.zero _
    (fun i acc g' => ForcedR g' fun val =>
      val acc = Ball.gGt (fun k => val (x.getD k .zero)) (fun k => val (y.getD k .zero)) i) g
    (fun val hv => hv.zero) ?_).bind fun acc g' _ _ h => GSpecAt.pure ?_
  · intro i _ _ acc g' _ hacc
    refine (spec_xor _ _ g').bind fun e g1 he1 _ he => (spec_mux _ _ _ g1).bind
      fun o g2 he2 _ ho => GSpecAt.pure ⟨o, rfl, fun val hv => ?_⟩
    have hv1 := hv.of_ext he2
    show val o = _
    rw [ho val hv, he val hv1, hacc val (hv1.of_ext he1), Ball.gGt, Bits.muxG_eq, Bits.xorG_eq]
  · simp only [Nat.zero_add, Nat.sub_zero] at h
    exact h

/-- `pack` of a list, as its fold. -/
theorem spec_pack_toList (x : Array Src) (g : Gb) :
    GSpecAt (Gb.pack x) g fun o g' => Forced g' fun val =>
      val o = Ball.gPackFrom (fun k => val (x.toList.getD k .zero)) 0 x.toList.length := by
  unfold Gb.pack
  rw [← Array.foldrM_toList]
  generalize x.toList = l
  induction l generalizing g with
  | nil => exact GSpecAt.pure fun val hv => hv.zero
  | cons b l ih =>
    rw [List.foldrM_cons]
    refine (ih g).bind fun acc g1 _ _ hacc => ?_
    have hstep : ∀ val : Src → K, Ball.gPackFrom (fun k => val ((b :: l).getD k .zero)) 0 (b :: l).length =
        Bits.gate Spec.Membership.three (val b) (Ball.gPackFrom (fun k => val (l.getD k .zero)) 0 l.length) :=
        fun val => by
      rw [List.length_cons, Ball.gPackFrom, gPackFrom_succ]
      rfl
    split
    · refine GSpecAt.pure fun val hv => ?_
      show val b = _
      rw [hstep, ← hacc val hv, hv.zero, Bits.gate]
      simp only [add_zero, mul_zero]
    · refine (spec_row _ _ _ g1).mono fun o g2 he2 _ ⟨_, ho⟩ val hv => ?_
      beta_reduce
      rw [ho val hv.toRSat, hstep, ← hacc val (hv.of_ext he2), hv.three, Bits.gate]

/-- **`pack`** reads `Mldsa.Ball`'s `gPackFrom` of its bits' values (Horner's rows `(3, b, acc)`), under every
satisfying valuation. -/
theorem spec_pack (x : Array Src) (g : Gb) :
    GSpecAt (Gb.pack x) g fun o g' => Forced g' fun val =>
      val o = Ball.gPackFrom (fun k => val (x.getD k .zero)) 0 x.size :=
  (spec_pack_toList x g).mono fun o g' _ _ h val hv => by
    beta_reduce
    rw [h val hv, Array.length_toList]
    congr 1
    funext k
    rw [toList_getD]

end Mldsa.Run

end
