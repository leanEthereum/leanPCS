/-
  LeanPcs.Protocol.RingMap

  The verifier's ring-switching computations over `E` (the drawn map's inner stage and its
  Frobenius coefficients), proved equal to the two-stage map `Φ` of
  `ToArkLib/FrobeniusMap.lean`.
-/

module

public import LeanPcs.Protocol.RingFields

/-!
# Ring switching's map

Annex A of leanVM's specification (§A.2) and `crates/verifier/src/ring_switch.rs`. The verifier
draws `f_0, …, f_7` then `g_0, …, g_7` in `E` and uses

```text
Ψ(a) = Σ_{b < 8} g_b a^(2^b)                      ring_psi            ringPsi
Φ(a) = Σ_{p < 8} f_p Ψ(a)^(2^(8p))                                    frobPhi 8 f g
c_(8p + b) = f_p g_b^(2^(8p))                      ring_coefficients   ringCoefficients
```

The definitions below transcribe the Rust functions on lists (`frobenius8`, `ringPsi`,
`ringCoefficients`). Proved here, for challenges `f g : Fin 8 → E` read as the lists
`List.ofFn f`, `List.ofFn g`:

* `frobenius8_eq`: `frobenius_8(value, p) = value^(2^(8p))`;
* `ringPsi_ofFn`: the inner stage is `frobPsi g`;
* `ringCoefficients_idxSum`, `frobPhi_eq_idxSum`: the coefficients are those of `Φ` as a
  Frobenius sum, `Φ(a) = Σ_k c_k a^(2^k)`, `idxSum` being the weighted sum over a list's
  positions.
-/

open LeanPCS

namespace LeanPcs.Protocol.Ring

open Spec.Field Finset
open scoped ENNReal

@[expose] public section

/-! ## The verifier's computations -/

/-- `RING_MAP_WIDTH`: the challenges come in two rows of eight, `f_p` then `g_b`
(`ring_switch.rs`). -/
def ringMapWidth : ℕ := 8

/-- `frobenius_8(value, p)`: `value^(2^(8p))` by `8p` squarings (`ring_switch.rs`). -/
def frobenius8 (value : E) (p : ℕ) : E :=
  (List.range (ringMapWidth * p)).foldl (fun v _ ↦ v * v) value

/-- `ring_psi(value, g)`: `Σ_b g_b value^(2^b)` (`ring_switch.rs`). -/
def ringPsi (value : E) (g : List E) : E :=
  (g.foldl (fun (acc : E × E) gb ↦ (acc.1 + gb * acc.2, acc.2 * acc.2)) (0, value)).1

/-- `ring_coefficients(f, g)`: `c_(8p + b) = f_p g_b^(2^(8p))`, block `p` after block `p - 1`
(`ring_switch.rs`). -/
def ringCoefficients (f g : List E) : List E :=
  (f.foldl (fun (acc : List E × List E) fp ↦
    (acc.1 ++ acc.2.map (fp * ·), acc.2.map (frobenius8 · 1))) ([], g)).1

/-! ## Weighted sums over a list's positions -/

/-- `Σ_j c_j F(j)` over the positions of a list. -/
def idxSum : List E → (ℕ → E) → E
  | [], _ => 0
  | c :: cs, F => c * F 0 + idxSum cs fun k ↦ F (k + 1)

theorem idxSum_append (l₁ l₂ : List E) (F : ℕ → E) :
    idxSum (l₁ ++ l₂) F = idxSum l₁ F + idxSum l₂ fun k ↦ F (l₁.length + k) := by
  induction l₁ generalizing F with
  | nil => simp [idxSum]
  | cons c l ih =>
    simp only [List.cons_append, idxSum, ih, List.length_cons, add_assoc]
    congr 3
    funext k
    congr 1
    omega

theorem idxSum_map_mul (c : E) (l : List E) (F : ℕ → E) :
    idxSum (l.map (c * ·)) F = c * idxSum l F := by
  induction l generalizing F with
  | nil => simp [idxSum]
  | cons a l ih => simp only [List.map_cons, idxSum, ih]; ring

theorem idxSum_ofFn {n : ℕ} (v : Fin n → E) (F : ℕ → E) :
    idxSum (List.ofFn v) F = ∑ b : Fin n, v b * F b := by
  induction n generalizing F with
  | zero => simp [idxSum]
  | succ n ih => rw [List.ofFn_succ, idxSum, ih, Fin.sum_univ_succ]; simp

/-- The positions' sum as a sum over `range`, the shape of `ring_weight`'s unrolled form. -/
theorem idxSum_eq_sum_range (l : List E) (F : ℕ → E) :
    idxSum l F = ∑ k ∈ range l.length, l.getD k 0 * F k := by
  induction l generalizing F with
  | nil => simp [idxSum]
  | cons c l ih =>
    rw [idxSum, ih, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

/-! ## Squarings -/

private theorem foldl_square (l : List ℕ) (v : E) :
    l.foldl (fun v _ ↦ v * v) v = v ^ 2 ^ l.length := by
  induction l generalizing v with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, List.length_cons, ← sq, ← pow_mul, pow_succ', mul_comm]

/-- `frobenius_8(value, p) = value^(2^(8p))`. -/
theorem frobenius8_eq (v : E) (p : ℕ) : frobenius8 v p = v ^ 2 ^ (8 * p) := by
  rw [frobenius8, foldl_square, List.length_range]
  rfl

/-! ## The inner stage -/

private theorem foldl_psi (g : List E) (a w : E) :
    g.foldl (fun (acc : E × E) gb ↦ (acc.1 + gb * acc.2, acc.2 * acc.2)) (a, w) =
      (a + idxSum g (fun b ↦ w ^ 2 ^ b), w ^ 2 ^ g.length) := by
  induction g generalizing a w with
  | nil => simp [idxSum]
  | cons c g ih =>
    rw [List.foldl_cons, ih, idxSum, List.length_cons]
    have h : ∀ k : ℕ, (w * w) ^ 2 ^ k = w ^ 2 ^ (k + 1) := fun k ↦ by
      rw [← sq, ← pow_mul, pow_succ', mul_comm 2]
    simp only [h, pow_zero, pow_one, Prod.mk.injEq, and_true]
    ring

/-- **The inner stage**: `ring_psi(a, g) = Ψ(a) = Σ_b g_b a^(2^b)`. -/
theorem ringPsi_ofFn {m : ℕ} (a : E) (g : Fin m → E) : ringPsi a (List.ofFn g) = frobPsi g a := by
  rw [ringPsi, foldl_psi, zero_add, idxSum_ofFn, frobPsi]

/-! ## The coefficients -/

/-- The coefficients' weighted sum, block by block: block `p` is `f_p` times the row, the row
raised by `2^8` from one block to the next. -/
def blockSum : List E → List E → (ℕ → E) → E
  | [], _, _ => 0
  | fp :: fl, pw, G => fp * idxSum pw G +
      blockSum fl (pw.map (frobenius8 · 1)) fun k ↦ G (pw.length + k)

private theorem idxSum_foldl_coeff (F : ℕ → E) :
    ∀ (fl acc pw : List E),
      idxSum (fl.foldl (fun (acc : List E × List E) fp ↦
        (acc.1 ++ acc.2.map (fp * ·), acc.2.map (frobenius8 · 1))) (acc, pw)).1 F =
      idxSum acc F + blockSum fl pw fun k ↦ F (acc.length + k)
  | [], acc, pw => by simp [blockSum]
  | fp :: fl, acc, pw => by
    rw [List.foldl_cons]
    dsimp only
    rw [idxSum_foldl_coeff F fl, idxSum_append, idxSum_map_mul, blockSum, List.length_append,
      List.length_map, add_assoc]
    simp only [Nat.add_assoc]

private theorem blockSum_ofFn {m : ℕ} (g : Fin m → E) :
    ∀ (n : ℕ) (f : Fin n → E) (t : ℕ) (G : ℕ → E),
      blockSum (List.ofFn f) (List.ofFn fun b ↦ g b ^ 2 ^ (8 * t)) G =
        ∑ p : Fin n, ∑ b : Fin m, f p * g b ^ 2 ^ (8 * (t + p)) * G (m * p + b)
  | 0, _, _, _ => by simp [blockSum]
  | n + 1, f, t, G => by
    rw [List.ofFn_succ, blockSum, idxSum_ofFn, List.map_ofFn, List.length_ofFn]
    have hrow : ((fun x ↦ frobenius8 x 1) ∘ fun b ↦ g b ^ 2 ^ (8 * t)) =
        fun b ↦ g b ^ 2 ^ (8 * (t + 1)) := by
      funext b
      simp only [Function.comp, frobenius8_eq, ← pow_mul, ← pow_add]
      congr 2
    rw [hrow, blockSum_ofFn g n (fun p ↦ f p.succ) (t + 1), Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, add_zero, mul_zero, zero_add, Fin.val_succ]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun b _ ↦ by ring) ?_
    · refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [show t + 1 + (p : ℕ) = t + ((p : ℕ) + 1) by ring,
        show m + (m * (p : ℕ) + b) = m * ((p : ℕ) + 1) + b by ring]

/-- **The coefficients are `Φ`'s**: `Σ_j c_j F(j) = Σ_{p, b} f_p g_b^(2^(8p)) F(8p + b)`. -/
theorem ringCoefficients_idxSum (f g : Fin 8 → E) (F : ℕ → E) :
    idxSum (ringCoefficients (List.ofFn f) (List.ofFn g)) F =
      ∑ p : Fin 8, ∑ b : Fin 8, f p * g b ^ 2 ^ (8 * (p : ℕ)) * F (8 * p + b) := by
  rw [ringCoefficients, idxSum_foldl_coeff]
  have hg : List.ofFn g = List.ofFn fun b ↦ g b ^ 2 ^ (8 * 0) := by simp
  rw [hg, blockSum_ofFn g 8 f 0]
  simp [idxSum]

/-- **`Φ` is the Frobenius sum with the verifier's coefficients**: `Φ(a) = Σ_k c_k a^(2^k)`. -/
theorem frobPhi_eq_idxSum (f g : Fin 8 → E) (a : E) :
    frobPhi 8 f g a =
      idxSum (ringCoefficients (List.ofFn f) (List.ofFn g)) fun k ↦ a ^ 2 ^ k := by
  rw [ringCoefficients_idxSum, frobPhi_eq_sum]

end
end LeanPcs.Protocol.Ring
