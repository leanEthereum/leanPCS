module

public import Pi1.Proof.TerminalEq
public import Pi1.Proof.Dual
public import Pi1.Proof.Pages

/-!
# The Frobenius form

The weighted sum of the residuals moves each equation's weight onto the words it reads, θ through `θᵀ`
(`sum_thetaWord`), `B_j[x + 2]` of χ onto `B_j[x]` (`sum_along`). The linear words then carry `linearWeight`, the
raw lanes carry `rawWeight` and the products carry `productWeight`. `Dec` and the bits of a raw lane come back from
the twists through the dual basis (`sum_psi_dualDecode`, `sum_psi_mu`), so **`frobeniusForm`** holds.
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1.Keccak Pi1.Statement Finset LeanPcs.Field
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-! ## Lanes as rows and columns -/

/-- `Σ_(l<25) f(l) = Σ_(y<5) Σ_(x<5) f(x + 5y)`. -/
theorem sum_range_25 (f : ℕ → E) : ∑ l ∈ range 25, f l = ∑ y ∈ range 5, ∑ x ∈ range 5, f (x + 5 * y) :=
  sum_range_mul 5 5 f

/-- A rotation of the columns, `Σ_(x<5) F(x, x + c) = Σ_(x<5) F(x + d, x)` for `c + d = 5`. -/
theorem sum_rot5 (F : ℕ → ℕ → E) {c d : ℕ} (h : c + d = 5) :
    ∑ x ∈ range 5, F x ((x + c) % 5) = ∑ x ∈ range 5, F ((x + d) % 5) x :=
  sum_nbij' (fun x ↦ (x + c) % 5) (fun x ↦ (x + d) % 5) (fun x _ ↦ mem_range.mpr (Nat.mod_lt _ (by norm_num)))
    (fun x _ ↦ mem_range.mpr (Nat.mod_lt _ (by norm_num))) (fun x hx ↦ by simp only [mem_range] at hx; omega)
    (fun x hx ↦ by simp only [mem_range] at hx; omega)
    (fun x hx ↦ by rw [show ((x + c) % 5 + d) % 5 = x by simp only [mem_range] at hx; omega])

/-- A rotation of the bits, `Σ_(z<64) F(z, z − 1) = Σ_(z<64) F(z + 1, z)`. -/
theorem sum_rot64 (F : ℕ → ℕ → E) :
    ∑ z ∈ range 64, F z ((z + 63) % 64) = ∑ z ∈ range 64, F ((z + 1) % 64) z :=
  sum_nbij' (fun z ↦ (z + 63) % 64) (fun z ↦ (z + 1) % 64) (fun z _ ↦ mem_range.mpr (Nat.mod_lt _ (by norm_num)))
    (fun z _ ↦ mem_range.mpr (Nat.mod_lt _ (by norm_num))) (fun z hz ↦ by simp only [mem_range] at hz; omega)
    (fun z hz ↦ by simp only [mem_range] at hz; omega)
    (fun z hz ↦ by rw [show ((z + 63) % 64 + 1) % 64 = z by simp only [mem_range] at hz; omega])

/-- A column sum moves to the other side, `Σ_l Σ_y G(l, (x(l) + c) + 5y) = Σ_l Σ_y G((x(l) + d) + 5y, l)`. -/
theorem sum_column (G : ℕ → ℕ → E) {c d : ℕ} (h : c + d = 5) :
    ∑ l ∈ range 25, ∑ y ∈ range 5, G l ((l % 5 + c) % 5 + 5 * y) =
      ∑ l ∈ range 25, ∑ y ∈ range 5, G ((l % 5 + d) % 5 + 5 * y) l := by
  have hl : ∀ (H : ℕ → ℕ → ℕ → E), ∑ l ∈ range 25, ∑ y ∈ range 5, H (l % 5) l y =
      ∑ y' ∈ range 5, ∑ x ∈ range 5, ∑ y ∈ range 5, H x (x + 5 * y') y := fun H ↦ by
    rw [sum_range_25 fun l ↦ ∑ y ∈ range 5, H (l % 5) l y]
    exact sum_congr rfl fun y' _ ↦ sum_congr rfl fun x hx ↦ by
      rw [show (x + 5 * y') % 5 = x by simp only [mem_range] at hx; omega]
  have hr : ∀ y1 ∈ range 5, ∑ x ∈ range 5, ∑ y2 ∈ range 5, G ((x + d) % 5 + 5 * y2) (x + 5 * y1) =
      ∑ y2 ∈ range 5, ∑ x ∈ range 5, G (x + 5 * y2) ((x + c) % 5 + 5 * y1) := fun y1 _ ↦ by
    rw [sum_comm]
    exact sum_congr rfl fun y2 _ ↦ sum_rot5 (fun x x' ↦ G (x' + 5 * y2) (x + 5 * y1)) (by omega)
  rw [hl fun x l y ↦ G l ((x + c) % 5 + 5 * y), hl fun x l y ↦ G ((x + d) % 5 + 5 * y) l, sum_congr rfl hr]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_comm

/-! ## θ and χ move to the weights -/

theorem columnWord_sum (a : ℕ → ℕ → K) (x z : ℕ) : columnWord a x z = ∑ y ∈ range 5, a (x + 5 * y) z := by
  rw [columnWord, foldl_add_range, zero_add]

/-- **θ moves to the weights**, `Σ_(l,z) w(l, z) θ(a)(l, z) = Σ_(l,z) θᵀ(w)(l, z) a(l, z)`. -/
theorem sum_thetaWord (w : ℕ → ℕ → E) (a : ℕ → ℕ → K) :
    ∑ l ∈ range 25, ∑ z ∈ range 64, w l z * ofK (thetaWord a l z) =
      ∑ l ∈ range 25, ∑ z ∈ range 64, thetaT w l z * ofK (a l z) := by
  have h2 : ∑ l ∈ range 25, ∑ z ∈ range 64, ∑ y ∈ range 5, w l z * ofK (a ((l % 5 + 4) % 5 + 5 * y) z) =
      ∑ l ∈ range 25, ∑ z ∈ range 64, ∑ y ∈ range 5, w ((l % 5 + 1) % 5 + 5 * y) z * ofK (a l z) :=
    (sum_congr rfl fun _ _ ↦ sum_comm).trans
      ((sum_column (fun l l' ↦ ∑ z ∈ range 64, w l z * ofK (a l' z)) (show 4 + 1 = 5 from rfl)).trans
        (sum_congr rfl fun _ _ ↦ sum_comm))
  have h3 : ∑ l ∈ range 25, ∑ z ∈ range 64, ∑ y ∈ range 5,
        w l z * ofK (a ((l % 5 + 1) % 5 + 5 * y) ((z + 63) % 64)) =
      ∑ l ∈ range 25, ∑ z ∈ range 64, ∑ y ∈ range 5, w ((l % 5 + 4) % 5 + 5 * y) ((z + 1) % 64) * ofK (a l z) := by
    refine (sum_congr rfl fun l _ ↦ sum_comm).trans ?_
    refine (sum_congr rfl fun l _ ↦ sum_congr rfl fun y _ ↦
      sum_rot64 fun z z' ↦ w l z * ofK (a ((l % 5 + 1) % 5 + 5 * y) z')).trans ?_
    exact (sum_column (fun l l' ↦ ∑ z ∈ range 64, w l ((z + 1) % 64) * ofK (a l' z)) (show 1 + 4 = 5 from rfl)).trans
      (sum_congr rfl fun _ _ ↦ sum_comm)
  simp only [thetaWord, thetaT, columnWord_sum, ofK_add, ofK_sum, mul_add, add_mul, sum_add_distrib, mul_sum, sum_mul]
  rw [h2, h3]

/-! ## The weighted sum by parts -/

variable (packs : Packs) (t : Table) (c1 : Trace) (u v : E)

/-- The inputs of the sixteen calls of pack `p`. -/
def packInputs (p i : ℕ) : KeccakState := input packs c1 (16 * p + i)

/-- The outputs of the sixteen calls of pack `p`. -/
def packOutputs (p i : ℕ) : KeccakState := output packs c1 (16 * p + i)

/-- The inputs' part of pack `p` is θ of the input words, in equation `0`. -/
def inPart (p : ℕ) : E := ∑ l ∈ range 25, ∑ z ∈ range 64,
  thetaT (wt u v p 0) l z * ofK (laneWord (packInputs packs c1 p) l z)

/-- The outputs' part of pack `p` is the output words, in equation `24`. -/
def outPart (p : ℕ) : E := ∑ l ∈ range 25, ∑ z ∈ range 64,
  wt u v p 24 l z * ofK (laneWord (packOutputs packs c1 p) l z)

/-- Round `j`'s own words through `ρπ`, in equation `j`, of the pack `p` of table `t` (the pack `first + p`). -/
def ownPart (p j : ℕ) : E := ∑ l ∈ range 25, ∑ z ∈ range 64,
  wt u v (t.first + p) j l z * ofK (packWord t c1 p j (keccakPi l) ((z + keccakRho.getD l 0) % 64))

/-- χι of round `j`'s words, with the weights `H_j`. -/
def chiPart (p j : ℕ) : E := ∑ l ∈ range 25, ∑ z ∈ range 64,
  chiWeight u v (t.first + p) j l z * ofK (chiWord (packWord t c1 p j) (keccakRC.getD j 0) l z)

/-- The linear words of χ are `B_j[x]` and `B_j[x + 2]`, both at `B_j[x]`. -/
def linPart (p j : ℕ) : E := ∑ y ∈ range 5, ∑ x ∈ range 5, ∑ z ∈ range 64,
  (chiWeight u v (t.first + p) j (x + 5 * y) z + chiWeight u v (t.first + p) j ((x + 3) % 5 + 5 * y) z) *
    ofK (packWord t c1 p j (x + 5 * y) z)

/-- The products of χ are `Dec(B_j[x + 1] B_j[x + 2])`. -/
def prodPart (p j : ℕ) : E := ∑ y ∈ range 5, ∑ x ∈ range 5, ∑ z ∈ range 64,
  chiWeight u v (t.first + p) j (x + 5 * y) z *
    ofK (decode (packWord t c1 p j ((x + 1) % 5 + 5 * y) z * packWord t c1 p j ((x + 2) % 5 + 5 * y) z))

/-- ι of round `j`. -/
def iotaPart (p j : ℕ) : E := ∑ z ∈ range 64,
  (if (keccakRC.getD j 0).toNat.testBit z then chiWeight u v p j 0 z else 0) * ofK (embed fun _ ↦ true)

theorem along_eq {x y : ℕ} (hx : x < 5) (k : ℕ) : along (x + 5 * y) k = (x + k) % 5 + 5 * y := by
  simp only [along]; omega

theorem chiPart_eq (p j : ℕ) :
    chiPart t c1 u v p j = linPart t c1 u v p j + prodPart t c1 u v p j + iotaPart u v (t.first + p) j := by
  have h1 := sum_range_25 fun l ↦ ∑ z ∈ range 64, chiWeight u v (t.first + p) j l z * ofK (packWord t c1 p j l z)
  have h2 : ∑ l ∈ range 25, ∑ z ∈ range 64, chiWeight u v (t.first + p) j l z * ofK (packWord t c1 p j (along l 2) z) =
      ∑ y ∈ range 5, ∑ x ∈ range 5, ∑ z ∈ range 64,
        chiWeight u v (t.first + p) j ((x + 3) % 5 + 5 * y) z * ofK (packWord t c1 p j (x + 5 * y) z) := by
    rw [sum_range_25]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [sum_congr rfl fun x hx ↦ by rw [along_eq (mem_range.mp hx)]]
    exact sum_rot5 (fun x x' ↦ ∑ z ∈ range 64, chiWeight u v (t.first + p) j (x + 5 * y) z *
      ofK (packWord t c1 p j (x' + 5 * y) z)) (show 2 + 3 = 5 from rfl)
  have h3 : ∑ l ∈ range 25, ∑ z ∈ range 64, chiWeight u v (t.first + p) j l z *
      ofK (decode (packWord t c1 p j (along l 1) z * packWord t c1 p j (along l 2) z)) =
      prodPart t c1 u v p j := by
    rw [sum_range_25, prodPart]
    exact sum_congr rfl fun y _ ↦ sum_congr rfl fun x hx ↦ by
      rw [along_eq (mem_range.mp hx), along_eq (mem_range.mp hx)]
  have h4 : ∑ l ∈ range 25, ∑ z ∈ range 64, chiWeight u v (t.first + p) j l z *
      ofK (if l = 0 ∧ (keccakRC.getD j 0).toNat.testBit z then embed (fun _ ↦ true) else 0) =
      iotaPart u v (t.first + p) j := by
    rw [sum_range_succ', sum_eq_zero fun l _ ↦ sum_eq_zero fun z _ ↦ by simp, zero_add, iotaPart]
    exact sum_congr rfl fun z _ ↦ by
      by_cases hb : (keccakRC.getD j 0).toNat.testBit z <;>
        simp only [hb, and_self, and_false, ↓reduceIte, mul_zero, zero_mul, ofK_zero,
          Bool.false_eq_true]
  simp only [chiPart, chiWord, ofK_add, mul_add, sum_add_distrib]
  rw [h1, h2, h3, h4, linPart]
  simp only [add_mul, sum_add_distrib]

/-- **The weighted sum of a pack by parts.** -/
theorem transition_pack (p : ℕ) :
    ∑ j ∈ range 25, ∑ l ∈ range 25, ∑ z ∈ range 64, wt u v (t.first + p) j l z *
        ofK (residual (packInputs packs c1 (t.first + p)) (packOutputs packs c1 (t.first + p))
          (packWord t c1 p) j l z) =
      inPart packs c1 u v (t.first + p) + outPart packs c1 u v (t.first + p) +
        ∑ j ∈ range 24, (ownPart t c1 u v p j + chiPart t c1 u v p j) := by
  have h0 : ∑ l ∈ range 25, ∑ z ∈ range 64, wt u v (t.first + p) 0 l z *
      ofK (residual (packInputs packs c1 (t.first + p)) (packOutputs packs c1 (t.first + p))
        (packWord t c1 p) 0 l z) = ownPart t c1 u v p 0 + inPart packs c1 u v (t.first + p) := by
    simp only [Spec.Pi1.Keccak.residual, ↓reduceIte, ofK_add, mul_add, sum_add_distrib]
    rw [sum_thetaWord]; rfl
  have hs : ∀ j ∈ range 23, ∑ l ∈ range 25, ∑ z ∈ range 64, wt u v (t.first + p) (j + 1) l z *
      ofK (residual (packInputs packs c1 (t.first + p)) (packOutputs packs c1 (t.first + p))
        (packWord t c1 p) (j + 1) l z) = ownPart t c1 u v p (j + 1) + chiPart t c1 u v p j := by
    intro j hj
    have hj' : j + 1 < 24 := by simp only [mem_range] at hj; omega
    simp only [Spec.Pi1.Keccak.residual, Nat.add_one_ne_zero, hj', ↓reduceIte, Nat.add_sub_cancel, ofK_add, mul_add,
      sum_add_distrib]
    rw [sum_thetaWord, chiPart]
    refine congrArg (_ + ·) (sum_congr rfl fun l _ ↦ sum_congr rfl fun z _ ↦ ?_)
    simp only [chiWeight, mem_range.mp hj, ↓reduceIte]
  have h24 : ∑ l ∈ range 25, ∑ z ∈ range 64, wt u v (t.first + p) 24 l z *
      ofK (residual (packInputs packs c1 (t.first + p)) (packOutputs packs c1 (t.first + p))
        (packWord t c1 p) 24 l z) = outPart packs c1 u v (t.first + p) + chiPart t c1 u v p 23 := by
    simp only [Spec.Pi1.Keccak.residual, Nat.reduceEqDiff, lt_self_iff_false, ↓reduceIte, ofK_add, mul_add,
      sum_add_distrib]
    rfl
  rw [sum_range_succ _ 24, sum_range_succ' _ 23, sum_congr rfl hs, h0, h24, sum_add_distrib]
  conv_rhs => rw [sum_add_distrib, sum_range_succ' (fun j ↦ ownPart t c1 u v p j),
    sum_range_succ (fun j ↦ chiPart t c1 u v p j)]
  abel

/-! ## The round constants' term -/

theorem prod_one_add_pow (n : ℕ) : ∏ i ∈ range n, (1 + u ^ 2 ^ i) = ∑ p ∈ range (2 ^ n), u ^ p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih, pow_succ, mul_two, sum_range_add, mul_add, mul_one, mul_comm, mul_sum]
    exact congrArg (_ + ·) (sum_congr rfl fun p _ ↦ by ring)

/-- `H_j` at lane `0`, the lane of ι. -/
theorem chiWeight_zero (p : ℕ) {j : ℕ} (hj : j < 24) (z : ℕ) :
    chiWeight u v p j 0 z = u ^ p * ((v ^ 25) ^ 64) ^ (j + 1) *
      if j = 23 then (v ^ 25) ^ z
      else (1 + v * ∑ y ∈ range 5, (v ^ 5) ^ y) * (v ^ 25) ^ z +
        v ^ 4 * (∑ y ∈ range 5, (v ^ 5) ^ y) * (v ^ 25) ^ ((z + 1) % 64) := by
  unfold chiWeight
  by_cases h : j < 23
  · have e1 : ∑ y ∈ range 5, wt u v p (j + 1) (1 + 5 * y) z =
        u ^ p * ((v ^ 25) ^ 64) ^ (j + 1) * (v * (∑ y ∈ range 5, (v ^ 5) ^ y) * (v ^ 25) ^ z) := by
      rw [mul_sum, sum_mul, mul_sum]
      exact sum_congr rfl fun y _ ↦ by unfold wt; ring
    have e2 : ∑ y ∈ range 5, wt u v p (j + 1) (4 + 5 * y) ((z + 1) % 64) =
        u ^ p * ((v ^ 25) ^ 64) ^ (j + 1) * (v ^ 4 * (∑ y ∈ range 5, (v ^ 5) ^ y) * (v ^ 25) ^ ((z + 1) % 64)) := by
      rw [mul_sum, sum_mul, mul_sum]
      exact sum_congr rfl fun y _ ↦ by unfold wt; ring
    simp only [h, ↓reduceIte, thetaT, Nat.zero_mod, zero_add, Nat.reduceMod, show j ≠ 23 by omega, e1, e2]
    unfold wt
    ring
  · obtain rfl : j = 23 := by omega
    simp only [lt_self_iff_false, ↓reduceIte]
    unfold wt
    ring

/-- **`C_ι` is ι's part of the weighted sum**, over the packs of the tables. -/
theorem roundConstants_eq :
    roundConstants packs u v =
      (packs.tables.map fun t ↦ ∑ p ∈ range t.count, ∑ j ∈ range 24, iotaPart u v (t.first + p) j).sum := by
  simp only [roundConstants, sum_eq, foldl_mul_range, one_mul, prod_one_add_pow]
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun t _ ↦ ?_
  rw [mul_left_comm, mul_comm _ (∑ p ∈ range (2 ^ t.log), u ^ p), ← mul_assoc, mul_sum (range (2 ^ t.log)),
    sum_mul, sum_mul]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [← pow_add, mul_sum, sum_mul]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [iotaPart, mul_sum, mul_sum, sum_mul]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [chiWeight_zero u v (t.first + p) (mem_range.mp hj)]
  split_ifs <;> ring

/-- **The weighted sum by parts.** Each pack has its raw lanes' parts, each pack of a table its rounds. -/
theorem transition_eq (hv : packs.overflow → 3 ≤ packs.log) :
    transition packs c1 u v = ∑ p ∈ range packs.count, (inPart packs c1 u v p + outPart packs c1 u v p) +
      (packs.tables.map fun t ↦
        ∑ p ∈ range t.count, ∑ j ∈ range 24, (ownPart t c1 u v p j + chiPart t c1 u v p j)).sum := by
  let found (p : ℕ) := packs.tables.find? fun t ↦ t.first ≤ p ∧ p < t.first + t.count
  have hpack : ∀ t p, t.first ≤ p → found p = some t →
      ∑ j ∈ range 25, ∑ l ∈ range 25, ∑ z ∈ range 64, wt u v p j l z * ofK (residualAt packs c1 p j l z) =
      inPart packs c1 u v p + outPart packs c1 u v p +
        ∑ j ∈ range 24, (ownPart t c1 u v (p - t.first) j + chiPart t c1 u v (p - t.first) j) := fun t p hp h ↦ by
    obtain ⟨q, rfl⟩ : ∃ q, p = t.first + q := ⟨p - t.first, by omega⟩
    simp only [residualAt, found] at h ⊢
    rw [h]
    dsimp only
    rw [Nat.add_sub_cancel_left]
    exact transition_pack packs t c1 u v q
  have hraw : ∀ p, found p = none →
      ∑ j ∈ range 25, ∑ l ∈ range 25, ∑ z ∈ range 64, wt u v p j l z * ofK (residualAt packs c1 p j l z) =
        inPart packs c1 u v p + outPart packs c1 u v p := fun p h ↦ by
    simp only [residualAt, found] at h ⊢
    rw [h]
    dsimp only
    rw [sum_range_succ, sum_range_succ', sum_eq_zero fun j hj ↦ sum_eq_zero fun l _ ↦ sum_eq_zero fun z _ ↦ by
      have := mem_range.mp hj
      simp only [rawResidual, Nat.add_one_ne_zero, show j + 1 ≠ 24 by omega, ↓reduceIte, ofK_zero, mul_zero],
      zero_add]
    simp only [rawResidual, ↓reduceIte, show (24 : ℕ) ≠ 0 by decide, inPart, outPart]
    rw [sum_thetaWord]
    rfl
  have hin : ∀ t : Table, ∀ p, t.first ≤ p → p < t.first + t.count →
      decide (t.first ≤ p ∧ p < t.first + t.count) = true := fun t p h1 h2 ↦ decide_eq_true ⟨h1, h2⟩
  rw [transition]
  cases h : packs.overflow
  · have hT := tables_one packs h
    simp only [hT, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [show (⟨0, packs.log, packs.log, 0⟩ : Table).count = packs.count from rfl, ← sum_add_distrib]
    refine sum_congr rfl fun p hp ↦ ?_
    have hf : found p = some ⟨0, packs.log, packs.log, 0⟩ := by
      simp only [found, hT]
      exact List.find?_cons_of_pos (hin _ _ (Nat.zero_le _) (by simpa [Table.count, Packs.count] using hp))
    rw [hpack _ p (Nat.zero_le _) hf, Nat.sub_zero]
  · obtain ⟨k, hk⟩ : ∃ k, packs.log = k + 3 := ⟨packs.log - 3, by have := hv h; omega⟩
    have hT := tables_two packs h
    rw [hk, show k + 3 - 1 = k + 2 by omega, show k + 3 - 3 = k by omega] at hT
    have e2 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [pow_add]; ring
    have hc : packs.count = 4 * 2 ^ k + 2 ^ k + 3 * 2 ^ k := by rw [Packs.count, hk, pow_add]; ring
    simp only [hT, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Table.count, e2]
    rw [hc, sum_range_add, sum_range_add, sum_range_add, sum_range_add]
    have h1 : ∀ p ∈ range (4 * 2 ^ k), found p = some ⟨0, k + 2, k, 0⟩ := fun p hp ↦ by
      simp only [found, hT]
      exact List.find?_cons_of_pos (hin _ _ (Nat.zero_le _) (by simp only [Table.count, e2]; simpa using hp))
    have h2 : ∀ p ∈ range (2 ^ k), found (4 * 2 ^ k + p) = some ⟨4 * 2 ^ k, k, k, 5 * 2 ^ (k + 2 + 13)⟩ :=
      fun p hp ↦ by
        have := mem_range.mp hp
        have n1 : ¬ (0 ≤ 4 * 2 ^ k + p ∧ 4 * 2 ^ k + p < 0 + 4 * 2 ^ k) := by omega
        have p2 : 4 * 2 ^ k ≤ 4 * 2 ^ k + p ∧ 4 * 2 ^ k + p < 4 * 2 ^ k + 2 ^ k := by omega
        simp only [found, hT, e2, List.find?_cons, Table.count, n1, p2, and_self, decide_true, decide_false]
    have h3 : ∀ p ∈ range (3 * 2 ^ k), found (4 * 2 ^ k + 2 ^ k + p) = none := fun p hp ↦ by
      have n1 : ¬ (0 ≤ 4 * 2 ^ k + 2 ^ k + p ∧ 4 * 2 ^ k + 2 ^ k + p < 0 + 4 * 2 ^ k) := by omega
      have n2 : ¬ (4 * 2 ^ k ≤ 4 * 2 ^ k + 2 ^ k + p ∧ 4 * 2 ^ k + 2 ^ k + p < 4 * 2 ^ k + 2 ^ k) := by omega
      simp only [found, hT, e2, List.find?_cons, List.find?_nil, Table.count, n1, n2, decide_false]
    have S1 : ∑ p ∈ range (4 * 2 ^ k), ∑ j ∈ range 25, ∑ l ∈ range 25, ∑ z ∈ range 64,
        wt u v p j l z * ofK (residualAt packs c1 p j l z) =
          ∑ p ∈ range (4 * 2 ^ k), (inPart packs c1 u v p + outPart packs c1 u v p +
            ∑ j ∈ range 24, (ownPart ⟨0, k + 2, k, 0⟩ c1 u v p j + chiPart ⟨0, k + 2, k, 0⟩ c1 u v p j)) :=
      sum_congr rfl fun p hp ↦ by rw [hpack _ p (Nat.zero_le _) (h1 p hp), Nat.sub_zero]
    have S2 : ∑ p ∈ range (2 ^ k), ∑ j ∈ range 25, ∑ l ∈ range 25, ∑ z ∈ range 64,
        wt u v (4 * 2 ^ k + p) j l z * ofK (residualAt packs c1 (4 * 2 ^ k + p) j l z) =
          ∑ p ∈ range (2 ^ k), (inPart packs c1 u v (4 * 2 ^ k + p) + outPart packs c1 u v (4 * 2 ^ k + p) +
            ∑ j ∈ range 24, (ownPart ⟨4 * 2 ^ k, k, k, 5 * 2 ^ (k + 2 + 13)⟩ c1 u v p j +
              chiPart ⟨4 * 2 ^ k, k, k, 5 * 2 ^ (k + 2 + 13)⟩ c1 u v p j)) :=
      sum_congr rfl fun p hp ↦ by
        rw [hpack _ (4 * 2 ^ k + p) (Nat.le_add_right _ _) (h2 p hp), Nat.add_sub_cancel_left]
    have S3 : ∑ p ∈ range (3 * 2 ^ k), ∑ j ∈ range 25, ∑ l ∈ range 25, ∑ z ∈ range 64,
        wt u v (4 * 2 ^ k + 2 ^ k + p) j l z * ofK (residualAt packs c1 (4 * 2 ^ k + 2 ^ k + p) j l z) =
          ∑ p ∈ range (3 * 2 ^ k),
            (inPart packs c1 u v (4 * 2 ^ k + 2 ^ k + p) + outPart packs c1 u v (4 * 2 ^ k + 2 ^ k + p)) :=
      sum_congr rfl fun p hp ↦ hraw _ (h3 p hp)
    rw [S1, S2, S3]
    simp only [sum_add_distrib]
    abel

/-- The unit factors of twist `k`. -/
def unitFactors (k : ℕ) : List E := (List.range 64).map fun i ↦ if i = k then 1 else 0

theorem unitFactors_length (k : ℕ) : (unitFactors k).length = 64 := by simp [unitFactors]

theorem unitFactors_getD (k : ℕ) {i : ℕ} (hi : i < 64) : (unitFactors k).getD i 0 = if i = k then 1 else 0 := by
  simp [unitFactors, hi]

theorem psi_zero (k : ℕ) : psi 0 k = 0 := by simp [psi_eq]

/-- A sum over the unit factors picks twist `k`. -/
theorem sum_unitFactors (k : ℕ) (hk : k < 64) (F : ℕ → E) :
    ∑ i ∈ range (unitFactors k).length, (unitFactors k).getD i 0 * F i = F k := by
  rw [unitFactors_length, sum_eq_single k (fun i hi hik ↦ by
    rw [unitFactors_getD k (mem_range.mp hi)]; simp [hik]) (fun h ↦ absurd (mem_range.mpr hk) h),
    unitFactors_getD k hk]
  simp

/-! ## The rows' sum by parts -/

/-- The word of column `σ` of table `t` at `row`. -/
def slotWord (σ row : ℕ) : E := ofK (c1 (t.start + σ * 2 ^ t.rowVars + row))

/-- The raw lanes' word at `row`. -/
def rawWord (row : ℕ) : E := ofK (c1 (packs.bWords + row))

theorem slotWord_eq {x : ℕ} (hx : x < 5) (p j y z : ℕ) :
    slotWord t c1 x (t.row p j y z) = ofK (packWord t c1 p j (x + 5 * y) z) := by
  rw [slotWord, packWord, show (x + 5 * y) % 5 = x by omega, show (x + 5 * y) / 5 = y by omega]

theorem rawRows_eq : 64 * packs.calls = 2 ^ (packs.callVars + 6) := by
  rw [Packs.calls, pack, show packs.callVars + 6 = packs.log + 10 from rfl, pow_add]; ring

/-- A table's part of the rows' sum. -/
def tableSum (f : List E) : E :=
  f.getD 0 0 * ∑ x ∈ range 5, pair (2 ^ t.rowVars) (slotWord t c1 x) (linearWeight t u v x) +
    ∑ x ∈ range 5, pair (2 ^ t.rowVars) (fun row ↦ slotWord t c1 ((x + 1) % 5) row * slotWord t c1 ((x + 2) % 5) row)
      (productWeight t u v f x)

theorem rowSum_eq (f : List E) : rowSum packs u v f c1 =
    (packs.tables.map fun t ↦ tableSum t c1 u v f).sum + pair (64 * packs.calls) (rawWord packs c1)
      (rawWeight packs u v f) := by
  simp only [rowSum, tableSum, pair, rawWord, slotWord]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine congrArg List.sum (List.map_congr_left fun t _ ↦ ?_)
    simp only [sum_add_distrib, mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_ <;>
      · rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  · exact sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- A sum over twists moves into a sum over the tables. -/
theorem sum_listSum (s : Finset ℕ) (l : List Table) (g : ℕ → Table → E) :
    ∑ k ∈ s, (l.map (g k)).sum = (l.map fun t ↦ ∑ k ∈ s, g k t).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]

theorem psi_listSum (l : List Table) (g : Table → E) (k : ℕ) :
    psi (l.map g).sum k = (l.map fun t ↦ psi (g t) k).sum := by
  induction l with
  | nil => simp [psi_zero]
  | cons t l ih => simp only [List.map_cons, List.sum_cons, psi_add, ih]

/-- **The claim by parts.** The linear words are in twist `0`, the raw lanes and the products in every twist. -/
theorem claimOf_bundle : claimOf 64 (bundle packs c1 u v) =
    (packs.tables.map fun t ↦ ∑ x ∈ range 5, pair (2 ^ t.rowVars) (slotWord t c1 x) (linearWeight t u v x)).sum +
      ∑ k ∈ range 64, psi (pair (64 * packs.calls) (rawWord packs c1) (rawWeight packs u v (unitFactors k))) k +
      (packs.tables.map fun t ↦ ∑ k ∈ range 64, psi (∑ x ∈ range 5, pair (2 ^ t.rowVars)
        (fun row ↦ slotWord t c1 ((x + 1) % 5) row * slotWord t c1 ((x + 2) % 5) row)
        (productWeight t u v (unitFactors k) x)) k).sum := by
  simp only [claimOf, show ∀ k, bundle packs c1 u v k = rowSum packs u v (unitFactors k) c1 from fun _ ↦ rfl,
    rowSum_eq, tableSum, psi_add, psi_listSum, sum_add_distrib, sum_listSum]
  rw [List.sum_map_add, add_right_comm]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg List.sum (List.map_congr_left fun t _ ↦ ?_)) rfl) rfl
  rw [sum_eq_single 0 (fun k _ hk ↦ by rw [unitFactors_getD k (by norm_num)]; simp [Ne.symm hk, psi_zero])
    (by simp), unitFactors_getD 0 (by norm_num)]
  simp [psi]

/-- **The linear words** of a table are round `j`'s own words and the linear words of χ. -/
theorem claim_linear (ht : t.pageLog ≤ t.log) :
    ∑ x ∈ range 5, pair (2 ^ t.rowVars) (slotWord t c1 x) (linearWeight t u v x) =
      ∑ p ∈ range t.count, ∑ j ∈ range 24, (ownPart t c1 u v p j + linPart t c1 u v p j) := by
  rw [sum_congr rfl fun x _ ↦ pair_linearWeight t ht (slotWord t c1 x) u v x, sum_comm]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_add_distrib, add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [sum_comm]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun z _ ↦ ?_
    have hm : keccakPi l % 5 ∈ range 5 := mem_range.mpr (Nat.mod_lt _ (by norm_num))
    rw [sum_ite_eq]
    simp only [hm, ↓reduceIte]
    rfl
  · rw [sum_comm]
    exact sum_congr rfl fun y _ ↦ sum_congr rfl fun x hx ↦ sum_congr rfl fun z _ ↦ by
      rw [slotWord_eq t c1 (mem_range.mp hx)]

/-- **The products** of a table come back from the twists as `Dec`. -/
theorem claim_product (ht : t.pageLog ≤ t.log) :
    ∑ k ∈ range 64, psi (∑ x ∈ range 5, pair (2 ^ t.rowVars)
        (fun row ↦ slotWord t c1 ((x + 1) % 5) row * slotWord t c1 ((x + 2) % 5) row)
        (productWeight t u v (unitFactors k) x)) k =
      ∑ p ∈ range t.count, ∑ j ∈ range 24, prodPart t c1 u v p j := by
  have hq : ∀ k ∈ range 64, ∀ x ∈ range 5, psi (pair (2 ^ t.rowVars)
        (fun row ↦ slotWord t c1 ((x + 1) % 5) row * slotWord t c1 ((x + 2) % 5) row)
        (productWeight t u v (unitFactors k) x)) k =
      ∑ p ∈ range t.count, ∑ j ∈ range 24, ∑ y ∈ range 5, ∑ z ∈ range 64,
        chiWeight u v (t.first + p) j (x + 5 * y) z * psi (ofK (dualDecode k *
          (packWord t c1 p j ((x + 1) % 5 + 5 * y) z * packWord t c1 p j ((x + 2) % 5 + 5 * y) z))) k := by
    intro k hk x _
    have hk' : k ≤ 192 := by simp only [mem_range] at hk; omega
    rw [pair_productWeight t ht]
    simp only [mul_assoc]
    rw [sum_unitFactors k (mem_range.mp hk)]
    simp only [mul_sum, psi_sum]
    refine sum_congr rfl fun p _ ↦ sum_congr rfl fun j _ ↦ sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ ?_
    rw [slotWord_eq t c1 (Nat.mod_lt _ (by norm_num)), slotWord_eq t c1 (Nat.mod_lt _ (by norm_num))]
    simp only [psi_mul, psi_phi _ hk', ofK_mul]
    ring
  rw [sum_congr rfl fun k hk ↦ by rw [psi_sum, sum_congr rfl (hq k hk)], sum_comm5, sum_comm3]
  refine sum_congr rfl fun p _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [prodPart]
  refine sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ sum_congr rfl fun z _ ↦ ?_
  rw [← mul_sum, sum_psi_dualDecode]

theorem lane_input (c : ℕ) {l : ℕ} (hl : l < 25) :
    LeanVM.Semantics.Keccak.lane (input packs c1 c) l = (rawLane packs c1 l c).lane := by
  simp [LeanVM.Semantics.Keccak.lane, input, hl]

theorem lane_output (c : ℕ) {l : ℕ} (hl : l < 25) :
    LeanVM.Semantics.Keccak.lane (output packs c1 c) l = (rawLane packs c1 (25 + l) c).lane := by
  simp [LeanVM.Semantics.Keccak.lane, output, hl]

theorem rawWord_eq (p i l : ℕ) :
    rawWord packs c1 (l * packs.calls + 16 * p + i) = ofK (rawLane packs c1 l (16 * p + i)) := by
  rw [rawWord, rawLane, add_assoc (l * packs.calls), add_assoc]

/-- The bits of the sixteen calls, back in a word. -/
theorem sum_unit_bits (R : E) (b : ℕ → Bool) :
    ∑ i ∈ range 16, ofK (unit i) * R * ofK (if b i then 1 else 0) = R * ofK (embed b) := by
  rw [embed_eq_sum, ofK_sum, mul_sum]
  exact sum_congr rfl fun i _ ↦ by cases b i <;> simp [mul_comm]

/-- **The raw lanes** come back from the twists as their bits, the inputs and the outputs. -/
theorem claim_raw :
    ∑ k ∈ range 64, psi (pair (64 * packs.calls) (rawWord packs c1) (rawWeight packs u v (unitFactors k))) k =
      ∑ p ∈ range packs.count, (inPart packs c1 u v p + outPart packs c1 u v p) := by
  have hq : ∀ k ∈ range 64, psi (pair (64 * packs.calls) (rawWord packs c1) (rawWeight packs u v (unitFactors k))) k =
      ∑ p ∈ range packs.count, ∑ i ∈ range 16, ∑ l ∈ range 50, ∑ z ∈ range 64,
        ofK (unit i) * rawBitWeight u v p l z * psi (ofK (mu z * rawLane packs c1 l (16 * p + i))) k := by
    intro k hk
    have hk' : k ≤ 192 := by simp only [mem_range] at hk; omega
    have hu : ∀ i, psi (ofK (K.powTwoPow (unit i) k)) k = ofK (unit i) := fun i ↦ by
      rw [K.powTwoPow_eq, ofK_pow, ← phi_eq, psi_phi _ hk']
    rw [pair_rawWeight packs (rawRows_eq packs).ge, sum_unitFactors k (mem_range.mp hk)]
    simp only [mul_sum, sum_mul, psi_sum]
    refine sum_congr rfl fun p _ ↦ sum_congr rfl fun i _ ↦ sum_congr rfl fun l _ ↦ sum_congr rfl fun z _ ↦ ?_
    rw [rawWord_eq]
    simp only [psi_mul, psi_phi _ hk', hu, ofK_mul]
    ring
  rw [sum_congr rfl hq, sum_comm]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [sum_comm3]
  have hb : ∀ i l z, z < 64 → ∑ k ∈ range 64,
      ofK (unit i) * rawBitWeight u v p l z * psi (ofK (mu z * rawLane packs c1 l (16 * p + i))) k =
      ofK (unit i) * rawBitWeight u v p l z *
        ofK (if (rawLane packs c1 l (16 * p + i)).lane.toNat.testBit z then 1 else 0) :=
    fun i l z hz ↦ by rw [← mul_sum, sum_psi_mu _ hz]; split_ifs <;> simp
  rw [sum_congr rfl fun i _ ↦ sum_congr rfl fun l _ ↦ sum_congr rfl fun z hz ↦ hb i l z (mem_range.mp hz), sum_comm]
  rw [sum_congr rfl fun l _ ↦ sum_comm, sum_congr rfl fun l _ ↦ sum_congr rfl fun z _ ↦ sum_unit_bits _ _,
    show 50 = 25 + 25 from rfl, sum_range_add, inPart, outPart]
  refine congrArg₂ (· + ·) (sum_congr rfl fun l hl ↦ sum_congr rfl fun z _ ↦ ?_)
    (sum_congr rfl fun l hl ↦ sum_congr rfl fun z _ ↦ ?_)
  · simp only [rawBitWeight, mem_range.mp hl, ↓reduceIte, laneWord, packInputs,
      lane_input packs c1 _ (mem_range.mp hl)]
  · simp only [rawBitWeight, show ¬25 + l < 25 by omega, ↓reduceIte, Nat.add_sub_cancel_left, laneWord, packOutputs,
      lane_output packs c1 _ (mem_range.mp hl)]

/-- **The Frobenius form.** The weighted sum is `C_ι` plus the claim of the bundle. -/
theorem frobeniusForm (hv : packs.overflow → 3 ≤ packs.log) : FrobeniusForm packs := by
  intro c1 u v
  have ht : ∀ t ∈ packs.tables,
      ∑ p ∈ range t.count, ∑ j ∈ range 24, (ownPart t c1 u v p j + chiPart t c1 u v p j) =
        ∑ p ∈ range t.count, ∑ j ∈ range 24, iotaPart u v (t.first + p) j +
          (∑ x ∈ range 5, pair (2 ^ t.rowVars) (slotWord t c1 x) (linearWeight t u v x) +
            ∑ k ∈ range 64, psi (∑ x ∈ range 5, pair (2 ^ t.rowVars)
              (fun row ↦ slotWord t c1 ((x + 1) % 5) row * slotWord t c1 ((x + 2) % 5) row)
              (productWeight t u v (unitFactors k) x)) k) := fun t htm ↦ by
    rw [claim_linear t c1 u v (pageLog_le packs t htm), claim_product t c1 u v (pageLog_le packs t htm)]
    simp only [chiPart_eq, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by abel
  rw [transition_eq packs c1 u v hv, roundConstants_eq, claimOf_bundle, claim_raw, List.map_congr_left ht,
    List.sum_map_add, List.sum_map_add]
  abel

/-! ## The folds end at the rows' sum -/

theorem factors_cons (lam : E) (rest : List E) :
    factors (lam :: rest) =
      factors rest ++ (List.range (factors rest).length).map fun i ↦ (factors rest).getD i 0 * phi lam i := by
  simp [factors, List.foldl_append]

theorem factors_length : ∀ lams : List E, (factors lams).length = 2 ^ lams.length
  | [] => rfl
  | lam :: rest => by rw [factors_cons, List.length_append, List.length_map, List.length_range, factors_length rest,
      List.length_cons, pow_succ, mul_two]

/-- The folds of `n = 2^(m − 1), …, 1` end at the factors' sum of the bundle. -/
theorem foldl_folds : ∀ (lams : List E) (t : ℕ → E),
    (((List.range lams.length).reverse.map (2 ^ ·)).zip lams).foldl (fun t nl ↦ foldBundle nl.1 t nl.2) t 0 =
      ∑ k ∈ range (2 ^ lams.length), (factors lams).getD k 0 * t k
  | [], t => by simp [factors]
  | lam :: rest, t => by
    rw [List.length_cons, List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.zip_cons_cons, List.foldl_cons, foldl_folds rest, factors_cons, pow_succ, mul_two,
      sum_range_add, ← sum_add_distrib]
    have hlen := factors_length rest
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' : k < (factors rest).length := by rw [hlen]; exact mem_range.mp hk
    rw [List.getD_append _ _ _ _ hk', List.getD_append_right _ _ _ _ (by omega), foldBundle,
      show 2 ^ rest.length + k - (factors rest).length = k by omega]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk', Option.map_some,
      Option.getD_some]
    rw [add_comm k]
    ring

/-- The rows' sum is linear in the factors. -/
theorem sum_rowSum (f : List E) (hf : f.length = 64) :
    ∑ k ∈ range 64, f.getD k 0 * rowSum packs u v (unitFactors k) c1 = rowSum packs u v f c1 := by
  have hlin : ∑ k ∈ range 64, f.getD k 0 * (unitFactors k).getD 0 0 = f.getD 0 0 := by
    rw [sum_eq_single 0 (fun k _ hk ↦ by rw [unitFactors_getD k (by norm_num)]; simp [Ne.symm hk]) (by simp),
      unitFactors_getD 0 (by norm_num)]
    simp
  have hraw : ∀ row, rawWeight packs u v f row = ∑ k ∈ range 64, f.getD k 0 * rawWeight packs u v (unitFactors k) row :=
    fun row ↦ by
      simp only [rawWeight]
      rw [hf]
      exact sum_congr rfl fun k hk ↦ by rw [sum_unitFactors k (mem_range.mp hk)]
  have hprod : ∀ t x row, productWeight t u v f x row =
      ∑ k ∈ range 64, f.getD k 0 * productWeight t u v (unitFactors k) x row := fun t x row ↦ by
    simp only [productWeight, mul_assoc]
    rw [hf]
    exact sum_congr rfl fun k hk ↦ by rw [sum_unitFactors k (mem_range.mp hk)]
  have htab : ∀ t, ∑ k ∈ range 64, f.getD k 0 * tableSum t c1 u v (unitFactors k) = tableSum t c1 u v f := fun t ↦ by
    simp only [tableSum, mul_add, sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [← hlin, sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring
    · simp only [pair, mul_sum]
      rw [sum_comm]; refine sum_congr rfl fun x _ ↦ ?_
      rw [sum_comm]; refine sum_congr rfl fun row _ ↦ ?_
      rw [hprod, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  have hr : ∑ k ∈ range 64,
      f.getD k 0 * pair (64 * packs.calls) (rawWord packs c1) (rawWeight packs u v (unitFactors k)) =
      pair (64 * packs.calls) (rawWord packs c1) (rawWeight packs u v f) := by
    simp only [pair, mul_sum, hraw]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  simp only [rowSum_eq, mul_add, sum_add_distrib, ← List.sum_map_mul_left, sum_listSum, htab, hr]

/-- **The folds end at the rows' sum.** -/
theorem foldsEnd : FoldsEnd packs := by
  intro c1 u v lams hl
  have h := foldl_folds lams (bundle packs c1 u v)
  rw [hl] at h
  rw [foldsOf, show folds = (List.range 6).reverse.map (2 ^ ·) from rfl, h, ← sum_rowSum packs c1 u v _
    (by rw [factors_length, hl]; rfl)]
  rfl

end Pi1.Proof

end
