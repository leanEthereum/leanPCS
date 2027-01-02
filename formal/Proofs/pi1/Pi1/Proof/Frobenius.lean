module

public import Pi1.Proof.TerminalEq
public import Pi1.Proof.Dual
public import Pi1.Proof.Pages

/-!
# The Frobenius form

The weighted sum of the residuals moves each equation's weight onto the words it reads. For θ, `sum_thetaWord`
applies `θᵀ`. For χ, `chiPart_eq` uses `along_eq` and `sum_rot5` to reindex `B_j[x + 2]` by `x`. The linear words
carry `linearWeight`, the raw lanes carry `rawWeight` and the products carry `productWeight`. The decoded words
and the bits of a raw lane come back from the twists through the dual basis (`sum_psi_dualDecode`, `sum_psi_mu`).
This gives **`frobeniusForm`**.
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
theorem transition_pack (packs : Packs) (t : Table) (c1 b : Trace) (u v : E) (p : ℕ) :
    ∑ j ∈ range 25, ∑ l ∈ range 25, ∑ z ∈ range 64, wt u v (t.first + p) j l z *
        ofK (residual (packInputs packs c1 (t.first + p)) (packOutputs packs c1 (t.first + p))
          (packWord t b p) j l z) =
      inPart packs c1 u v (t.first + p) + outPart packs c1 u v (t.first + p) +
        ∑ j ∈ range 24, (ownPart t b u v p j + chiPart t b u v p j) := by
  have h0 : ∑ l ∈ range 25, ∑ z ∈ range 64, wt u v (t.first + p) 0 l z *
      ofK (residual (packInputs packs c1 (t.first + p)) (packOutputs packs c1 (t.first + p))
        (packWord t b p) 0 l z) = ownPart t b u v p 0 + inPart packs c1 u v (t.first + p) := by
    simp only [Spec.Pi1.Keccak.residual, ↓reduceIte, ofK_add, mul_add, sum_add_distrib]
    rw [sum_thetaWord]; rfl
  have hs : ∀ j ∈ range 23, ∑ l ∈ range 25, ∑ z ∈ range 64, wt u v (t.first + p) (j + 1) l z *
      ofK (residual (packInputs packs c1 (t.first + p)) (packOutputs packs c1 (t.first + p))
        (packWord t b p) (j + 1) l z) = ownPart t b u v p (j + 1) + chiPart t b u v p j := by
    intro j hj
    have hj' : j + 1 < 24 := by simp only [mem_range] at hj; omega
    simp only [Spec.Pi1.Keccak.residual, Nat.add_one_ne_zero, hj', ↓reduceIte, Nat.add_sub_cancel, ofK_add, mul_add,
      sum_add_distrib]
    rw [sum_thetaWord, chiPart]
    refine congrArg (_ + ·) (sum_congr rfl fun l _ ↦ sum_congr rfl fun z _ ↦ ?_)
    simp only [chiWeight, mem_range.mp hj, ↓reduceIte]
  have h24 : ∑ l ∈ range 25, ∑ z ∈ range 64, wt u v (t.first + p) 24 l z *
      ofK (residual (packInputs packs c1 (t.first + p)) (packOutputs packs c1 (t.first + p))
        (packWord t b p) 24 l z) = outPart packs c1 u v (t.first + p) + chiPart t b u v p 23 := by
    simp only [Spec.Pi1.Keccak.residual, Nat.reduceEqDiff, lt_self_iff_false, ↓reduceIte, ofK_add, mul_add,
      sum_add_distrib]
    rfl
  rw [sum_range_succ _ 24, sum_range_succ' _ 23, sum_congr rfl hs, h0, h24, sum_add_distrib]
  conv_rhs => rw [sum_add_distrib, sum_range_succ' (fun j ↦ ownPart t b u v p j),
    sum_range_succ (fun j ↦ chiPart t b u v p j)]
  abel

/-- Split one sum on the raw pack range at all page boundaries. -/
theorem Consecutive.sum {a b n : ℕ} {vs : List View} (h : Consecutive a b vs) (hn : b ≤ n)
    (F : ℕ → View → E) :
    (∑ i ∈ range (n - a), ((vs.find? (holds (a + i))).map (F (a + i))).getD 0) =
      (vs.map fun v ↦ ∑ i ∈ range v.1.count, F (v.1.first + i) v).sum := by
  induction vs generalizing a with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨t, c⟩ := v
    unfold Consecutive at h
    obtain ⟨rfl, ht⟩ := h
    have hb := ht.le.trans hn
    have hn' : n - t.first = t.count + (n - (t.first + t.count)) := by omega
    rw [hn', sum_range_add, List.map_cons, List.sum_cons, ← ih ht]
    refine congrArg₂ (· + ·) (sum_congr rfl fun i hi ↦ ?_) (sum_congr rfl fun i _ ↦ ?_)
    · have hi' : i < t.count := mem_range.mp hi
      have hp : holds (t.first + i) (t, c) = true := decide_eq_true ⟨by simp, by dsimp; omega⟩
      rw [List.find?_cons_of_pos hp]
      rfl
    · have hp : holds (t.first + (t.count + i)) (t, c) = false := by simp [holds, ← Nat.add_assoc]
      rw [List.find?_cons_of_neg (by rw [hp]; decide), Nat.add_assoc]

def viewPart (u v : E) (p : ℕ) (a : View) : E :=
  ∑ j ∈ range 24, (ownPart a.1 a.2 u v (p - a.1.first) j + chiPart a.1 a.2 u v (p - a.1.first) j)

def pagePart (u v : E) (a : View) : E :=
  ∑ p ∈ range a.1.count, ∑ j ∈ range 24, (ownPart a.1 a.2 u v p j + chiPart a.1 a.2 u v p j)

theorem transition_at (s : Packs) (c : Trace) (u v : E) (p : ℕ) :
    (∑ j ∈ range 25, ∑ l ∈ range 25, ∑ z ∈ range 64, wt u v p j l z * ofK (residualAt s c p j l z)) =
      inPart s c u v p + outPart s c u v p +
        (((s.views c).find? (holds p)).map (viewPart u v p)).getD 0 := by
  unfold residualAt
  cases h : (s.views c).find? (holds p) with
  | none =>
    simp only [Option.map_none, Option.getD_none, add_zero]
    rw [sum_range_succ, sum_range_succ', sum_eq_zero fun j hj ↦ sum_eq_zero fun l _ ↦ sum_eq_zero fun z _ ↦ by
      have := mem_range.mp hj
      simp only [rawResidual, Nat.add_one_ne_zero, show j + 1 ≠ 24 by omega, ↓reduceIte, ofK_zero, mul_zero],
      zero_add]
    simp only [rawResidual, ↓reduceIte, show (24 : ℕ) ≠ 0 by decide, inPart, outPart]
    rw [sum_thetaWord]
  | some a =>
    obtain ⟨t, b⟩ := a
    have hhold : holds p (t, b) = true := List.find?_some h
    simp only [holds, decide_eq_true_eq] at hhold
    have hle : t.first ≤ p := hhold.1
    have he := transition_pack s t c b u v (p - t.first)
    rw [Nat.add_sub_of_le hle] at he
    exact he

theorem transition_eq (s : Packs) (c : Trace) (u v : E) (hv : s.overflow → 3 ≤ s.log) :
    transition s c u v =
      (∑ p ∈ range s.count, (inPart s c u v p + outPart s c u v p)) +
        ((s.views c).map (pagePart u v)).sum := by
  have hvw := (views_consecutive s c).sum (tablePacks_le_count _ hv) (viewPart u v)
  simp only [Nat.sub_zero, Nat.zero_add, viewPart, Nat.add_sub_cancel_left] at hvw
  rw [transition, sum_congr rfl (fun p _ ↦ transition_at s c u v p), sum_add_distrib]
  exact congrArg (_ + ·) hvw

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

def packRun (u : E) (first log : ℕ) : E :=
  u ^ first * (List.range log).foldl (fun acc i ↦ acc * (1 + u ^ 2 ^ i)) 1

def packSum (u : E) (t : Table) : E :=
  let own := packRun u t.first t.log
  if t.nestedPacks = 0 then own else own + packRun u (t.first + t.count) t.nestedPacks.log2

theorem packSum_views (t : Table) (c : Trace) (u : E) :
    packSum u t = ((t.views c).map fun a ↦ packRun u a.1.first a.1.log).sum := by
  by_cases hs : 0 < t.nestedPacks
  · have hlog : t.nestedPacks.log2 = t.log - 4 := by rw [(nested_size hs).2.1, Nat.log2_two_pow]
    simp [packSum, Table.views, hs, ne_of_gt hs, hlog, Table.nestedTable]
  · simp [packSum, Table.views, Nat.eq_zero_of_not_pos hs]

def pageIota (u v : E) (a : View) : E :=
  ∑ p ∈ range a.1.count, ∑ j ∈ range 24, iotaPart u v (a.1.first + p) j

theorem roundConstants_eq (s : Packs) (c : Trace) (u v : E) :
    roundConstants s u v = ((s.views c).map (pageIota u v)).sum := by
  have hp : (s.tables.map (packSum u)).sum =
      ((s.views c).map fun a ↦ packRun u a.1.first a.1.log).sum := by
    unfold Packs.views
    induction s.tables with
    | nil => rfl
    | cons a as ih => simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
        List.sum_append, packSum_views a c u, ih]
  unfold roundConstants
  change _ * (s.tables.map (packSum u)).sum * _ = _
  rw [hp]
  simp only [Pi1.Proof.sum_eq, packRun, foldl_mul_range, one_mul, prod_one_add_pow]
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun a _ ↦ ?_
  rw [mul_left_comm, mul_comm _ (∑ p ∈ range (2 ^ a.1.log), u ^ p), ← mul_assoc, mul_sum (range (2 ^ a.1.log)),
    sum_mul, sum_mul]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [← pow_add, mul_sum, sum_mul]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [iotaPart, mul_sum, mul_sum, sum_mul]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [chiWeight_zero u v (a.1.first + p) (mem_range.mp hj)]
  split_ifs <;> ring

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

theorem slotWord_eq {x : ℕ} (hx : x < 5) (p j y z : ℕ) :
    slotWord t c1 x (t.row p j y z) = ofK (packWord t c1 p j (x + 5 * y) z) := by
  rw [slotWord, packWord, Table.column, show (x + 5 * y) % 5 = x by omega, show (x + 5 * y) / 5 = y by omega]

theorem rawRows_eq : 64 * packs.calls = 2 ^ (packs.callVars + 6) := by
  rw [Packs.calls, pack, show packs.callVars + 6 = packs.log + 10 from rfl, pow_add]; ring

/-- A table's part of the rows' sum. -/
def ownTableSum (f : List E) : E :=
  f.getD 0 0 * ∑ x ∈ range 5, pair (2 ^ t.rowVars) (slotWord t c1 x) (ownLinearWeight t u v x) +
    ∑ x ∈ range 5, pair (2 ^ t.rowVars) (fun row ↦ slotWord t c1 ((x + 1) % 5) row * slotWord t c1 ((x + 2) % 5) row)
      (ownProductWeight t u v f x)

section Views

variable {t}
variable {s : Packs}

theorem pair_dense (hp : t.pageLog = t.log) (hs : 0 < t.nestedPacks) (c : Trace)
    (F : (ℕ → E) → E) (w : Table → ℕ → E) :
    pair (2 ^ t.rowVars) (fun i ↦ F fun x ↦ slotWord t c x i) (dense t w) =
      pair (2 ^ t.rowVars) (fun i ↦ F fun x ↦ slotWord t c x i) (w t) +
      pair (2 ^ t.nestedTable.rowVars) (fun i ↦ F fun x ↦ slotWord t.nestedTable (t.pull c) x i)
        (w t.nestedTable) := by
  rw [dense, ite_eq_left hs, pair_add, pair_scatter hp hs]
  refine congrArg (_ + ·) (sum_congr rfl fun i hi ↦ ?_)
  have hword : ∀ x, slotWord t.nestedTable (t.pull c) x i =
      slotWord t c x (t.nestedWord (i % t.nestedPacks) (i / t.nestedPacks)) := fun x ↦
    congrArg ofK (pull_get t c x (mem_range.mp hi))
  simp only [hword]

def pageSum (u v : E) (f : List E) (a : View) :=
  ownTableSum a.1 a.2 u v f

theorem tableSum_views (ht : t ∈ s.tables) (c : Trace) (u v : E) (f : List E) :
    tableSum t c u v f = ((t.views c).map (pageSum u v f)).sum := by
  by_cases hs : 0 < t.nestedPacks
  · have hp := nested_page ht hs
    have hL := fun x ↦ pair_dense hp hs c (fun b ↦ b x) (fun a ↦ ownLinearWeight a u v x)
    have hH := fun x ↦ pair_dense hp hs c (fun b ↦ b ((x + 1) % 5) * b ((x + 2) % 5))
      (fun a ↦ ownProductWeight a u v f x)
    simp only [Table.views, hs, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      tableSum, linearWeight, productWeight, hL, hH, sum_add_distrib, mul_add, pageSum, ownTableSum]
    abel
  · simp only [Table.views, hs, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      tableSum, linearWeight, productWeight, dense]
    rfl

theorem rowSum_eq (s : Packs) (c : Trace) (u v : E) (f : List E) :
    rowSum s u v f c = ((s.views c).map (pageSum u v f)).sum +
      pair (64 * s.calls) (rawWord s c) (rawWeight s u v f) := by
  unfold rowSum Packs.views
  rw [List.map_congr_left fun t ht ↦ tableSum_views ht c u v f]
  refine congrArg (· + _) ?_
  induction s.tables with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append, ih]

end Views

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

/-- **The linear words** of a table are round `j`'s own words and the linear words of χ. -/
theorem claim_linear (ht : t.pageLog ≤ t.log) :
    ∑ x ∈ range 5, pair (2 ^ t.rowVars) (slotWord t c1 x) (ownLinearWeight t u v x) =
      ∑ p ∈ range t.count, ∑ j ∈ range 24, (ownPart t c1 u v p j + linPart t c1 u v p j) := by
  rw [sum_congr rfl fun x _ ↦ pair_ownLinearWeight t ht (slotWord t c1 x) u v x, sum_comm]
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
        (ownProductWeight t u v (unitFactors k) x)) k =
      ∑ p ∈ range t.count, ∑ j ∈ range 24, prodPart t c1 u v p j := by
  have hq : ∀ k ∈ range 64, ∀ x ∈ range 5, psi (pair (2 ^ t.rowVars)
        (fun row ↦ slotWord t c1 ((x + 1) % 5) row * slotWord t c1 ((x + 2) % 5) row)
        (ownProductWeight t u v (unitFactors k) x)) k =
      ∑ p ∈ range t.count, ∑ j ∈ range 24, ∑ y ∈ range 5, ∑ z ∈ range 64,
        chiWeight u v (t.first + p) j (x + 5 * y) z * psi (ofK (dualDecode k *
          (packWord t c1 p j ((x + 1) % 5 + 5 * y) z * packWord t c1 p j ((x + 2) % 5 + 5 * y) z))) k := by
    intro k hk x _
    have hk' : k ≤ 192 := by simp only [mem_range] at hk; omega
    rw [pair_ownProductWeight t ht]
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

def pageClaim (u v : E) (a : View) : E :=
  claimOf 64 fun k ↦ pageSum u v (unitFactors k) a

theorem pagePart_eq (a : View) (ha : a.1.pageLog ≤ a.1.log) (u v : E) :
    pagePart u v a = pageIota u v a + pageClaim u v a := by
  obtain ⟨t, b⟩ := a
  have hlinear (x : E) : (∑ k ∈ range 64, psi ((unitFactors k).getD 0 0 * x) k) = x := by
    rw [sum_eq_single 0 (fun k _ hk ↦ by rw [unitFactors_getD k (by norm_num)]; simp [Ne.symm hk, psi_zero])
      (by simp), unitFactors_getD 0 (by norm_num)]
    simp [psi]
  simp only [pagePart, pageIota, pageClaim, claimOf, pageSum, ownTableSum, psi_add, sum_add_distrib,
    hlinear]
  rw [claim_linear t b u v ha, claim_product t b u v ha]
  simp only [chiPart_eq, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by abel

theorem claim_pages (vs : List View) (u v : E) :
    (∑ k ∈ range 64, psi (vs.map (pageSum u v (unitFactors k))).sum k) = (vs.map (pageClaim u v)).sum := by
  induction vs with
  | nil => simp [psi_zero]
  | cons a vs ih =>
    simp only [List.map_cons, List.sum_cons, psi_add, sum_add_distrib, ih]
    rfl

theorem claimOf_bundle (s : Packs) (c : Trace) (u v : E) :
    claimOf 64 (bundle s c u v) = ((s.views c).map (pageClaim u v)).sum +
      ∑ p ∈ range s.count, (inPart s c u v p + outPart s c u v p) := by
  simp only [claimOf, bundle, rowSum_eq, psi_add, sum_add_distrib, claim_pages]
  rw [← sum_add_distrib]
  exact congrArg (_ + ·) (claim_raw s c u v)

/-- The transition over all raw packs, including the nested calls, gives exactly the
twisted physical row sums and the two runs of round constants. -/
theorem frobeniusForm (hv : packs.overflow → 3 ≤ packs.log) : FrobeniusForm packs := by
  intro c u v
  have h : ∀ a ∈ packs.views c, pagePart u v a = pageIota u v a + pageClaim u v a := by
    rintro ⟨a, b⟩ ha
    exact pagePart_eq _ (view_pageLog ha) u v
  rw [transition_eq packs c u v hv, roundConstants_eq packs c, claimOf_bundle, List.map_congr_left h, List.sum_map_add]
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
theorem sum_rowSum (packs : Packs) (c1 : Trace) (u v : E) (f : List E) (hf : f.length = 64) :
    ∑ k ∈ range 64, f.getD k 0 * rowSum packs u v (unitFactors k) c1 = rowSum packs u v f c1 := by
  have hlin : ∑ k ∈ range 64, f.getD k 0 * (unitFactors k).getD 0 0 = f.getD 0 0 := by
    rw [sum_eq_single 0 (fun k _ hk ↦ by rw [unitFactors_getD k (by norm_num)]; simp [Ne.symm hk]) (by simp),
      unitFactors_getD 0 (by norm_num)]
    simp
  have hraw : ∀ row, rawWeight packs u v f row =
      ∑ k ∈ range 64, f.getD k 0 * rawWeight packs u v (unitFactors k) row :=
    fun row ↦ by
      simp only [rawWeight]
      rw [hf]
      exact sum_congr rfl fun k hk ↦ by rw [sum_unitFactors k (mem_range.mp hk)]
  have hprod : ∀ t x row, ownProductWeight t u v f x row =
      ∑ k ∈ range 64, f.getD k 0 * ownProductWeight t u v (unitFactors k) x row := fun t x row ↦ by
    simp only [ownProductWeight, mul_assoc]
    rw [hf]
    exact sum_congr rfl fun k hk ↦ by rw [sum_unitFactors k (mem_range.mp hk)]
  have htab : ∀ t, ∑ k ∈ range 64, f.getD k 0 * pageSum u v (unitFactors k) t = pageSum u v f t := fun t ↦ by
    rcases t with ⟨a, b⟩
    simp only [pageSum, ownTableSum, mul_add, sum_add_distrib]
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
  simp only [rowSum_eq, mul_add, sum_add_distrib, hr]
  refine congrArg (· + _) ?_
  generalize packs.views c1 = vs
  induction vs with
  | nil => simp
  | cons a vs ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib, htab, ih]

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
