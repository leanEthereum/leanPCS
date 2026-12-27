-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Spec.Mldsa.Fips204.Ntt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum

/-!
# FIPS 204's NTT and inverse in `ℤ_q`, layer by layer

`Spec.Mldsa.Fips204.ntt` and `intt` (Algorithms 41 and 42) read in `ZMod q` (`toZ`): every operation of the
standard reduces mod `q`, so in `ℤ_q` the butterflies are function updates (`step`). A layer is a fold of butterflies
on disjoint pairs `(j, j + len)`, `j` running over `pairs`, and is computed in closed form (`foldl_pairs`,
`LayerFacts`): `f j + z_j f(j + len)` at `j` and `f j − z_j f(j + len)` at `j + len` for the NTT (`nttLayerZ`),
`f j + f(j + len)` and `z'_j (f j − f(j + len))` for the inverse (`inttLayerZ`), the twiddles `zetas[m]` read in
`ℤ_q` (`zetaN`, `zetaI`, `cast_zetas`). So `toZ_ntt`: `NTT(w)` is the eight layers' composite `nttZ`, and `toZ_intt`:
`NTT⁻¹(ŵ)` is `256⁻¹` times the inverse's eight layers `inttZ`. Both outputs have their coefficients in `[0, q)`
(`Canon`), where `toZ` is injective (`eq_of_toZ`).
-/

@[expose] public section

namespace Mldsa.Fips

open Spec.Mldsa.Fips204

/-! ## The coefficients modulo `q` -/

/-- `ℤ_q`. -/
abbrev Zq := ZMod q

/-- `x mod q` is `x` in `ℤ_q`. -/
theorem cast_modQ (x : Int) : ((modQ x : Int) : Zq) = (x : Zq) := ZMod.intCast_mod x q

/-- Reading a vector after an in-bounds write. -/
theorem getElem!_set {α : Type} [Inhabited α] (w : Vector α 256) (i j : Nat) (x : α) (hj : j < 256) :
    (w.setIfInBounds j x)[i]! = if i = j then x else w[i]! := by
  by_cases hi : i < 256
  · rw [getElem!_pos (w.setIfInBounds j x) i hi, getElem!_pos w i hi, Vector.getElem_setIfInBounds hi]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  · have h : i ≠ j := by omega
    rw [getElem!_neg (w.setIfInBounds j x) i hi, getElem!_neg w i hi]
    simp [h]

/-- A polynomial's coefficients in `ℤ_q`, `0` past the 256th. -/
def toZ (w : Poly) : Nat → Zq := fun i ↦ ((w[i]! : Int) : Zq)

/-- A function of `ℕ` to `ℤ_q` zero past `256`, as `toZ` of a polynomial is. -/
def Supported (f : Nat → Zq) : Prop := ∀ x, 256 ≤ x → f x = 0

/-- `toZ` after a write. -/
theorem toZ_set (w : Poly) (j : Nat) (x : Int) (hj : j < 256) :
    toZ (w.setIfInBounds j x) = Function.update (toZ w) j (x : Zq) := by
  funext i
  simp only [toZ, getElem!_set w i j x hj, Function.update_apply]
  split <;> rfl

/-- `toZ` of the coefficients mod `q`. -/
theorem toZ_map_modQ (w : Poly) : toZ (w.map modQ) = toZ w := by
  funext i
  by_cases hi : i < 256
  · simp only [toZ, getElem!_pos (w.map modQ) i hi, getElem!_pos w i hi, Vector.getElem_map, cast_modQ]
  · simp only [toZ, getElem!_neg (w.map modQ) i hi, getElem!_neg w i hi]

/-! ## Folds -/

/-- A fold carried along a map that commutes with its steps. -/
theorem foldl_hom {α β γ : Type} (φ : α → β) (g : α → γ → α) (G : β → γ → β) :
    ∀ (l : List γ) (a : α), (∀ a, ∀ x ∈ l, φ (g a x) = G (φ a) x) → φ (l.foldl g a) = l.foldl G (φ a)
  | [], _, _ => rfl
  | x :: l, a, h => by
    rw [List.foldl_cons, List.foldl_cons, ← h a x List.mem_cons_self]
    exact foldl_hom φ g G l (g a x) fun a y hy ↦ h a y (List.mem_cons_of_mem x hy)

/-- A fold over a `flatMap` is a fold of folds. -/
theorem foldl_flatMap' {α β γ : Type} (g : α → γ → α) (h : β → List γ) :
    ∀ (l : List β) (a : α), (l.flatMap h).foldl g a = l.foldl (fun a b ↦ (h b).foldl g a) a
  | [], _ => rfl
  | b :: l, a => by rw [List.flatMap_cons, List.foldl_append, List.foldl_cons, foldl_flatMap' g h l]

/-! ## A layer: butterflies on disjoint pairs -/

/-- A butterfly on `(j, j + len)` in `ℤ_q`: `v1 j (f j) (f (j + len))` at `j`, `v2 j (f j) (f (j + len))` at
`j + len`. -/
def step (len : Nat) (v1 v2 : Nat → Zq → Zq → Zq) (f : Nat → Zq) (j : Nat) : Nat → Zq :=
  Function.update (Function.update f (j + len) (v2 j (f j) (f (j + len)))) j (v1 j (f j) (f (j + len)))

/-- A layer in closed form: `v1` at the first of a pair, `v2` at its second, `f` elsewhere. -/
def layerForm (P : List Nat) (len : Nat) (v1 v2 : Nat → Zq → Zq → Zq) (f : Nat → Zq) : Nat → Zq := fun x ↦
  if x ∈ P then v1 x (f x) (f (x + len))
  else if len ≤ x ∧ x - len ∈ P then v2 (x - len) (f (x - len)) (f x)
  else f x

/-- **A fold of butterflies on disjoint pairs is the layer's closed form**: the firsts increasing, no first the
second of another. -/
theorem foldl_pairs (len : Nat) (hlen : 0 < len) (v1 v2 : Nat → Zq → Zq → Zq) :
    ∀ (L : List Nat) (f : Nat → Zq), L.Pairwise (· < ·) → (∀ j ∈ L, ∀ j' ∈ L, j ≠ j' + len) →
      L.foldl (step len v1 v2) f = layerForm L len v1 v2 f
  | [], f, _, _ => by
    funext x
    simp only [List.foldl_nil, layerForm, List.not_mem_nil, and_false, ↓reduceIte]
  | j :: L, f, hp, hd => by
    have hjL : ∀ y ∈ L, j < y := fun y hy ↦ List.rel_of_pairwise_cons hp hy
    have hd' : ∀ y ∈ L, j ≠ y + len ∧ y ≠ j + len := fun y hy ↦
      ⟨hd j List.mem_cons_self y (List.mem_cons_of_mem j hy), hd y (List.mem_cons_of_mem j hy) j List.mem_cons_self⟩
    rw [List.foldl_cons, foldl_pairs len hlen v1 v2 L _ hp.of_cons
      (fun a ha b hb ↦ hd a (List.mem_cons_of_mem j ha) b (List.mem_cons_of_mem j hb))]
    funext x
    simp only [layerForm, step, Function.update_apply, List.mem_cons]
    by_cases h1 : x ∈ L
    · have := hjL x h1
      have := hd' x h1
      have e1 : x ≠ j := by omega
      have e2 : x ≠ j + len := this.2
      have e3 : x + len ≠ j := by omega
      simp [h1, e1, e2, e3]
    · by_cases h2 : x = j
      · subst h2
        have e : ¬ (len ≤ x ∧ x - len ∈ L) := by
          rintro ⟨hl, hm⟩
          exact (hd' _ hm).1 (by omega)
        simp [h1, e]
      · by_cases h3 : len ≤ x ∧ x - len ∈ L
        · have := hjL _ h3.2
          have := hd' _ h3.2
          have e1 : x - len ≠ j := by omega
          have e2 : x - len ≠ j + len := this.2
          have e3 : x ≠ j + len := by omega
          simp [h1, h2, h3, e1, e2, e3]
        · by_cases h4 : x = j + len
          · subst h4
            have hj : j ∉ L := fun h ↦ Nat.lt_irrefl _ (hjL j h)
            have hl : len ≠ 0 := by omega
            simp [h1, hj, hl]
          · have e : ¬ (len ≤ x ∧ (x - len = j ∨ x - len ∈ L)) := by
              rintro ⟨hl, hm | hm⟩
              · exact h4 (by omega)
              · exact h3 ⟨hl, hm⟩
            simp [h1, h2, h3, h4, e]

/-- A fold whose steps agree on the list's elements. -/
theorem foldl_ext' {α γ : Type} (g g' : α → γ → α) :
    ∀ (l : List γ) (a : α), (∀ a, ∀ x ∈ l, g a x = g' a x) → l.foldl g a = l.foldl g' a
  | [], _, _ => rfl
  | x :: l, a, h => by
    rw [List.foldl_cons, List.foldl_cons, h a x List.mem_cons_self]
    exact foldl_ext' g g' l _ fun a y hy ↦ h a y (List.mem_cons_of_mem x hy)

/-! ## The pairs of a layer -/

/-- The firsts of a layer's pairs: block `b < nb` holds `2 · len · b + i`, `i < len`, paired with `+ len`. -/
def pairs (nb len : Nat) : List Nat := (List.range nb).flatMap fun b ↦ (List.range len).map fun i ↦ 2 * len * b + i

/-- Membership in `pairs`. -/
theorem mem_pairs {nb len j : Nat} : j ∈ pairs nb len ↔ ∃ b, b < nb ∧ ∃ i, i < len ∧ 2 * len * b + i = j := by
  simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map]

/-- The firsts increase. -/
theorem pairs_pairwise (nb len : Nat) : (pairs nb len).Pairwise (· < ·) := by
  unfold pairs
  rw [List.pairwise_flatMap]
  refine ⟨fun b _ ↦ ?_, ?_⟩
  · rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h ↦ by omega
  · refine List.pairwise_lt_range.imp fun {b b'} h x hx y hy ↦ ?_
    simp only [List.mem_map, List.mem_range] at hx hy
    obtain ⟨i, hi, rfl⟩ := hx
    obtain ⟨i', hi', rfl⟩ := hy
    have h2 : 2 * len * (b + 1) ≤ 2 * len * b' := Nat.mul_le_mul_left _ h
    rw [Nat.mul_add, Nat.mul_one] at h2
    omega

/-- Membership in a layer's pairs, `len · nb = 128`: below `256`, in the first half of its block. -/
theorem pairs_char {nb len j : Nat} (hlen : 0 < len) (hnb : len * nb = 128) :
    j ∈ pairs nb len ↔ j < 256 ∧ j % (2 * len) < len := by
  rw [mem_pairs]
  constructor
  · rintro ⟨b, hb, i, hi, rfl⟩
    have h2 : 2 * len * (b + 1) ≤ 2 * len * nb := Nat.mul_le_mul_left _ hb
    rw [Nat.mul_add, Nat.mul_one] at h2
    have h3 : 2 * len * nb = 256 := by rw [Nat.mul_assoc, hnb]
    refine ⟨by omega, ?_⟩
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    exact hi
  · rintro ⟨h1, h2⟩
    refine ⟨j / (2 * len), ?_, j % (2 * len), h2, Nat.div_add_mod j (2 * len)⟩
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have : nb * (2 * len) = 256 := by rw [Nat.mul_comm, Nat.mul_assoc, hnb]
    omega

/-- The block of a pair's first: `(2 · len · b + i) / (2 · len) = b`, `i < len`. -/
theorem pair_block {len b i : Nat} (hi : i < len) : (2 * len * b + i) / (2 * len) = b := by
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]

/-- What a layer's pairs satisfy. -/
structure LayerFacts (P : List Nat) (len : Nat) : Prop where
  pos : 0 < len
  pairwise : P.Pairwise (· < ·)
  disj : ∀ j ∈ P, ∀ j' ∈ P, j ≠ j' + len
  lt : ∀ j ∈ P, j + len < 256
  out : ∀ x, 256 ≤ x → x ∉ P ∧ ¬ (len ≤ x ∧ x - len ∈ P)

/-- The pairs of a layer of `len` a power of two at most `128`, `len · nb = 128`, satisfy `LayerFacts`. -/
theorem layerFacts {nb len : Nat}
    (hl : len = 1 ∨ len = 2 ∨ len = 4 ∨ len = 8 ∨ len = 16 ∨ len = 32 ∨ len = 64 ∨ len = 128)
    (hnb : len * nb = 128) : LayerFacts (pairs nb len) len := by
  have hlen : 0 < len := by omega
  refine ⟨hlen, pairs_pairwise nb len, ?_, ?_, ?_⟩ <;> simp only [pairs_char hlen hnb] <;>
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intros <;> omega

/-- `2^(7−ℓ)`, `ℓ < 8`, is a power of two at most `128`. -/
theorem pow_cases {ℓ : Nat} (h : ℓ < 8) :
    2 ^ (7 - ℓ) = 1 ∨ 2 ^ (7 - ℓ) = 2 ∨ 2 ^ (7 - ℓ) = 4 ∨ 2 ^ (7 - ℓ) = 8 ∨ 2 ^ (7 - ℓ) = 16 ∨
      2 ^ (7 - ℓ) = 32 ∨ 2 ^ (7 - ℓ) = 64 ∨ 2 ^ (7 - ℓ) = 128 := by
  interval_cases ℓ <;> simp

/-- `2^(7−ℓ) · 2^ℓ = 128`, `ℓ < 8`. -/
theorem pow_mul_pow {ℓ : Nat} (h : ℓ < 8) : 2 ^ (7 - ℓ) * 2 ^ ℓ = 128 := by
  rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]

/-- The NTT's layer `ℓ < 8` has `LayerFacts`. -/
theorem nttFacts {ℓ : Nat} (h : ℓ < 8) : LayerFacts (pairs (2 ^ ℓ) (2 ^ (7 - ℓ))) (2 ^ (7 - ℓ)) :=
  layerFacts (pow_cases h) (pow_mul_pow h)

/-- The inverse's layer `ℓ < 8` has `LayerFacts`. -/
theorem inttFacts {ℓ : Nat} (h : ℓ < 8) : LayerFacts (pairs (2 ^ (7 - ℓ)) (2 ^ ℓ)) (2 ^ ℓ) := by
  have e : 2 ^ ℓ = 2 ^ (7 - (7 - ℓ)) := by rw [Nat.sub_sub_self (by omega)]
  rw [e]
  exact layerFacts (pow_cases (by omega)) (by rw [← e, Nat.mul_comm]; exact pow_mul_pow h)

/-! ## The layers in `ℤ_q` -/

/-- The NTT's butterfly values: `a + z_j b`, `a − z_j b`. -/
def nv1 (Z : Nat → Zq) : Nat → Zq → Zq → Zq := fun j a b ↦ a + Z j * b

/-- The NTT's butterfly values: `a − z_j b`. -/
def nv2 (Z : Nat → Zq) : Nat → Zq → Zq → Zq := fun j a b ↦ a - Z j * b

/-- The inverse's butterfly values: `a + b`. -/
def iv1 : Nat → Zq → Zq → Zq := fun _ a b ↦ a + b

/-- The inverse's butterfly values: `z'_j (a − b)`. -/
def iv2 (Z : Nat → Zq) : Nat → Zq → Zq → Zq := fun j a b ↦ Z j * (a - b)

/-- The NTT's twiddle at layer `ℓ` for the pair of `j`: `zetas[2^ℓ + b]`, `b` its block. -/
def zetaN (ℓ j : Nat) : Zq := ((zetas[2 ^ ℓ + j / (2 * 2 ^ (7 - ℓ))]! : Int) : Zq)

/-- The inverse's twiddle at layer `ℓ` for the pair of `j`: `−zetas[2^(8−ℓ) − 1 − b]`, `b` its block. -/
def zetaI (ℓ j : Nat) : Zq := ((-zetas[2 ^ (8 - ℓ) - 1 - j / (2 * 2 ^ ℓ)]! : Int) : Zq)

/-- The NTT's layer `ℓ` in `ℤ_q`, closed form. -/
def nttLayerZ (ℓ : Nat) (f : Nat → Zq) : Nat → Zq :=
  layerForm (pairs (2 ^ ℓ) (2 ^ (7 - ℓ))) (2 ^ (7 - ℓ)) (nv1 (zetaN ℓ)) (nv2 (zetaN ℓ)) f

/-- The inverse's layer `ℓ` in `ℤ_q`, closed form. -/
def inttLayerZ (ℓ : Nat) (f : Nat → Zq) : Nat → Zq :=
  layerForm (pairs (2 ^ (7 - ℓ)) (2 ^ ℓ)) (2 ^ ℓ) iv1 (iv2 (zetaI ℓ)) f

/-- The NTT's butterfly in `ℤ_q`. -/
theorem toZ_nttButterfly (z : Int) (len j : Nat) (w : Poly) (hlen : 0 < len) (hj : j + len < 256) :
    toZ (nttButterfly z len w j) =
      step len (fun _ a b ↦ a + (z : Zq) * b) (fun _ a b ↦ a - (z : Zq) * b) (toZ w) j := by
  simp only [nttButterfly]
  rw [toZ_set _ _ _ (by omega), toZ_set _ _ _ hj, getElem!_set w j (j + len) _ hj]
  have e : j ≠ j + len := by omega
  simp only [e, ↓reduceIte, step, toZ, cast_modQ, Int.cast_add, Int.cast_sub, Int.cast_mul]

/-- The inverse's butterfly in `ℤ_q`. -/
theorem toZ_inttButterfly (z : Int) (len j : Nat) (w : Poly) (hlen : 0 < len) (hj : j + len < 256) :
    toZ (inttButterfly z len w j) =
      step len (fun _ a b ↦ a + b) (fun _ a b ↦ (z : Zq) * (a - b)) (toZ w) j := by
  simp only [inttButterfly]
  rw [toZ_set _ _ _ hj, toZ_set _ _ _ (by omega)]
  have e : j ≠ j + len := by omega
  rw [Function.update_comm e]
  simp only [step, toZ, cast_modQ, Int.cast_add, Int.cast_sub, Int.cast_mul]

/-- The NTT's layer as one fold over its pairs, the twiddle read from each pair's block. -/
theorem nttLayer_eq (w : Poly) (ℓ : Nat) :
    nttLayer w ℓ = (pairs (2 ^ ℓ) (2 ^ (7 - ℓ))).foldl
      (fun w j ↦ nttButterfly (zetas[2 ^ ℓ + j / (2 * 2 ^ (7 - ℓ))]!) (2 ^ (7 - ℓ)) w j) w := by
  rw [pairs, foldl_flatMap']
  unfold nttLayer
  refine foldl_ext' _ _ _ _ fun w b _ ↦ ?_
  rw [List.foldl_map]
  refine foldl_ext' _ _ _ _ fun w i hi ↦ ?_
  rw [List.mem_range] at hi
  rw [pair_block hi]

/-- The inverse's layer as one fold over its pairs, the twiddle read from each pair's block. -/
theorem inttLayer_eq (w : Poly) (ℓ : Nat) :
    inttLayer w ℓ = (pairs (2 ^ (7 - ℓ)) (2 ^ ℓ)).foldl
      (fun w j ↦ inttButterfly (-zetas[2 ^ (8 - ℓ) - 1 - j / (2 * 2 ^ ℓ)]!) (2 ^ ℓ) w j) w := by
  rw [pairs, foldl_flatMap']
  unfold inttLayer
  refine foldl_ext' _ _ _ _ fun w b _ ↦ ?_
  rw [List.foldl_map]
  refine foldl_ext' _ _ _ _ fun w i hi ↦ ?_
  rw [List.mem_range] at hi
  rw [pair_block hi]

/-- **The NTT's layer in `ℤ_q`** is its closed form. -/
theorem toZ_nttLayer (w : Poly) {ℓ : Nat} (h : ℓ < 8) : toZ (nttLayer w ℓ) = nttLayerZ ℓ (toZ w) := by
  have F := nttFacts h
  rw [nttLayer_eq, foldl_hom toZ _ (step (2 ^ (7 - ℓ)) (nv1 (zetaN ℓ)) (nv2 (zetaN ℓ))), nttLayerZ,
    foldl_pairs _ F.pos _ _ _ _ F.pairwise F.disj]
  intro w j hj
  rw [toZ_nttButterfly _ _ _ _ F.pos (F.lt j hj)]
  rfl

/-- **The inverse's layer in `ℤ_q`** is its closed form. -/
theorem toZ_inttLayer (w : Poly) {ℓ : Nat} (h : ℓ < 8) : toZ (inttLayer w ℓ) = inttLayerZ ℓ (toZ w) := by
  have F := inttFacts h
  rw [inttLayer_eq, foldl_hom toZ _ (step (2 ^ ℓ) iv1 (iv2 (zetaI ℓ))), inttLayerZ,
    foldl_pairs _ F.pos _ _ _ _ F.pairwise F.disj]
  intro w j hj
  rw [toZ_inttButterfly _ _ _ _ F.pos (F.lt j hj)]
  rfl

/-- A layer keeps functions zero past `256`. -/
theorem layerForm_supported {P : List Nat} {len : Nat} (F : LayerFacts P len) (v1 v2 : Nat → Zq → Zq → Zq)
    {f : Nat → Zq} (hf : Supported f) : Supported (layerForm P len v1 v2 f) := by
  intro x hx
  simp only [layerForm, (F.out x hx).1, (F.out x hx).2, ↓reduceIte]
  exact hf x hx

/-! ## The twiddles -/

/-- `zetas[m] = ζ^brv(m)`, `m < 256`. -/
theorem zetas_get {m : Nat} (h : m < 256) : zetas[m]! = zetaAt m := by
  rw [getElem!_pos zetas m h]
  simp only [zetas, Vector.getElem_ofFn]

/-- `b^e mod q` is `b^e` in `ℤ_q`. -/
theorem cast_powMod (b : Int) : ∀ e : Nat, ((powMod b e : Int) : Zq) = (b : Zq) ^ e
  | 0 => by simp only [powMod, Int.cast_one, pow_zero]
  | e + 1 => by rw [powMod, cast_modQ, Int.cast_mul, cast_powMod b e, pow_succ, mul_comm]

/-- `zetas[m] = ζ^BitRev8(m)` in `ℤ_q`, `m < 256`. -/
theorem cast_zetas {m : Nat} (h : m < 256) : ((zetas[m]! : Int) : Zq) = ((zeta : Int) : Zq) ^ bitRev8 m := by
  rw [zetas_get h, zetaAt, cast_powMod]

/-! ## The transforms in `ℤ_q` -/

/-- The NTT in `ℤ_q`: the eight layers. -/
def nttZ (f : Nat → Zq) : Nat → Zq := (List.range 8).foldl (fun f ℓ ↦ nttLayerZ ℓ f) f

/-- The inverse's layers in `ℤ_q`, before its factor `256⁻¹`. -/
def inttZ (f : Nat → Zq) : Nat → Zq := (List.range 8).foldl (fun f ℓ ↦ inttLayerZ ℓ f) f

/-- **The NTT in `ℤ_q`**. -/
theorem toZ_ntt (w : Poly) : toZ (ntt w) = nttZ (toZ w) := by
  unfold ntt nttZ
  rw [foldl_hom toZ nttLayer (fun f ℓ ↦ nttLayerZ ℓ f) _ _ fun a ℓ hℓ ↦ toZ_nttLayer a (List.mem_range.1 hℓ),
    toZ_map_modQ]

/-- `toZ` of every coefficient times `256⁻¹`, mod `q`. -/
theorem toZ_scale (v : Poly) : toZ (v.map fun x ↦ modQ (nInv * x)) = fun i ↦ (nInv : Zq) * toZ v i := by
  funext i
  by_cases hi : i < 256
  · simp only [toZ, getElem!_pos (v.map _) i hi, getElem!_pos v i hi, Vector.getElem_map, cast_modQ, Int.cast_mul]
  · simp only [toZ, getElem!_neg (v.map _) i hi, getElem!_neg v i hi]
    exact (mul_zero _).symm

/-- **The inverse NTT in `ℤ_q`**: its layers, then `256⁻¹`. -/
theorem toZ_intt (w : Poly) : toZ (intt w) = fun i ↦ (nInv : Zq) * inttZ (toZ w) i := by
  unfold intt inttZ
  rw [toZ_scale, foldl_hom toZ inttLayer (fun f ℓ ↦ inttLayerZ ℓ f) _ _ fun a ℓ hℓ ↦ toZ_inttLayer a
    (List.mem_range.1 hℓ), toZ_map_modQ]

/-! ## The coefficients in `[0, q)` -/

/-- Every coefficient in `[0, q)`. -/
def Canon (w : Poly) : Prop := ∀ (i : Nat) (h : i < 256), 0 ≤ w[i] ∧ w[i] < (q : Int)

/-- `x mod q` is in `[0, q)`. -/
theorem modQ_range (x : Int) : 0 ≤ modQ x ∧ modQ x < (q : Int) :=
  ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩

/-- Polynomials with coefficients in `[0, q)` equal in `ℤ_q` are equal. -/
theorem eq_of_toZ {a b : Poly} (ha : Canon a) (hb : Canon b) (h : toZ a = toZ b) : a = b := by
  apply Vector.ext
  intro i hi
  have hi' := congrFun h i
  simp only [toZ, getElem!_pos a i hi, getElem!_pos b i hi] at hi'
  have e := (ZMod.intCast_eq_intCast_iff' (a := a[i]) (b := b[i]) (c := q)).1 hi'
  rw [Int.emod_eq_of_lt (ha i hi).1 (ha i hi).2, Int.emod_eq_of_lt (hb i hi).1 (hb i hi).2] at e
  exact e

/-- The inverse NTT's output has its coefficients in `[0, q)`. -/
theorem intt_canon (w : Poly) : Canon (intt w) := by
  intro i hi
  simp only [intt, Vector.getElem_map]
  exact modQ_range _

/-- The coefficients mod `q` are in `[0, q)`. -/
theorem map_modQ_canon (w : Poly) : Canon (w.map modQ) := by
  intro i hi
  rw [Vector.getElem_map]
  exact modQ_range _

end Mldsa.Fips

end
