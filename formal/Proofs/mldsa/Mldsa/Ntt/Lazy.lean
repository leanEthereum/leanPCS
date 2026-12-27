-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Ntt.Basic
public import Mathlib.Tactic.LinearCombination

/-! # The circuit's lazily reduced NTT computes Algorithm 41 modulo `q`

`crates/mldsa/circuit/src/circuit.rs`'s `ntt` runs Algorithm 41's loops on exponent integers without reducing them:
each butterfly `(a, b) = (w_j, w_{j+len})` of layer `l` (`m = zIdx l j`) gives `t` with `ζ_m · b = t + q · k`,
`0 ≤ t < 2^23`, `0 ≤ k < 2^kbits` (`gadgets.rs`'s `reduce_scaled`), then `b' = a + 2q − t` (`sub_lazy`) and
`a' = a + t` (`add`). These are the integer relations the circuit's rows give (`Butterfly`; `Mldsa.Link.spec_ntt`
derives them from satisfied rows); `LazyNtt kb x` says that the polynomials `x 0, …, x 8` (before each layer) satisfy
them, the butterfly at `(l, j)` with `kb l j` quotient bits.

* `Butterfly.mod`: a butterfly is Algorithm 41's modulo `q`, whatever its `kbits` and bounds.
* `LazyNtt.ntt_eq`: the lazy NTT's output is, coefficient by coefficient, `NTT(input mod q)` in `ZMod q`.
-/

@[expose] public section

namespace Mldsa.Ntt

/-- **One lazy butterfly** over `ℤ`, as the circuit's rows give it: `ζ · b = t + q k` with `t ∈ [0, 2^23)` and
`k ∈ [0, 2^kbits)`, then `b' = a + 2q − t` and `a' = a + t`. -/
def Butterfly (kbits ζ : ℕ) (a b a' b' : ℤ) : Prop :=
  ∃ t k : ℤ, (ζ : ℤ) * b = t + q * k ∧ 0 ≤ t ∧ t < 2 ^ 23 ∧ 0 ≤ k ∧ k < 2 ^ kbits ∧ b' = a + 2 * q - t ∧ a' = a + t

/-- **The lazy NTT**: `x l` is the polynomial before layer `l` (`x 0` the input, `x 8` the output), and every butterfly
`(j, j + len l)` of every layer `l < 8` is a `Butterfly` with `ζ = zetas (zIdx l j)` and `kb l j` quotient bits. -/
def LazyNtt (kb : ℕ → ℕ → ℕ) (x : ℕ → Fin 256 → ℤ) : Prop :=
  ∀ l < 8, ∀ j : Fin 256, IsTop l j →
    Butterfly (kb l j) (zetas (zIdx l j)) (x l j) (get (x l) (j + len l)) (x (l + 1) j) (get (x (l + 1)) (j + len l))

/-- A polynomial of integers reduced mod `q`. -/
def toZMod (w : Fin 256 → ℤ) : Fin 256 → ZMod q := fun j => (w j : ZMod q)

/-- A lazy butterfly is Algorithm 41's butterfly modulo `q`: `a' ≡ a + ζ b`, `b' ≡ a − ζ b`. -/
theorem Butterfly.mod {kbits ζ : ℕ} {a b a' b' : ℤ} (h : Butterfly kbits ζ a b a' b') :
    (a' : ZMod q) = a + (ζ : ZMod q) * b ∧ (b' : ZMod q) = a - (ζ : ZMod q) * b := by
  obtain ⟨t, k, h1, -, -, -, -, hb, ha⟩ := h
  have hq : (q : ZMod q) = 0 := ZMod.natCast_self q
  have e := congrArg (fun z : ℤ => (z : ZMod q)) h1
  have ea := congrArg (fun z : ℤ => (z : ZMod q)) ha
  have eb := congrArg (fun z : ℤ => (z : ZMod q)) hb
  push_cast at e ea eb
  exact ⟨by linear_combination ea - e - (k : ZMod q) * hq,
    by linear_combination eb + e + (k : ZMod q) * hq + 2 * hq⟩

/-- Each layer of the lazy NTT is Algorithm 41's layer modulo `q`. -/
theorem LazyNtt.layer {kb : ℕ → ℕ → ℕ} {x : ℕ → Fin 256 → ℤ} (h : LazyNtt kb x) {l : ℕ} (hl : l < 8) :
    toZMod (x (l + 1)) = nttLayer l (toZMod (x l)) := by
  funext j
  by_cases ht : IsTop l j
  · obtain ⟨h1, -, -, -⟩ := top_geom hl j.isLt ht
    have hb := (h l hl j ht).mod
    simp only [toZMod, nttLayer, ht, ↓reduceIte, get_lt _ h1] at hb ⊢
    exact hb.1
  · obtain ⟨h1, h2, h3, -⟩ := bot_geom hl j.isLt ht
    have hlt : j.val - len l < 256 := by omega
    have hb := (h l hl ⟨j - len l, hlt⟩ h2).mod
    simp only [toZMod, nttLayer, ht, ↓reduceIte, get_lt _ hlt, h3, Nat.sub_add_cancel h1, get_fin]
      at hb ⊢
    exact hb.2

/-- The lazy NTT's first `n ≤ 8` layers are Algorithm 41's modulo `q`. -/
theorem LazyNtt.upTo {kb : ℕ → ℕ → ℕ} {x : ℕ → Fin 256 → ℤ} (h : LazyNtt kb x) {n : ℕ} (hn : n ≤ 8) :
    toZMod (x n) = nttUpTo n (toZMod (x 0)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [h.layer (by omega), ih (by omega), nttUpTo]

/-- **The lazy NTT is Algorithm 41 modulo `q`**: integers satisfying the circuit's butterfly relations (any quotient
widths, any bounds) have outputs `x 8 ≡ NTT(x 0 mod q)`, coefficient by coefficient. -/
theorem LazyNtt.ntt_eq {kb : ℕ → ℕ → ℕ} {x : ℕ → Fin 256 → ℤ} (h : LazyNtt kb x) :
    toZMod (x 8) = ntt (toZMod (x 0)) :=
  h.upTo le_rfl

end Mldsa.Ntt

end
