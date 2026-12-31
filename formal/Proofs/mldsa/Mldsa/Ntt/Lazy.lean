-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Ntt.Basic
public import Mathlib.Tactic.LinearCombination

/-! # The circuit's lazily reduced NTT computes Algorithm 41 modulo `q`

`crates/mldsa/circuit/src/circuit.rs`'s `ntt` runs Algorithm 41's loops on exponent integers without reducing them:
each butterfly `(a, b) = (w_j, w_{j+len})` of layer `l` (`m = zIdx l j`) gives `t` with `t ≡ ζ_m · b` modulo `q`,
`0 ≤ t < 2^23` (`gadgets.rs`'s `scale_reduce`), then `b' = a + 2q − t` (`sub_lazy`) and
`a' = a + t` (`add`). These are the relations the circuit's rows give (`Butterfly`, from `Mldsa.Link.spec_ntt`).
The quotient width is local to `scale_reduce` and is not part of `Butterfly`.

* `Butterfly.mod`: a butterfly is Algorithm 41's modulo `q`.
* `LazyNtt.ntt_eq`: the lazy NTT's output is, coefficient by coefficient, `NTT(input mod q)` in `ZMod q`.
-/

@[expose] public section

namespace Mldsa.Ntt

/-- **One lazy butterfly**: `t ≡ ζ · b` modulo `q` with `t ∈ [0, 2^23)`, then `b' = a + 2q − t` and `a' = a + t`. -/
def Butterfly (ζ : ℕ) (a b a' b' : ℤ) : Prop :=
  ∃ t : ℤ, t ≡ ζ * b [ZMOD (q : ℤ)] ∧ 0 ≤ t ∧ t < 2 ^ 23 ∧ b' = a + 2 * q - t ∧ a' = a + t

/-- **The lazy NTT**: `x l` is the polynomial before layer `l` (`x 0` the input, `x 8` the output), and every butterfly
`(j, j + len l)` of every layer `l < 8` is a `Butterfly` with `ζ = zetas (zIdx l j)`. -/
def LazyNtt (x : ℕ → Fin 256 → ℤ) : Prop :=
  ∀ l < 8, ∀ j : Fin 256, IsTop l j →
    Butterfly (zetas (zIdx l j)) (x l j) (get (x l) (j + len l)) (x (l + 1) j) (get (x (l + 1)) (j + len l))

/-- A polynomial of integers reduced mod `q`. -/
def toZMod (w : Fin 256 → ℤ) : Fin 256 → ZMod q := fun j => (w j : ZMod q)

/-- A lazy butterfly is Algorithm 41's butterfly modulo `q`: `a' ≡ a + ζ b`, `b' ≡ a − ζ b`. -/
theorem Butterfly.mod {ζ : ℕ} {a b a' b' : ℤ} (h : Butterfly ζ a b a' b') :
    (a' : ZMod q) = a + (ζ : ZMod q) * b ∧ (b' : ZMod q) = a - (ζ : ZMod q) * b := by
  obtain ⟨t, ht, -, -, hb, ha⟩ := h
  have e := (ZMod.intCast_eq_intCast_iff _ _ q).mpr ht
  rw [ha, hb]
  push_cast at e ⊢
  simp [e]

/-- Each layer of the lazy NTT is Algorithm 41's layer modulo `q`. -/
theorem LazyNtt.layer {x : ℕ → Fin 256 → ℤ} (h : LazyNtt x) {l : ℕ} (hl : l < 8) :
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
theorem LazyNtt.upTo {x : ℕ → Fin 256 → ℤ} (h : LazyNtt x) {n : ℕ} (hn : n ≤ 8) :
    toZMod (x n) = nttUpTo n (toZMod (x 0)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [h.layer (by omega), ih (by omega), nttUpTo]

/-- **The lazy NTT is Algorithm 41 modulo `q`**: integers satisfying the circuit's butterfly relations (any quotient
widths, any bounds) have outputs `x 8 ≡ NTT(x 0 mod q)`, coefficient by coefficient. -/
theorem LazyNtt.ntt_eq {x : ℕ → Fin 256 → ℤ} (h : LazyNtt x) :
    toZMod (x 8) = ntt (toZMod (x 0)) :=
  h.upTo le_rfl

end Mldsa.Ntt

end
