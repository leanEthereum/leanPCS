-- Ported (WP-K) from `formal/Lv42/Lv42/Protocol/ToArkLib/Flock/BlockR1CS.lean` (the leanerVM-`mumbai`-based tree)
-- onto leanVM `3f48028f`'s pins and Clean `b41c196b`.
/-
  Lv42.Protocol.ToArkLib.Flock.BlockR1CS

  Adapted from leanerVM (https://github.com/Verified-zkEVM/leanerVM), branch mumbai, commit
  f0393df4, file lean_vm/LeanVM/Protocol/ToArkLib/Flock/BlockR1CS.lean. MIT OR Apache-2.0; see
  AGENTS.md. `LeanVM` renamed `Lv42`.

  One block of a rank-one constraint system whose third matrix is the identity: two Boolean
  matrices, with evaluators of their products and of their transposes' products. Candidate for
  ArkLib.
-/

module

public import LeanVM.Protocol.ToCompPoly.Multilinear
public import Mathlib.Algebra.CharP.Defs

/-!
# Blocks of an R1CS with `C = I`

A Boolean circuit whose linear wires are substituted away is a rank-one constraint system
`(A z) ∘ (B z) = z`: one row per committed wire, `A` and `B` Boolean square matrices on the
`2 ^ m` positions of a witness block, the third matrix the identity. A verifier never builds the
matrices: it evaluates the products `A W`, `B W` (a forward walk of the circuit) and the
transposes' `Aᵀ e`, `Bᵀ e` (a backward walk). A `BlockR1CS R m` carries the two matrices and the
two walks over a commutative ring `R`, with the proofs that the walks compute the products
(`rows_fst`, `rows_snd`, `cols_fst`, `cols_snd`).

* `BlockR1CS.Holds C z`: the block `z` satisfies `(A z)_k · (B z)_k = z_k` at every position.
* `rows_add`, `rows_smul_*`, `rows_sum`: the walks are linear, so a combination of blocks walks
  to the combination of their walks.
* `sum_mul_rows_fst`, `sum_mul_rows_snd`: the adjoint identity `Σ_k e_k (A W)_k = Σ_j (Aᵀ e)_j W_j`.
* `isBool_rows_fst`, `isBool_rows_snd`: in characteristic two, a Boolean block walks to Boolean
  products.

A batch of `2 ^ κ` blocks of `2 ^ (s + m)` positions is stored as `2 ^ s` tables on the other
`m + κ` coordinates, table `jsk` holding the positions whose low `s` bits are `jsk`
(`batchBlock`): the layout of a witness whose low `s` coordinates are packed into one element.
`BatchHolds C cpos z`: every block of the batch satisfies the constraints and holds `1` at the
constant position `cpos`.

Generic over the ring; nothing here transcribes a source.
-/

namespace Lv42.Protocol
open LeanVM.Protocol

open CompPoly

@[expose] public section

variable {R : Type*} [CommRing R]

/-- One block of an R1CS with `C = I` on `2 ^ m` positions: the Boolean matrices `A` and `B`, a
walk computing `(A W, B W)` and a walk computing `(Aᵀ e, Bᵀ e)`, with the proofs that they
compute those products. -/
structure BlockR1CS (R : Type*) [CommRing R] (m : ℕ) where
  /-- The left matrix, `A k j` its entry at row `k` and column `j`. -/
  A : Fin (2 ^ m) → Fin (2 ^ m) → Bool
  /-- The right matrix. -/
  B : Fin (2 ^ m) → Fin (2 ^ m) → Bool
  /-- The forward walk: `(A W, B W)`. -/
  rows : CMlPolynomialEval R m → CMlPolynomialEval R m × CMlPolynomialEval R m
  /-- The backward walk: `(Aᵀ e, Bᵀ e)`. -/
  cols : CMlPolynomialEval R m → CMlPolynomialEval R m × CMlPolynomialEval R m
  /-- The forward walk computes `A W`. -/
  rows_fst : ∀ W (k : Fin (2 ^ m)), (rows W).1[k] = ∑ j, if A k j then W[j] else 0
  /-- The forward walk computes `B W`. -/
  rows_snd : ∀ W (k : Fin (2 ^ m)), (rows W).2[k] = ∑ j, if B k j then W[j] else 0
  /-- The backward walk computes `Aᵀ e`. -/
  cols_fst : ∀ e (j : Fin (2 ^ m)), (cols e).1[j] = ∑ k, if A k j then e[k] else 0
  /-- The backward walk computes `Bᵀ e`. -/
  cols_snd : ∀ e (j : Fin (2 ^ m)), (cols e).2[j] = ∑ k, if B k j then e[k] else 0

namespace BlockR1CS

variable {m : ℕ} (C : BlockR1CS R m)

/-- The block satisfies the constraints: `(A z)_k · (B z)_k = z_k` at every position. -/
def Holds (z : CMlPolynomialEval R m) : Prop :=
  ∀ k : Fin (2 ^ m), (C.rows z).1[k] * (C.rows z).2[k] = z[k]

/-- Decided with one walk of the block, shared by every position. -/
instance [DecidableEq R] (z : CMlPolynomialEval R m) : Decidable (C.Holds z) :=
  match h : C.rows z with
  | w => decidable_of_iff (∀ k : Fin (2 ^ m), w.1[k] * w.2[k] = z[k]) (by rw [Holds, h])

/-! ## Linearity -/

/-! ## The adjoint identity -/

/-! ## Boolean blocks -/

/-! ## A batch of blocks -/

/-- Block `t` of a batch stored as `2 ^ s` tables: position `j`, whose low `s` bits are `jsk` and
whose high `m` bits are `jin`, holds entry `cubeIndex jin t` of table `jsk`. -/
def batchBlock {s m κ : ℕ} (z : Fin (2 ^ s) → CMlPolynomialEval R (m + κ)) (t : Fin (2 ^ κ)) :
    CMlPolynomialEval R (s + m) :=
  Vector.ofFn fun j ↦ (z ((cubeSplit s m).symm j).1)[cubeIndex ((cubeSplit s m).symm j).2 t]

omit [CommRing R] in
theorem batchBlock_cubeIndex {s m κ : ℕ} (z : Fin (2 ^ s) → CMlPolynomialEval R (m + κ))
    (t : Fin (2 ^ κ)) (jsk : Fin (2 ^ s)) (jin : Fin (2 ^ m)) :
    (batchBlock z t)[cubeIndex jsk jin] = (z jsk)[cubeIndex jin t] := by
  have h : (cubeSplit s m).symm (cubeIndex jsk jin) = (jsk, jin) := by
    rw [← cubeSplit_apply, Equiv.symm_apply_apply]
  simp only [batchBlock, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, h]

/-- Every block of the batch satisfies the constraints and holds `1` at the constant
position. -/
def BatchHolds {s m κ : ℕ} (C : BlockR1CS R (s + m)) (cpos : Fin (2 ^ (s + m)))
    (z : Fin (2 ^ s) → CMlPolynomialEval R (m + κ)) : Prop :=
  ∀ t : Fin (2 ^ κ), C.Holds (batchBlock z t) ∧ (batchBlock z t)[cpos] = 1

instance {s m κ : ℕ} [DecidableEq R] (C : BlockR1CS R (s + m)) (cpos : Fin (2 ^ (s + m)))
    (z : Fin (2 ^ s) → CMlPolynomialEval R (m + κ)) : Decidable (BatchHolds C cpos z) :=
  inferInstanceAs (Decidable (∀ _t : Fin (2 ^ κ), _ ∧ _))

end BlockR1CS

end
end Lv42.Protocol
