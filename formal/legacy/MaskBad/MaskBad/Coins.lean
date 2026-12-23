-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-E).
import MaskBad.Count
import MaskBad.Sep
import V5zCore.View

/-!
# The opening's coins as one function space, and the one-coordinate counts

`V5zCore.OpenCoins n m nq` (the out-of-domain points `z`, `λ`, the lane challenges `α`, the query positions `Q`)
is `(CoinIdx n m → E) × (Fin nq → Fin 2^(n−5))` (`coinsEquiv`): every scalar coin is one coordinate of the first
factor. So a condition on one coin, the others fixed, is counted by `card_filter_update` (`card_coins_update`),
and a condition on a block of coins by `card_filter_block` (`card_coins_block`). All coins are uniform and
independent in this count (the real opening draws `Q` after the root from fresh oracle outputs: WP-O).

The counts of one coordinate (`x` uniform in `E`, the rest fixed): `x ∈ K` for `|K|` values (`card_inK`), `x` a
conjugate of a fixed `y` for at most `3` (`card_conj_le`), `x` equal to a constant for `1`, `x` a root of a nonzero
polynomial for at most its degree (`card_root_le`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace MaskBad

open Finset V5zCore ZkAlg LeanVM.Parameters

noncomputable section

/-! ## The coins as one function space -/

/-- The scalar coins' indices: `z k b`, `α i`, `λ`. -/
abbrev CoinIdx (n m : ℕ) : Type := (Fin m × Fin n) ⊕ (Fin 6 ⊕ Unit)

/-- `z k b`'s index. -/
abbrev zIdx {n m : ℕ} (k : Fin m) (b : Fin n) : CoinIdx n m := .inl (k, b)

/-- `α i`'s index. -/
abbrev αIdx {n m : ℕ} (i : Fin 6) : CoinIdx n m := .inr (.inl i)

/-- **The coins as scalars and query positions.** -/
def coinsEquiv (n m nq : ℕ) : OpenCoins n m nq ≃ (CoinIdx n m → E) × (Fin nq → Fin (2 ^ (n - 5))) where
  toFun c := (fun | .inl (k, b) => c.z k b | .inr (.inl i) => c.α i | .inr (.inr _) => c.lam, c.Q)
  invFun ω := ⟨fun k b ↦ ω.1 (zIdx k b), ω.1 (.inr (.inr ())), fun i ↦ ω.1 (αIdx i), ω.2⟩
  left_inv _ := rfl
  right_inv ω := by
    refine Prod.ext (funext fun i ↦ ?_) rfl
    rcases i with ⟨k, b⟩ | i | u <;> rfl

@[simp] theorem coinsEquiv_symm_z {n m nq : ℕ} (ω : (CoinIdx n m → E) × (Fin nq → Fin (2 ^ (n - 5))))
    (k : Fin m) (b : Fin n) : ((coinsEquiv n m nq).symm ω).z k b = ω.1 (zIdx k b) := rfl

@[simp] theorem coinsEquiv_symm_α {n m nq : ℕ} (ω : (CoinIdx n m → E) × (Fin nq → Fin (2 ^ (n - 5))))
    (i : Fin 6) : ((coinsEquiv n m nq).symm ω).α i = ω.1 (αIdx i) := rfl

@[simp] theorem coinsEquiv_symm_Q {n m nq : ℕ} (ω : (CoinIdx n m → E) × (Fin nq → Fin (2 ^ (n - 5)))) :
    ((coinsEquiv n m nq).symm ω).Q = ω.2 := rfl

theorem card_filter_coins {n m nq : ℕ} (S : OpenCoins n m nq → Prop) [DecidablePred S] :
    (univ.filter S).card = (univ.filter fun ω ↦ S ((coinsEquiv n m nq).symm ω)).card :=
  card_equiv (coinsEquiv n m nq) fun c ↦ by simp

/-- **One coin varies**: each fiber of the coordinate `i` at most `a`, so `#S · |E| ≤ a · |coins|`. -/
theorem card_coins_update {n m nq : ℕ} (i : CoinIdx n m) (S : OpenCoins n m nq → Prop) [DecidablePred S]
    (a : ℕ) (h : ∀ f q, (univ.filter fun x : E ↦
      S ((coinsEquiv n m nq).symm (Function.update f i x, q))).card ≤ a) :
    (univ.filter S).card * Fintype.card E ≤ a * Fintype.card (OpenCoins n m nq) := by
  classical
  rw [card_filter_coins, Fintype.card_congr (coinsEquiv n m nq)]
  exact card_filter_update i _ a h

/-- **A block of coins varies**: `#S · w ≤ b · |coins|` from the fibers' bound. -/
theorem card_coins_block {n m nq r : ℕ} (lo : Fin r ↪ CoinIdx n m) (S : OpenCoins n m nq → Prop)
    [DecidablePred S] (w b : ℕ) (h : ∀ f q, (univ.filter fun x : Fin r → E ↦
      S ((coinsEquiv n m nq).symm (fill lo f x, q))).card * w ≤ b * Fintype.card E ^ r) :
    (univ.filter S).card * w ≤ b * Fintype.card (OpenCoins n m nq) := by
  classical
  rw [card_filter_coins, Fintype.card_congr (coinsEquiv n m nq)]
  exact card_filter_block lo _ w b h

/-! ## One coordinate's counts -/

open scoped Classical in
theorem card_inK : (univ.filter fun x : E ↦ InK K x).card = Fintype.card K := by
  classical
  have : (univ.filter fun x : E ↦ InK K x) = univ.image (algebraMap K E) := by
    ext x; simp [InK, eq_comm]
  rw [this, card_image_of_injective _ (algebraMap K E).injective, card_univ]

open scoped Classical in
theorem card_conj_le (y : E) : (univ.filter fun x : E ↦ Conj K x y).card ≤ 3 := by
  classical
  calc (univ.filter fun x : E ↦ Conj K x y).card ≤ (univ.image fun t : Fin 3 ↦ (frob K E)^[t] y).card :=
        card_le_card fun x hx ↦ by
          obtain ⟨-, t, ht⟩ := mem_filter.1 hx
          exact mem_image.2 ⟨t, mem_univ _, ht.symm⟩
    _ ≤ 3 := card_image_le.trans (by simp)

theorem card_eq_const_le (y : E) : (univ.filter fun x : E ↦ x = y).card ≤ 1 :=
  card_le_one.2 fun a ha b hb ↦ by simp only [mem_filter] at ha hb; rw [ha.2, hb.2]

theorem card_root_le (f : Polynomial E) (hf : f ≠ 0) :
    (univ.filter fun x : E ↦ f.eval x = 0).card ≤ f.natDegree := by
  classical
  calc (univ.filter fun x : E ↦ f.eval x = 0).card ≤ f.roots.toFinset.card :=
        card_le_card fun x hx ↦ by
          simp only [mem_filter, mem_univ, true_and] at hx
          exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots hf).2 hx)
    _ ≤ f.roots.card := Multiset.toFinset_card_le _
    _ ≤ f.natDegree := Polynomial.card_roots' f

/-- Monotonicity of a count. -/
theorem card_filter_le_of_imp {α : Type*} [Fintype α] {S T : α → Prop} [DecidablePred S] [DecidablePred T]
    (h : ∀ x, S x → T x) : (univ.filter S).card ≤ (univ.filter T).card :=
  card_le_card fun x hx ↦ by simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact h x hx

end

end MaskBad
