-- Ported from b928045d:formal/legacy/Kc5/Kc5/Core.lean: leanVM module style, namespaces `V5zCore.Kc5`, `Kc5` as `Membership.F1`, declarations unchanged.
-- Its origin, as the legacy header gave it:
-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` WP-J1, WP-J2): `V5zCore.Kc5`'s statements `MergeY3`, `LinearCopyResidues`
-- and `ErrorsZero` proved, from the generic cleared numerators of `Kc5.Numerators` and `Kc5.Pole`.
module

public import Membership.F1.Pole
public import Membership.F1.Wiring

@[expose] public section

/-!
# `Membership.F1`'s statements, proved

On `Membership.F1`'s wiring (`Wiring Row`: cells `Row × Fin 4`, terms `Row ⊕ Fin 11`, `Owns`, `PoleAt`, `Peeled`):

* `own W t`: the cells whose edges `t` owns (`mem_own`); `OwnsAt` is `PoleAt` (`ownsAt_iff`); `termDen` is the
  generic denominator `denom ℓ (mu σ (own W) t)` (`termDen_eq`).
* **The cleared forms in `RatFunc K`**: `copyPart · denom ℓ 2 = numA ℓ 2` and `errorsPart · denom ℓ 2 = numB ℓ 2`
  (`copyPart_mul_denom`, `errorsPart_mul_denom`).
* **`mergeY3 : MergeY3 K E`**.
* **`linearCopyResidues : W.LinearCopyResidues ℓ`** (characteristic 2).
* **`errorsZero : W.ErrorsZero ℓ`**: the induction along `Peeled`, each step `err_step`.
* **`p5z_of_rank`**: a rank on the terms under which every term has a pole where every other term with a pole
  ranks lower gives (P5z) (for WP-K2).
* **`card_round1`**, **`card_round1_le`**: under (P5z) and `Y³ ∉ K`, unless the copies hold and every
  error is zero, at most `n + d` values `α ∈ E` off the labels make `A(α) + Y³ B(α)` vanish, at most `2n + d`
  counting the labels; `d` the cells with a double pole (`dCount`), `d ≤ n`.
-/

set_option linter.unusedSectionVars false

open Finset Polynomial

namespace Membership.F1

open Membership.F1 (Wiring Cell Term MergeY3 pinCount)

section Bridge

variable {Row : Type*} [Fintype Row] [DecidableEq Row] (W : Wiring Row)

/-- The cells whose edges a term owns: a row its `X` and `C` cells, a pin its cell. -/
def own : Term Row → Finset (Cell Row)
  | .inl r => {(r, 0), (r, 2)}
  | .inr k => {W.pinCell k}

theorem mem_own (t : Term Row) (c : Cell Row) : c ∈ own W t ↔ W.Owns t c := by
  cases t <;> simp [own, Wiring.Owns]

theorem ownsAt_iff (t : Term Row) (x : Cell Row) : OwnsAt W.σ (own W) t x ↔ W.PoleAt t x := by
  unfold OwnsAt Wiring.PoleAt
  rw [mem_own, mem_own, or_comm]

variable {K : Type*} [Field K]

theorem termDen_eq (ℓ : Cell Row → K) (t : Term Row) : W.termDen ℓ t = denom ℓ (mu W.σ (own W) t) := by
  rw [denom_mu]
  cases t with
  | inl r =>
    have hne : ((r, 0) : Cell Row) ≠ (r, 2) := by simp
    simp only [own, Wiring.termDen, Wiring.edgeDen]
    rw [prod_pair hne]
  | inr k => simp [own, Wiring.termDen, Wiring.edgeDen]

/-- **The pole theorem's induction**: with `B`'s numerator zero, every peeled term has no error. -/
theorem errors_zero_of_peeled {ℓ : Cell Row → K} (hℓ : Function.Injective ℓ) {ε : Term Row → K}
    (hN : numB ℓ (fun _ => 2) W.σ (own W) ε = 0) {t : Term Row} (ht : W.Peeled t) : ε t = 0 := by
  induction ht with
  | step t x hx _ ih =>
    exact err_step hℓ hN ((ownsAt_iff W t x).mpr hx) fun s hst hsx =>
      ih s ((ownsAt_iff W s x).mp hsx) hst

end Bridge

section Count

variable {Row : Type*} [Fintype Row] [DecidableEq Row] (W : Wiring Row)
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [CharP K 2]

/-- **The first challenge's count** (`V5Z_POLES.md` §1): under (P5z), with distinct labels and
`Y³ ∉ K`, unless `w` is constant on `σ`'s cycles and every error is zero, at most `n + d` values `α ∈ E` off the
labels make `A(α) + Y³ B(α)` vanish. -/
theorem card_round1 [Fintype E] [DecidableEq E] {ℓ : Cell Row → K} (hℓ : Function.Injective ℓ) (hP : W.P5z)
    (w : Cell Row → K) (ε : Term Row → K) {Y3 : E} (hY : Y3 ∉ Set.range (algebraMap K E))
    (hbad : ¬ ((∀ c, w (W.σ c) = w c) ∧ ∀ t, ε t = 0)) :
    (univ.filter fun α : E => (∀ x, α + algebraMap K E (ℓ x) ≠ 0) ∧
        copySum (fun x => algebraMap K E (ℓ x)) W.σ (fun x => algebraMap K E (w x)) α +
          Y3 * errSum (fun x => algebraMap K E (ℓ x)) W.σ (own W) (fun t => algebraMap K E (ε t)) α = 0).card ≤
      Fintype.card (Cell Row) + dCount W.σ (own W) :=
  card_round1_generic ℓ W.σ (own W) w ε hY
    (fun hA hB => ⟨(linearCopy_residues hℓ W.σ w).mp hA,
      fun t => errors_zero_of_peeled W hℓ hB (hP t)⟩) hbad

end Count

end Membership.F1

end
