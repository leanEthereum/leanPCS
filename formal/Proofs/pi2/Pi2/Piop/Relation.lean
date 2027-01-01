module

public import Pi2.Piop.Identity
public import Pi2.Piop.Fold

/-!
# π2's relation and its rounds on a circuit

The copy system of a circuit (`Pi2.Piop.Setting`): position `i < N` pulls `w(ω_i)` and pushes `P_v(ω_i)` to
`sigma i`; the public side's terms give `F_J(γ)` at their tags. **The relation** (`Satisfies`): the copy is balanced at
every `γ`; for a valid copy that is: every pull is the push meant for it, every position no push reaches is zero, every
push to a public tag is its public value (`balanced_iff`), the pushes being the pairs' formulas on their rows
(`pushPoly_eval_inPair`, `pushPoly_eval_free`).

The rounds, as the soundness proof composes them (each a count of bad challenges):

* `α`, then `γ`: each drawn one after the other, its own bad set (`Pi2.Sound.Bad`: `card_lcOK_all_le`,
  `card_lcOK_gamma_le`; the residues' degree in `γ` at most `maxGamma`: `Pi2.Piop.natDegree_pushG_le`);
* `t`: `lcOK_of_iPoly` (`I = 0` gives `LCOK`), `card_iPoly_eval_eq_zero_le` (at most `4N + 1` roots);
* D8t's `ρ`: `card_foldAt_eq_le` (at most `2^r − 1`), then `d8t_identity` (the claims give `I(t) = 0`);
* S32's block fold: `σ(t)` solved (`blockTail_eq_some_iff`), the cubic `P` the true one but at three `x`
  (`card_eval_eq_le`, `blockTail_check`), the half row the true one but at `2^(r−1) − 1` `ρ` (`card_foldAt_eq_le`), then
  `Θ = X v₀ + Y A(v)` (`block_theta`) and the same identity (`block_identity`).
-/

open LeanPCS

@[expose] public section

namespace Pi2.Piop

open Spec.Field Spec.Pi2 Polynomial

variable (c : Circuit) (sigma : Nat → Nat) (scalars : Array E) (wP : E[X])

/-- The pushes of the positions at `γ`. -/
noncomputable def pushesAt (γ : E) (i : Nat) : E :=
  (pushPoly c wP (gammasOf (VerifierSpec.of c) γ)).eval (omega i)

/-- The public side's values at `γ`. -/
def pubAt (γ : E) (j : Nat) : E := pubOf (VerifierSpec.of c) scalars (gammasOf (VerifierSpec.of c) γ) j

/-- **π2's relation** for the witness polynomial `w`, the setup's tags `sigma` and the public scalars: the copy is
balanced at every `γ`. -/
def Satisfies : Prop :=
  ∀ γ : E, Balanced (2 ^ c.logN) sigma (VerifierSpec.of c).portTerms.length (tauOf (VerifierSpec.of c))
    (fun i ↦ wP.eval (omega i)) (pushesAt c wP γ) (pubAt c scalars γ)

/-- **A position's push**: in pair `i` (and no other), pair `i`'s formula on the position's row, the cell `c'` being
`w(ω_(j ⊕ c' ⊕ role))`; in no pair, its own value. -/
theorem pushesAt_inPair (S : Shape c) (γ : E) {i j : Nat} (hi : i < c.pairs.size) (hj : j < 2 ^ c.logN)
    (hin : InPairAt c i j) :
    pushesAt c wP γ j = (formulaAt c i).eval (fun x ↦ wP.eval (omega (j ^^^ (x ^^^ (pairAt c i).role))))
      (gammasOf (VerifierSpec.of c) γ) := by
  unfold pushesAt
  rw [pushPoly_eval_inPair c cantorOK S.shaped wP _ hi hj hin (fun i' hi' h' ↦ S.onePair j hj i' hi' i hi h' hin),
    eval_exprPoly]
  simp only [omega_xor cantorOK]

/-- A position in no pair pushes its own value. -/
theorem pushesAt_free (S : Shape c) (γ : E) {j : Nat} (hj : j < 2 ^ c.logN)
    (hno : ∀ i < c.pairs.size, ¬ InPairAt c i j) : pushesAt c wP γ j = wP.eval (omega j) :=
  pushPoly_eval_free c cantorOK S.shaped wP _ hj hno

/-- **The `t` round on a circuit**: unless `I` is zero, at most `4N + 1` points `t` are its roots. -/
theorem card_t_le (S : Shape c) {σP H A G : E[X]} (hσ : σP.natDegree < 2 ^ c.logN) (hw : wP.natDegree < 2 ^ c.logN)
    (hh : H.natDegree < 2 ^ c.logN) (ha : A.natDegree < 2 * 2 ^ c.logN) (hg : G.natDegree < 2 ^ c.logN)
    (α γ cα : E)
    (hne : iPoly (QuotientSecurity.digitPoly c.logN) σP wP (pushPoly c wP (gammasOf (VerifierSpec.of c) γ)) H A G α cα
      ≠ 0) :
    (Finset.univ.filter fun t ↦ (iPoly (QuotientSecurity.digitPoly c.logN) σP wP
      (pushPoly c wP (gammasOf (VerifierSpec.of c) γ)) H A G α cα).eval t = 0).card ≤ 4 * 2 ^ c.logN + 1 :=
  by convert card_iPoly_eval_eq_zero_le (vanishing_omega S) hσ hw (natDegree_pushPoly_le c S.shaped hw _)
      hh ha hg α cα hne
