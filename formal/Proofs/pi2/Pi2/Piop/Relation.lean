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

* `(α, γ)`: `card_alphaGamma_le`, at most `(2|T| − 1 + D)·|E|` pairs reach `LCOK` (`D` the balancing `γ`s, at most the
  residues' degree in `γ` when the relation fails: `card_balanced_le`);
* `t`: `lcOK_of_iPoly` (`I = 0` gives `LCOK`), `card_iPoly_eval_eq_zero_le` (at most `4N + 1` roots);
* D8t's `ρ`: `card_foldAt_eq_le` (at most `2^r − 1`), then `d8t_identity` (the claims give `I(t) = 0`);
* S32's block fold: `σ(t)` solved (`blockTail_eq_some_iff`), the cubic `P` the true one but at three `x`
  (`card_eval_eq_le`, `blockTail_check`), the half row the true one but at `2^(r−1) − 1` `ρ` (`card_foldAt_eq_le`), then
  `Θ = X v₀ + Y A(v)` (`block_theta`) and the same identity (`block_identity`).
-/

@[expose] public section

namespace Pi2.Piop

open LeanVM.Parameters Spec.Pi2 Polynomial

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

/-- **The relation, concretely** (a valid copy): every pull is the push meant for it, every position no push reaches is
zero, every push to a public tag is its public value, at every `γ`. -/
theorem satisfies_iff (hV : CopyValid (2 ^ c.logN) sigma (VerifierSpec.of c).portTerms.length
    (tauOf (VerifierSpec.of c))) :
    Satisfies c sigma scalars wP ↔ ∀ γ : E,
      (∀ i < 2 ^ c.logN, sigma i < 2 ^ c.logN → wP.eval (omega (sigma i)) = pushesAt c wP γ i) ∧
      (∀ k < 2 ^ c.logN, (∀ i < 2 ^ c.logN, sigma i ≠ k) → wP.eval (omega k) = 0) ∧
      ∀ i < 2 ^ c.logN, ∀ j < (VerifierSpec.of c).portTerms.length, sigma i = tauOf (VerifierSpec.of c) j →
        pushesAt c wP γ i = pubAt c scalars γ j :=
  forall_congr' fun _ ↦ balanced_iff _ _ _ hV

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

theorem pushesAt_free (S : Shape c) (γ : E) {j : Nat} (hj : j < 2 ^ c.logN)
    (hno : ∀ i < c.pairs.size, ¬ InPairAt c i j) : pushesAt c wP γ j = wP.eval (omega j) :=
  pushPoly_eval_free c cantorOK S.shaped wP _ hj hno

open Classical in
/-- **The round of `α, γ` on a circuit**: unless the relation holds for all but `D` values of `γ`, at most
`(2|T| − 1 + D)·|E|` pairs `(α, γ)` reach the state after them. The tags must have distinct points (below `2^36`). -/
theorem card_alphaGamma_le
    (hσ : ∀ i < 2 ^ c.logN, sigma i ∈ tags (2 ^ c.logN) (VerifierSpec.of c).portTerms.length
      (tauOf (VerifierSpec.of c)))
    (S : Shape c) (htags : ∀ j < (VerifierSpec.of c).portTerms.length, tauOf (VerifierSpec.of c) j < 2 ^ extBasis)
    (D : Nat) (hD : (Finset.univ.filter fun γ ↦ Balanced (2 ^ c.logN) sigma (VerifierSpec.of c).portTerms.length
      (tauOf (VerifierSpec.of c)) (fun i ↦ wP.eval (omega i)) (pushesAt c wP γ) (pubAt c scalars γ)).card ≤ D) :
    (Finset.univ.filter fun v : E × E ↦ LCOK omega (2 ^ c.logN) sigma (VerifierSpec.of c).portTerms.length
      (tauOf (VerifierSpec.of c)) (fun i ↦ wP.eval (omega i)) (pushesAt c wP v.2) (pubAt c scalars v.2) v.1).card ≤
      (2 * (tags (2 ^ c.logN) (VerifierSpec.of c).portTerms.length (tauOf (VerifierSpec.of c))).card - 1 + D) *
        Fintype.card E := by
  refine card_lcOK_le hσ (fun a ha b hb hab ↦ ?_) _ _ _ D hD
  have hlt : ∀ x ∈ tags (2 ^ c.logN) (VerifierSpec.of c).portTerms.length (tauOf (VerifierSpec.of c)),
      x < 2 ^ extBasis := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact lt_of_lt_of_le (Finset.mem_range.mp h) (Nat.pow_le_pow_right (by norm_num) S.logN_le_ext)
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
      exact htags j (Finset.mem_range.mp hj)
  exact omega_injOn cantorOK (hlt a ha) (hlt b hb) hab

/-- **The layout lemma on a circuit**: `I = 0` for `H` below `N` gives the state after `α, γ`. -/
theorem lcOK_of_iPoly_circuit (S : Shape c)
    (hσ : ∀ i < 2 ^ c.logN, sigma i ∈ tags (2 ^ c.logN) (VerifierSpec.of c).portTerms.length
      (tauOf (VerifierSpec.of c)))
    {σP : E[X]} (hσP : ∀ i < 2 ^ c.logN, σP.eval (omega i) = omega (sigma i)) {H A G : E[X]} {α γ : E}
    (hI : iPoly (QuotientSecurity.digitPoly c.logN) σP wP (pushPoly c wP (gammasOf (VerifierSpec.of c) γ)) H A G α
      (cOf omega (VerifierSpec.of c).portTerms.length (tauOf (VerifierSpec.of c)) (pubAt c scalars γ) α) = 0)
    (hH : H.natDegree < 2 ^ c.logN) :
    LCOK omega (2 ^ c.logN) sigma (VerifierSpec.of c).portTerms.length (tauOf (VerifierSpec.of c))
      (fun i ↦ wP.eval (omega i)) (pushesAt c wP γ) (pubAt c scalars γ) α :=
  lcOK_of_iPoly (vanishing_omega S) hσ hσP _ hI hH

/-- **The `t` round on a circuit**: unless `I` is zero, at most `4N + 1` points `t` are its roots. -/
theorem card_t_le (S : Shape c) {σP H A G : E[X]} (hσ : σP.natDegree < 2 ^ c.logN) (hw : wP.natDegree < 2 ^ c.logN)
    (hh : H.natDegree < 2 ^ c.logN) (ha : A.natDegree < 2 * 2 ^ c.logN) (hg : G.natDegree < 2 ^ c.logN)
    (α γ cα : E)
    (hne : iPoly (QuotientSecurity.digitPoly c.logN) σP wP (pushPoly c wP (gammasOf (VerifierSpec.of c) γ)) H A G α cα
      ≠ 0) :
    (Finset.univ.filter fun t ↦ (iPoly (QuotientSecurity.digitPoly c.logN) σP wP
      (pushPoly c wP (gammasOf (VerifierSpec.of c) γ)) H A G α cα).eval t = 0).card ≤ 4 * 2 ^ c.logN + 1 :=
  by convert card_iPoly_eval_eq_zero_le (vanishing_omega S) hσ hw (natDegree_pushPoly_le c S.shaped hw _) hh ha hg α cα hne

/-- info: 'Pi2.Piop.card_alphaGamma_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.card_alphaGamma_le

/-- info: 'Pi2.Piop.lcOK_of_iPoly_circuit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.lcOK_of_iPoly_circuit

/-- info: 'Pi2.Piop.card_t_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.card_t_le

end Pi2.Piop

end
