-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s middle step C1 ≈ C2): the adaptive swap of the opened table reduced to one opening
-- from a fixed state, the mask on the answer's fibre (`ZK_PLAIN_WHIR.md` §4).
import ZK5End.AdaptCutFib

/-!
# C1 ≈ C2 from the opening on a fibre: `cutSwap_of_openSwap`

`adaptHyb L false` (C1, the real table opened) and `adaptHyb L true` (C2, the fake table) share the simulated
prefix; `within_of_fib` reduces them to their continuations weighted over the answer's fibre. Where `mid` returns a
verdict, or a claim the cut drops whatever the mask (its commitment not the table's, its point not `good` or longer
than `L.n`), the two continuations are the same (`hybCont_eq_of_inl`, `hybCont_eq_of_cut`). What is left is
**`OpenSwap`**: at a commitment whose out-of-domain point `z` has `GZ z`, the answer `o`, a good claim on that
commitment and any state `s`, the two openings weighted over the fibre `{r : ansOf L D r z = o}` are within two bad
continuations' weights. This is Theorem 1 (`W`) or 5 (`T`) for **one opening from the state `s`, the mask uniform on
the answer's fibre**, the data `D` and the fake data at the claim (Lemma 2's shift `r ↦ fixMask`, which keeps the
answer: `ZK_PLAIN_WHIR.md` §4), in the hybrid with the opened leaves programmed.

**`cutSwap_of_openSwap`**: `OpenSwap … bad₀ bad₁ GZ → Within C1 C2 (Pr[bad₀] + Pr[bad₁] + Pr[GZ z = false])`,
`Pr[badᵢ]` the bad continuations' probabilities after the simulated prefix and `Pr[GZ z = false]` the commitment's point's.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient5 V5zCore
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

variable (L : V5zCore.Layout)

/-- **The swap of one opening on the answer's fibre**: at every commitment whose point has `GZ z`, every answer
`o`, every good claim on that commitment (its commitment `⟨root, o⟩`, its point `good` and of at most `L.n`
coordinates) and every state, C1's and C2's continuations weighted over the fibre are within `bad₀`'s and `bad₁`'s. -/
def OpenSwap (good : List E → Prop) (rev : RevF L) {σ : Type} (D : Fin L.dataDim → K)
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (bad₀ bad₁ : PreOut L σ → StateT SimState ProbComp Bool) (GZ : List E → Bool) : Prop :=
  ∀ (w : SimPre) (o : E) (st : σ) (c : Commitment) (claim : Claim) (s : SimState), GZ w.z = true →
    c = ⟨w.root, o⟩ → good claim.point → claim.point.length ≤ L.n →
    fibSum L (hybCont L false good rev D post) D w o (.inr (st, c, claim)) s ≤
        fibSum L (hybCont L true good rev D post) D w o (.inr (st, c, claim)) s +
          (fibSum L bad₀ D w o (.inr (st, c, claim)) s + fibSum L bad₁ D w o (.inr (st, c, claim)) s) ∧
      fibSum L (hybCont L true good rev D post) D w o (.inr (st, c, claim)) s ≤
        fibSum L (hybCont L false good rev D post) D w o (.inr (st, c, claim)) s +
          (fibSum L bad₀ D w o (.inr (st, c, claim)) s + fibSum L bad₁ D w o (.inr (st, c, claim)) s)

/-- A verdict of `mid` is kept, whatever the table. -/
theorem hybCont_eq_of_inl (fake : Bool) (good : List E → Prop) (rev : RevF L) {σ : Type} (D : Fin L.dataDim → K)
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (w : SimPre)
    (r : Fin L.maskDim → K) (o : E) (b : Bool) :
    hybCont L fake good rev D post (preOut L w r o (.inl b)) = pure b := by
  simp [hybCont, flagOf, preOut]

/-- A claim the cut drops whatever the mask (its commitment not the table's, its point not `good` or too long). -/
theorem hybCont_eq_of_cut (fake : Bool) (good : List E → Prop) (rev : RevF L) {σ : Type} (D : Fin L.dataDim → K)
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (w : SimPre)
    (r : Fin L.maskDim → K) (o : E) (st : σ) (c : Commitment) (claim : Claim)
    (h : ¬ (c = ⟨w.root, o⟩ ∧ good claim.point ∧ claim.point.length ≤ L.n)) :
    hybCont L fake good rev D post (preOut L w r o (.inr (st, c, claim))) = pure false := by
  have hf : flagOf L good D (preOut L w r o (.inr (st, c, claim))) = true := by
    simp only [flagOf, preOut, BadOne, BadOpen, Bool.or_eq_true, decide_eq_true_eq]
    by_cases h₁ : c = ⟨w.root, o⟩
    · by_cases h₂ : good claim.point
      · exact Or.inr (Nat.lt_of_not_le fun hl ↦ h ⟨h₁, h₂, hl⟩)
      · exact Or.inl (by classical exact decide_eq_true (Or.inr (Or.inr h₂)))
    · exact Or.inl (by classical exact decide_eq_true (Or.inl h₁))
  simp only [hybCont, hf, ite_true]

/-- **C1 ≈ C2 from the swap of one opening on the answer's fibre.** -/
theorem cutSwap_of_openSwap (good : List E → Prop) (rev : RevF L) {σ : Type} (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (bad₀ bad₁ : PreOut L σ → StateT SimState ProbComp Bool) (GZ : List E → Bool)
    (h : OpenSwap L good rev D post bad₀ bad₁ GZ) (E₀ : Edges) :
    Within (adaptHyb L false good rev D mid post E₀) (adaptHyb L true good rev D mid post E₀)
      (Pr{let b ← (preOne L true D mid >>= bad₀).run' (E₀, [])}[b = true] +
        Pr{let b ← (preOne L true D mid >>= bad₁).run' (E₀, [])}[b = true] +
        Pr{let ws ← (simCommitPre L.n).run (E₀, [])}[GZ ws.1.z = false]) := by
  refine within_of_fib L D mid _ _ bad₀ bad₁ GZ (E₀, []) fun w o e s hz ↦ ?_
  rcases e with b | ⟨st, c, claim⟩
  · have e₀ : fibSum L (hybCont L false good rev D post) D w o (.inl b) s =
        fibSum L (hybCont L true good rev D post) D w o (.inl b) s := by
      unfold fibSum
      simp only [hybCont_eq_of_inl]
    rw [e₀]
    exact ⟨le_self_add, le_self_add⟩
  · by_cases hg : c = ⟨w.root, o⟩ ∧ good claim.point ∧ claim.point.length ≤ L.n
    · exact h w o st c claim s hz hg.1 hg.2.1 hg.2.2
    · have e₀ : fibSum L (hybCont L false good rev D post) D w o (.inr (st, c, claim)) s =
          fibSum L (hybCont L true good rev D post) D w o (.inr (st, c, claim)) s := by
        unfold fibSum
        simp only [hybCont_eq_of_cut L _ good rev D post w _ o st c claim hg]
      rw [e₀]
      exact ⟨le_self_add, le_self_add⟩

end

end V5z.StepWT

/-- info: 'V5z.StepWT.cutSwap_of_openSwap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.cutSwap_of_openSwap
