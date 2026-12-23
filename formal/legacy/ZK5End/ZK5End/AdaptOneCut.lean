-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `AdaptOne`): `AdaptOne` from the experiments cut at a bad claim, the bad claims counted once.
import ZK5End.AdaptOne

/-!
# `AdaptOne` from the cut experiments

The world cuts a bad claim (**`adaptCut`**: where the claim is bad or long, `BadOne`, the verdict is `false` and
nothing is opened), so the cut experiments open only good claims of at most `L.n` coordinates. Two statements give
`AdaptOne` (`adaptOne_of_cut`):

* **`CutCore L good ε Qpre`**: the real and the simulated cut experiments within `ε (Q + Qpre)`;
* **`FlagStep L good ε Qpre`**: the bad claim's probability in the simulated world (`flagAt true`) at most the real
  world's (`flagAt false = flagOne`, `flagAt_false`) plus `ε (Q + Qpre)`: a claim chosen after the commitment, no
  opening.

The bad claims are counted once: `Pr[adaptOne] ≤ Pr[adaptCut] + Pr[flagAt]` and `Pr[adaptCut] ≤ Pr[adaptOne]`
in each world (identical until the bad claim, the cut verdict `false`).
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient5 V5zCore
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

/-! ### Identical until bad -/

section Prob

variable {γ : Type}

/-- **Identical until bad**: continuations that agree off `B` give events within `Pr[B]`. -/
theorem prEvent_bind_le_add (X : ProbComp γ) (f g : γ → ProbComp Bool) (B : γ → Bool)
    (h : ∀ x, B x = false → f x = g x) :
    Pr{let b ← X >>= f}[b = true] ≤ Pr{let b ← X >>= g}[b = true] + Pr{let x ← X}[B x = true] := by
  classical
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum, prEvent_eq_tsum_ite, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x ↦ ?_
  by_cases hB : B x = true
  · rw [ite_cond_eq_true _ _ (eq_true hB)]
    exact (mul_le_of_le_one_right' (prEvent_le_one _)).trans le_add_self
  · rw [ite_cond_eq_false _ _ (eq_false hB), add_zero, h x (by simpa using hB)]

/-- **A cut continuation**: one that answers `false` on `B` and agrees with `f` elsewhere is at most `f`. -/
theorem prEvent_bind_cut_le (X : ProbComp γ) (f g : γ → ProbComp Bool) (B : γ → Bool)
    (h : ∀ x, B x = false → f x = g x) (hcut : ∀ x, B x = true → g x = pure false) :
    Pr{let b ← X >>= g}[b = true] ≤ Pr{let b ← X >>= f}[b = true] := by
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  refine ENNReal.tsum_le_tsum fun x ↦ ?_
  by_cases hB : B x = true
  · rw [hcut x hB]
    simp
  · rw [h x (by simpa using hB)]

theorem run'_bind_eq {σ α β : Type} (m : StateT σ ProbComp α) (k : α → StateT σ ProbComp β) (s : σ) :
    (m >>= k).run' s = m.run s >>= fun p ↦ (k p.1).run' p.2 := by
  simp only [StateT.run'_eq, StateT.run_bind, map_bind]

end Prob

variable (L : V5zCore.Layout)

/-! ### The experiments' common prefix -/

/-- **The prefix** in the world `simX`: the mask, the commitment, `mid`'s output. -/
def preOne (simX : Bool) {σ : Type} (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim))) :
    StateT SimState ProbComp ((Fin L.maskDim → K) × (Hd5 × Commitment) × (Bool ⊕ (σ × Commitment × Claim))) := do
  let r ← liftSim (sampleWords L.maskDim)
  let p ← oneCommit L simX (L.table D r).toArray
  let e ← liftSim (mid p.2)
  return (r, p, e)

/-- **The continuation**: the verdict, or the claim opened (`simOpen`) and `post`. -/
def contOne {σ : Type} (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (x : (Fin L.maskDim → K) × (Hd5 × Commitment) × (Bool ⊕ (σ × Commitment × Claim))) :
    StateT SimState ProbComp Bool :=
  match x.2.2 with
  | .inl b => pure b
  | .inr (st, c, claim) => do
    let o ← simOpen x.2.1.1 c claim
    liftSim (post st o)

/-- **The prefix's bad claim** (`BadOne` on the table, its commitment, the claim). -/
def flagOf (good : List E → Prop) {σ : Type} (D : Fin L.dataDim → K)
    (x : (Fin L.maskDim → K) × (Hd5 × Commitment) × (Bool ⊕ (σ × Commitment × Claim))) : Bool :=
  match x.2.2 with
  | .inl _ => false
  | .inr (_, c, claim) => BadOne L good (L.table D x.1).toArray x.2.1.2 c claim

/-- **The cut continuation**: `false` on a bad claim, `contOne` otherwise. -/
def cutCont (good : List E → Prop) {σ : Type} (D : Fin L.dataDim → K)
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (x : (Fin L.maskDim → K) × (Hd5 × Commitment) × (Bool ⊕ (σ × Commitment × Claim))) :
    StateT SimState ProbComp Bool :=
  if flagOf L good D x = true then pure false else contOne L post x

/-- **The cut experiment** in the world `simX`: a bad or long claim is not opened, the verdict `false`. -/
def adaptCut (simX : Bool) (good : List E → Prop) {σ : Type} (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (E₀ : Edges) : ProbComp Bool :=
  (preOne L simX D mid >>= cutCont L good D post).run' (E₀, [])

/-- **The bad claim's event** in the world `simX` (`flagAt false` is `flagOne`, `flagAt_false`). -/
def flagAt (simX : Bool) (good : List E → Prop) {σ : Type} (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim))) (E₀ : Edges) :
    ProbComp Bool :=
  (preOne L simX D mid >>= fun x ↦ pure (flagOf L good D x)).run' (E₀, [])

theorem adaptOneBody_eq (simX : Bool) {σ : Type} (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) :
    adaptOneBody L simX D mid post = preOne L simX D mid >>= contOne L post := by
  unfold adaptOneBody preOne
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun r ↦ bind_congr fun p ↦ bind_congr fun e ↦ ?_
  rcases e with b | ⟨st, c, claim⟩ <;> rfl

theorem flagAt_false (good : List E → Prop) {σ : Type} (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim))) (E₀ : Edges) :
    flagAt L false good D mid E₀ = flagOne L good D mid E₀ := by
  unfold flagAt flagOne preOne
  congr 1
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun r ↦ bind_congr fun p ↦ bind_congr fun e ↦ ?_
  rcases e with b | ⟨st, c, claim⟩ <;> rfl

/-- **Identical until the bad claim**: `adaptOne ≤ adaptCut + flagAt`. -/
theorem adaptOne_le_cut_add (simX : Bool) (good : List E → Prop) {σ : Type} (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (E₀ : Edges) :
    Pr{let b ← adaptOne L simX D mid post E₀}[b = true] ≤
      Pr{let b ← adaptCut L simX good D mid post E₀}[b = true] +
        Pr{let b ← flagAt L simX good D mid E₀}[b = true] := by
  unfold adaptOne adaptCut flagAt
  rw [adaptOneBody_eq, run'_bind_eq, run'_bind_eq, run'_bind_eq]
  have hf : Pr{let b ← (preOne L simX D mid).run (E₀, []) >>= fun p ↦
      (pure (flagOf L good D p.1) : StateT SimState ProbComp Bool).run' p.2}[b = true] =
      Pr{let x ← (preOne L simX D mid).run (E₀, [])}[flagOf L good D x.1 = true] := by
    rw [prEvent_bind_eq_tsum, prEvent_eq_tsum_ite]
    refine tsum_congr fun x ↦ ?_
    by_cases h : flagOf L good D x.1 = true <;> simp [h, StateT.run'_eq]
  rw [hf]
  refine prEvent_bind_le_add ((preOne L simX D mid).run (E₀, [])) (fun p ↦ (contOne L post p.1).run' p.2)
    (fun p ↦ (cutCont L good D post p.1).run' p.2) (fun x ↦ flagOf L good D x.1) fun x hx ↦ ?_
  rw [cutCont, if_neg (by simp [hx])]

/-- **The cut experiment is at most the uncut one.** -/
theorem adaptCut_le (simX : Bool) (good : List E → Prop) {σ : Type} (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (E₀ : Edges) :
    Pr{let b ← adaptCut L simX good D mid post E₀}[b = true] ≤
      Pr{let b ← adaptOne L simX D mid post E₀}[b = true] := by
  unfold adaptOne adaptCut
  rw [adaptOneBody_eq, run'_bind_eq, run'_bind_eq]
  refine prEvent_bind_cut_le _ _ _ (fun x ↦ flagOf L good D x.1) (fun x hx ↦ ?_) fun x hx ↦ ?_
  · simp only [cutCont, hx, Bool.false_eq_true, ite_false]
  · simp only [cutCont, hx, ite_true]
    rfl

/-! ### The two statements and `AdaptOne` -/

/-- **The cut core**: the real and the simulated cut experiments (only good claims of at most `L.n` coordinates
opened) within `ε (Q + Qpre)`, for every `E₀` of at most `Qpre` edges, all data and every environment of at most
`Q` calls. -/
def CutCore (good : List E → Prop) (ε : ℕ → ℝ≥0∞) (Qpre : ℕ) : Prop :=
  ∀ {σ : Type} (E₀ : Edges) (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (Q₁ Q₂ Q : ℕ),
    E₀.length ≤ Qpre → Q₁ + Q₂ ≤ Q →
    (∀ c, QueryCostAtMost (mid c) permutationCallCost Q₁) →
    (∀ s o, QueryCostAtMost (post s o) permutationCallCost Q₂) →
    Within (adaptCut L false good D mid post E₀) (adaptCut L true good D mid post E₀) (ε (Q + Qpre))

/-- **The bad claim in the simulated world**: at most its probability in the real world plus `ε (Q + Qpre)` (the
claim chosen after the commitment; nothing opened). -/
def FlagStep (good : List E → Prop) (ε : ℕ → ℝ≥0∞) (Qpre : ℕ) : Prop :=
  ∀ {σ : Type} (E₀ : Edges) (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim))) (Q₁ Q : ℕ),
    E₀.length ≤ Qpre → Q₁ ≤ Q → (∀ c, QueryCostAtMost (mid c) permutationCallCost Q₁) →
    Pr{let b ← flagAt L true good D mid E₀}[b = true] ≤ Pr{let b ← flagAt L false good D mid E₀}[b = true] +
      ε (Q + Qpre)

/-- **`AdaptOne` from the cut core and the flag step**: within `εc + εf`. -/
theorem adaptOne_of_cut {good : List E → Prop} {εc εf : ℕ → ℝ≥0∞} {Qpre : ℕ} (hC : CutCore L good εc Qpre)
    (hF : FlagStep L good εf Qpre) : AdaptOne L good (fun Q ↦ εc Q + εf Q) Qpre := by
  intro σ E₀ D mid post Q₁ Q₂ Q hE hQ hmid hpost
  have hc := hC E₀ D mid post Q₁ Q₂ Q hE hQ hmid hpost
  have hf := hF E₀ D mid Q₁ Q hE (by omega) hmid
  rw [← flagAt_false]
  beta_reduce
  set A₀ := Pr{let b ← adaptOne L false D mid post E₀}[b = true]
  set A₁ := Pr{let b ← adaptOne L true D mid post E₀}[b = true]
  set C₀ := Pr{let b ← adaptCut L false good D mid post E₀}[b = true]
  set C₁ := Pr{let b ← adaptCut L true good D mid post E₀}[b = true]
  set F₀ := Pr{let b ← flagAt L false good D mid E₀}[b = true]
  set F₁ := Pr{let b ← flagAt L true good D mid E₀}[b = true]
  have a₀ : A₀ ≤ C₀ + F₀ := adaptOne_le_cut_add L false good D mid post E₀
  have a₁ : A₁ ≤ C₁ + F₁ := adaptOne_le_cut_add L true good D mid post E₀
  have b₀ : C₀ ≤ A₀ := adaptCut_le L false good D mid post E₀
  have b₁ : C₁ ≤ A₁ := adaptCut_le L true good D mid post E₀
  refine ⟨?_, ?_⟩
  · calc A₀ ≤ C₀ + F₀ := a₀
      _ ≤ (C₁ + εc (Q + Qpre)) + F₀ := by gcongr; exact hc.1
      _ ≤ (A₁ + εc (Q + Qpre)) + F₀ := by gcongr
      _ ≤ A₁ + (εc (Q + Qpre) + εf (Q + Qpre) + F₀) := by
        rw [add_assoc A₁]; gcongr; exact le_add_right le_rfl
  · calc A₁ ≤ C₁ + F₁ := a₁
      _ ≤ (C₀ + εc (Q + Qpre)) + (F₀ + εf (Q + Qpre)) := by gcongr; exact hc.2
      _ ≤ (A₀ + εc (Q + Qpre)) + (F₀ + εf (Q + Qpre)) := by gcongr
      _ = A₀ + (εc (Q + Qpre) + εf (Q + Qpre) + F₀) := by ring

end

end V5z.StepWT

/-- info: 'V5z.StepWT.adaptOne_of_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.adaptOne_of_cut
