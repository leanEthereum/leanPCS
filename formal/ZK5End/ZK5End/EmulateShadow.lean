-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `StepW` with `T` simulated first): `PlainZkTable.Emulate`'s private lookup with its own list for
-- forward calls, so that edges already in the state may be kept privately as well (`close_prog_emulate2`). The
-- proof is `Emulate.close_both`'s, its `NoConf` replaced by the lookups' agreement (`Agree`).
import PlainZkTable.Emulate

/-!
# A private lookup whose forward list shadows the state

`Emulate.close_prog_emulate` keeps the programmed edges `V` private (`emulate V`) and asks that no edge of `V` share
an input or an output with an edge of the state `E` or the programmed edges `W` (`NoConf`). That fails when an input
of `V` is already an edge's of the state (the programmed edge is then shadowed: the oracle answers the state's
edge). Here the private lookup has **its own list for forward calls** (`emulate2 Vf Vi`: forward calls looked up in
`Vf`, inverse calls in `Vi`, any other passed on); with `Vf` the state's shadowing edges in front of `V` and `Vi = V`
it answers like the programmed oracle as long as the two **agree** on every lookup (`Agree V Vf W E`), which a fresh
answer outside the recorded points keeps (`agree_fwd`, `agree_inv`).

**`close_prog_emulate2`**, **`close_emulate_prog2`**: for a computation of at most `Q` calls, from edges `E` with
`Agree V Vf W E` and `|E| + |V| + |W| + Q ≤ Lmax < |state|`, the oracle with `V` programmed in front of `W` and the
private lookup `emulate2 Vf V` in front of `W` are within `Q δ` and `2 Q δ`, `δ = |V| / (|state| − Lmax)`.
-/

namespace V5zCore.PlainZkTable.Emulate

open OracleComp OracleSpec Common MerkleHide PcsQuotient.EndToEnd PcsQuotient.EndToEnd.Eager
open LeanVM.Semantics LeanVM.Protocol
open scoped ENNReal

set_option autoImplicit false

noncomputable section

/-- **A private lookup with a forward list and an inverse list**: a forward call `Vf` answers is answered from
`Vf`, an inverse call `Vi` answers from `Vi`, any other passed on to the model. -/
def emulate2 (Vf Vi : PE) : QueryImpl RandomPermutationOracles (OracleComp RandomPermutationOracles)
  | .inl n => liftM (RandomPermutationOracles.query (.inl n))
  | .inr (.forward x) => match forwardLookup Vf x with
    | some y => pure y
    | none => liftM (RandomPermutationOracles.query (.inr (.forward x)))
  | .inr (.inverse y) => match inverseLookup Vi y with
    | some x => pure x
    | none => liftM (RandomPermutationOracles.query (.inr (.inverse y)))

/-- The private lookup in front of the simulator's oracle with `W`, on the edges alone. -/
def privE2 (Vf Vi W : PE) : QueryImpl RandomPermutationOracles (StateT PE ProbComp)
  | .inl n => coinE n
  | .inr (.forward x) => match forwardLookup Vf x with
    | some y => pure y
    | none => permWith W (.forward x)
  | .inr (.inverse y) => match inverseLookup Vi y with
    | some x => pure x
    | none => permWith W (.inverse y)

theorem emulate2_run (Vf Vi W : PE) (t : RandomPermutationOracles.Domain) (E : PE) :
    (simulateQ progImpl (emulate2 Vf Vi t)).run (E, W) = (fun z ↦ (z.1, (z.2, W))) <$> (privE2 Vf Vi W t).run E := by
  rcases t with n | (x | y)
  · simp only [emulate2, privE2, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
    rw [progImpl_run]
    rfl
  · simp only [emulate2, privE2]
    cases forwardLookup Vf x with
    | some y => simp
    | none =>
      simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
      rw [progImpl_run]
      rfl
  · simp only [emulate2, privE2]
    cases inverseLookup Vi y with
    | some x => simp
    | none =>
      simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
      rw [progImpl_run]
      rfl

/-- **The private lookup run by the simulator's oracle** is `privE2`. -/
theorem run_emulate2 {α : Type} (Vf Vi W : PE) (oa : OracleComp RandomPermutationOracles α) (E : PE) :
    (simulateQ progImpl (simulateQ (emulate2 Vf Vi) oa)).run (E, W) =
      (fun z ↦ (z.1, (z.2, W))) <$> (simulateQ (privE2 Vf Vi W) oa).run E := by
  induction oa using OracleComp.inductionOn generalizing E with
  | pure a => simp
  | query_bind t k ih =>
    rw [run_qb]
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind]
    rw [emulate2_run, bind_map_left, map_bind]
    exact bind_congr fun z ↦ ih z.1 z.2

/-! ### The lookups' agreement -/

/-- **The lookups agree**: a forward lookup of the programmed oracle (`E`, then `V`, then `W`) is `Vf`'s, else
`E ++ W`'s; an inverse lookup is `V`'s, else `E ++ W`'s; and `Vf`'s inputs are recorded points. -/
def Agree (V Vf W E : PE) : Prop :=
  (∀ x, forwardLookup (E ++ (V ++ W)) x = (forwardLookup Vf x).or (forwardLookup (E ++ W) x)) ∧
  (∀ y, inverseLookup (E ++ (V ++ W)) y = (inverseLookup V y).or (inverseLookup (E ++ W) y)) ∧
  (∀ e ∈ Vf, e.1 ∈ (E ++ (V ++ W)).map Prod.fst)

theorem fl_none_of {l : PE} {x : KeccakState} (h : ∀ e ∈ l, e.1 ≠ x) : forwardLookup l x = none := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨a, b⟩ := e
    simp only [forwardLookup]
    rw [if_neg (h (a, b) List.mem_cons_self)]
    exact ih fun e he ↦ h e (List.mem_cons_of_mem _ he)

theorem il_none_of {l : PE} {y : KeccakState} (h : ∀ e ∈ l, e.2 ≠ y) : inverseLookup l y = none := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨a, b⟩ := e
    simp only [inverseLookup]
    rw [if_neg (h (a, b) List.mem_cons_self)]
    exact ih fun e he ↦ h e (List.mem_cons_of_mem _ he)

theorem fl_cons_self (x z : KeccakState) (l : PE) : forwardLookup ((x, z) :: l) x = some z := by
  simp [forwardLookup]

theorem fl_cons_ne {x z x' : KeccakState} (l : PE) (h : x ≠ x') :
    forwardLookup ((x, z) :: l) x' = forwardLookup l x' := by
  simp [forwardLookup, h]

theorem il_cons_self (x z : KeccakState) (l : PE) : inverseLookup ((x, z) :: l) z = some x := by
  simp [inverseLookup]

theorem il_cons_ne {x z z' : KeccakState} (l : PE) (h : z ≠ z') :
    inverseLookup ((x, z) :: l) z' = inverseLookup l z' := by
  simp [inverseLookup, h]

/-- **A fresh forward answer outside the recorded outputs keeps the agreement.** -/
theorem agree_fwd {V Vf W E : PE} (hA : Agree V Vf W E) {x z : KeccakState}
    (hx : forwardLookup (E ++ (V ++ W)) x = none) (hz : z ∉ (E ++ (V ++ W)).map Prod.snd) :
    Agree V Vf W ((x, z) :: E) := by
  obtain ⟨hF, hI, hM⟩ := hA
  have hVf : forwardLookup Vf x = none := by
    have := hF x
    rw [hx] at this
    cases h : forwardLookup Vf x with
    | none => rfl
    | some w => rw [h, Option.some_or] at this; cases this
  have hVz : inverseLookup V z = none := il_none_of fun e he h ↦ hz (by
    simp only [List.map_append, List.mem_append, List.mem_map]
    exact Or.inr (Or.inl ⟨e, he, h⟩))
  refine ⟨fun x' ↦ ?_, fun y' ↦ ?_, fun e he ↦ ?_⟩
  · simp only [List.cons_append]
    by_cases h : x = x'
    · subst h
      rw [fl_cons_self, fl_cons_self, hVf, Option.none_or]
    · rw [fl_cons_ne _ h, fl_cons_ne _ h]
      exact hF x'
  · simp only [List.cons_append]
    by_cases h : z = y'
    · subst h
      rw [il_cons_self, il_cons_self, hVz, Option.none_or]
    · rw [il_cons_ne _ h, il_cons_ne _ h]
      exact hI y'
  · have := hM e he
    simp only [List.cons_append, List.map_cons, List.mem_cons]
    exact Or.inr this

/-- **A fresh inverse answer outside the recorded inputs keeps the agreement.** -/
theorem agree_inv {V Vf W E : PE} (hA : Agree V Vf W E) {y z : KeccakState}
    (hy : inverseLookup (E ++ (V ++ W)) y = none) (hz : z ∉ (E ++ (V ++ W)).map Prod.fst) :
    Agree V Vf W ((z, y) :: E) := by
  obtain ⟨hF, hI, hM⟩ := hA
  have hVy : inverseLookup V y = none := by
    have := hI y
    rw [hy] at this
    cases h : inverseLookup V y with
    | none => rfl
    | some w => rw [h, Option.some_or] at this; cases this
  have hVf : forwardLookup Vf z = none := fl_none_of fun e he h ↦ hz (h ▸ hM e he)
  refine ⟨fun x' ↦ ?_, fun y' ↦ ?_, fun e he ↦ ?_⟩
  · simp only [List.cons_append]
    by_cases h : z = x'
    · subst h
      rw [fl_cons_self, fl_cons_self, hVf, Option.none_or]
    · rw [fl_cons_ne _ h, fl_cons_ne _ h]
      exact hF x'
  · simp only [List.cons_append]
    by_cases h : y = y'
    · subst h
      rw [il_cons_self, il_cons_self, hVy, Option.none_or]
    · rw [il_cons_ne _ h, il_cons_ne _ h]
      exact hI y'
  · have := hM e he
    simp only [List.cons_append, List.map_cons, List.mem_cons]
    exact Or.inr this

/-- A known forward input: both oracles answer it alike. -/
theorem fwd_some2 {V Vf W E : PE} (hA : Agree V Vf W E) {x y : KeccakState}
    (h : forwardLookup (E ++ (V ++ W)) x = some y) :
    (progE (V ++ W) (.inr (.forward x))).run E = pure (y, E) ∧
      (privE2 Vf V W (.inr (.forward x))).run E = pure (y, E) := by
  refine ⟨permWith_fwd_some h, ?_⟩
  have e := hA.1 x
  rw [h] at e
  cases hV : forwardLookup Vf x with
  | some y' =>
    rw [hV, Option.some_or, Option.some.injEq] at e
    subst e
    simp only [privE2, hV]
    rfl
  | none =>
    rw [hV, Option.none_or] at e
    simp only [privE2, hV]
    exact permWith_fwd_some e.symm

/-- A known inverse input: both oracles answer it alike. -/
theorem inv_some2 {V Vf W E : PE} (hA : Agree V Vf W E) {x y : KeccakState}
    (h : inverseLookup (E ++ (V ++ W)) y = some x) :
    (progE (V ++ W) (.inr (.inverse y))).run E = pure (x, E) ∧
      (privE2 Vf V W (.inr (.inverse y))).run E = pure (x, E) := by
  refine ⟨permWith_inv_some h, ?_⟩
  have e := hA.2.1 y
  rw [h] at e
  cases hV : inverseLookup V y with
  | some x' =>
    rw [hV, Option.some_or, Option.some.injEq] at e
    subst e
    simp only [privE2, hV]
    rfl
  | none =>
    rw [hV, Option.none_or] at e
    simp only [privE2, hV]
    exact permWith_inv_some e.symm

/-! ### The two runs -/

set_option maxHeartbeats 4000000 in
/-- **The two runs are close**: the simulator's oracle with `V` programmed in front of `W`, and the private lookup
`emulate2 Vf V` in front of the simulator's oracle with `W`, on the edges alone, while the lookups agree. -/
theorem close_both2 (V Vf W : PE) {Lmax : ℕ} (hL : Lmax < Fintype.card KeccakState) {α : Type}
    (oa : OracleComp RandomPermutationOracles α) :
    ∀ (Q : ℕ), QueryCostAtMost oa permutationCallCost Q → ∀ E : PE, Agree V Vf W E →
      E.length + V.length + W.length + Q ≤ Lmax →
      CloseF ((simulateQ (progE (V ++ W)) oa).run E) ((simulateQ (privE2 Vf V W) oa).run E) (Q * δ V Lmax) ∧
        CloseF ((simulateQ (privE2 Vf V W) oa).run E) ((simulateQ (progE (V ++ W)) oa).run E)
          (2 * Q * δ V Lmax) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro Q _ E _ _
    simp only [simulateQ_pure, StateT.run_pure]
    exact ⟨(CloseF.refl _).mono bot_le, (CloseF.refl _).mono bot_le⟩
  | query_bind t k ih =>
    intro Q hQ E hA hlen
    rw [isWeightBound_query_bind_iff] at hQ
    rw [run_qb, run_qb]
    rcases t with n | (x | y)
    · have hQ' : ∀ u, QueryCostAtMost (k u) permutationCallCost Q := fun u ↦ by
        simpa [permutationCallCost] using hQ.2 u
      have e₁ : (progE (V ++ W) (.inl n)).run E =
          (fun u ↦ (u, E)) <$> (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) := rfl
      have e₂ : (privE2 Vf V W (.inl n)).run E =
          (fun u ↦ (u, E)) <$> (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) := rfl
      rw [e₁, e₂, bind_map_left, bind_map_left]
      exact ⟨bind_left_const _ fun u ↦ (ih u Q (hQ' u) E hA hlen).1,
        bind_left_const _ fun u ↦ (ih u Q (hQ' u) E hA hlen).2⟩
    · have hQ1 : 1 ≤ Q := by simpa [permutationCallCost] using hQ.1
      have hQ' : ∀ u, QueryCostAtMost (k u) permutationCallCost (Q - 1) := fun u ↦ by
        simpa [permutationCallCost] using hQ.2 u
      rcases hfx : forwardLookup (E ++ (V ++ W)) x with _ | y
      · have h3 := hA.1 x
        rw [hfx] at h3
        have hVf : forwardLookup Vf x = none := by
          cases h : forwardLookup Vf x with
          | none => rfl
          | some w => rw [h, Option.some_or] at h3; cases h3
        have hEW : forwardLookup (E ++ W) x = none := by
          rw [hVf, Option.none_or] at h3; exact h3.symm
        have e₁ : (progE (V ++ W) (.inr (.forward x))).run E =
            (fun z ↦ (z, (x, z) :: E)) <$> uniformAvoiding ((E ++ (V ++ W)).map Prod.snd) :=
          permWith_fwd_none hfx
        have e₂ : (privE2 Vf V W (.inr (.forward x))).run E =
            (fun z ↦ (z, (x, z) :: E)) <$> uniformAvoiding ((E ++ W).map Prod.snd) := by
          simp only [privE2, hVf]
          exact permWith_fwd_none hEW
        rw [e₁, e₂]
        have hsub : ∀ z ∈ (E ++ W).map Prod.snd, z ∈ (E ++ (V ++ W)).map Prod.snd := by
          intro z hz
          simp only [List.map_append, List.mem_append] at hz ⊢
          rcases hz with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        have hex : ∀ z ∈ (E ++ (V ++ W)).map Prod.snd, z ∉ (E ++ W).map Prod.snd → z ∈ V.map Prod.snd := by
          intro z hz hz'
          simp only [List.map_append, List.mem_append, not_or] at hz hz' ⊢
          rcases hz with h | h | h
          · exact absurd h hz'.1
          · exact h
          · exact absurd h hz'.2
        have hl₁ : ((E ++ (V ++ W)).map Prod.snd).length ≤ Lmax := by
          simp only [List.length_map, List.length_append]; omega
        have hl₂ : ((E ++ W).map Prod.snd).length ≤ Lmax := by
          simp only [List.length_map, List.length_append]; omega
        have hnc : ∀ z, z ∉ (E ++ (V ++ W)).map Prod.snd → Agree V Vf W ((x, z) :: E) :=
          fun z hz ↦ agree_fwd hA hfx hz
        have hlen' : ∀ z, ((x, z) :: E).length + V.length + W.length + (Q - 1) ≤ Lmax := by
          intro z; simp only [List.length_cons]; omega
        have hVl : (V.map Prod.snd).length = V.length := List.length_map _
        constructor
        · refine (close_fresh (Vout := V.map Prod.snd) hsub hex hl₁ hl₂ hL (fun z ↦ (z, (x, z) :: E))
            (fun p ↦ (simulateQ (progE (V ++ W)) (k p.1)).run p.2)
            (fun p ↦ (simulateQ (privE2 Vf V W) (k p.1)).run p.2) ((Q - 1 : ℕ) * δ V Lmax)
            fun z hz ↦ (ih z (Q - 1) (hQ' z) _ (hnc z hz) (hlen' z)).1).mono (le_of_eq ?_)
          rw [hVl]; exact (err_step hQ1 V Lmax).1
        · refine (close_fresh' (Vout := V.map Prod.snd) hsub hex hl₁ hl₂ hL (fun z ↦ (z, (x, z) :: E))
            (fun p ↦ (simulateQ (progE (V ++ W)) (k p.1)).run p.2)
            (fun p ↦ (simulateQ (privE2 Vf V W) (k p.1)).run p.2) (2 * (Q - 1 : ℕ) * δ V Lmax)
            fun z hz ↦ (ih z (Q - 1) (hQ' z) _ (hnc z hz) (hlen' z)).2).mono (le_of_eq ?_)
          rw [hVl]; exact (err_step hQ1 V Lmax).2
      · obtain ⟨e₁, e₂⟩ := fwd_some2 hA hfx
        rw [e₁, e₂, pure_bind, pure_bind]
        have h := ih y (Q - 1) (hQ' y) E hA (by omega)
        refine ⟨h.1.mono ?_, h.2.mono ?_⟩
        · gcongr; omega
        · gcongr; omega
    · have hQ1 : 1 ≤ Q := by simpa [permutationCallCost] using hQ.1
      have hQ' : ∀ u, QueryCostAtMost (k u) permutationCallCost (Q - 1) := fun u ↦ by
        simpa [permutationCallCost] using hQ.2 u
      rcases hfy : inverseLookup (E ++ (V ++ W)) y with _ | x
      · have h3 := hA.2.1 y
        rw [hfy] at h3
        have hV : inverseLookup V y = none := by
          cases h : inverseLookup V y with
          | none => rfl
          | some w => rw [h, Option.some_or] at h3; cases h3
        have hEW : inverseLookup (E ++ W) y = none := by
          rw [hV, Option.none_or] at h3; exact h3.symm
        have e₁ : (progE (V ++ W) (.inr (.inverse y))).run E =
            (fun z ↦ (z, (z, y) :: E)) <$> uniformAvoiding ((E ++ (V ++ W)).map Prod.fst) :=
          permWith_inv_none hfy
        have e₂ : (privE2 Vf V W (.inr (.inverse y))).run E =
            (fun z ↦ (z, (z, y) :: E)) <$> uniformAvoiding ((E ++ W).map Prod.fst) := by
          simp only [privE2, hV]
          exact permWith_inv_none hEW
        rw [e₁, e₂]
        have hsub : ∀ z ∈ (E ++ W).map Prod.fst, z ∈ (E ++ (V ++ W)).map Prod.fst := by
          intro z hz
          simp only [List.map_append, List.mem_append] at hz ⊢
          rcases hz with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        have hex : ∀ z ∈ (E ++ (V ++ W)).map Prod.fst, z ∉ (E ++ W).map Prod.fst → z ∈ V.map Prod.fst := by
          intro z hz hz'
          simp only [List.map_append, List.mem_append, not_or] at hz hz' ⊢
          rcases hz with h | h | h
          · exact absurd h hz'.1
          · exact h
          · exact absurd h hz'.2
        have hl₁ : ((E ++ (V ++ W)).map Prod.fst).length ≤ Lmax := by
          simp only [List.length_map, List.length_append]; omega
        have hl₂ : ((E ++ W).map Prod.fst).length ≤ Lmax := by
          simp only [List.length_map, List.length_append]; omega
        have hnc : ∀ z, z ∉ (E ++ (V ++ W)).map Prod.fst → Agree V Vf W ((z, y) :: E) :=
          fun z hz ↦ agree_inv hA hfy hz
        have hlen' : ∀ z, ((z, y) :: E).length + V.length + W.length + (Q - 1) ≤ Lmax := by
          intro z; simp only [List.length_cons]; omega
        have hVl : (V.map Prod.fst).length = V.length := List.length_map _
        constructor
        · refine (close_fresh (Vout := V.map Prod.fst) hsub hex hl₁ hl₂ hL (fun z ↦ (z, (z, y) :: E))
            (fun p ↦ (simulateQ (progE (V ++ W)) (k p.1)).run p.2)
            (fun p ↦ (simulateQ (privE2 Vf V W) (k p.1)).run p.2) ((Q - 1 : ℕ) * δ V Lmax)
            fun z hz ↦ (ih z (Q - 1) (hQ' z) _ (hnc z hz) (hlen' z)).1).mono (le_of_eq ?_)
          rw [hVl]; exact (err_step hQ1 V Lmax).1
        · refine (close_fresh' (Vout := V.map Prod.fst) hsub hex hl₁ hl₂ hL (fun z ↦ (z, (z, y) :: E))
            (fun p ↦ (simulateQ (progE (V ++ W)) (k p.1)).run p.2)
            (fun p ↦ (simulateQ (privE2 Vf V W) (k p.1)).run p.2) (2 * (Q - 1 : ℕ) * δ V Lmax)
            fun z hz ↦ (ih z (Q - 1) (hQ' z) _ (hnc z hz) (hlen' z)).2).mono (le_of_eq ?_)
          rw [hVl]; exact (err_step hQ1 V Lmax).2
      · obtain ⟨e₁, e₂⟩ := inv_some2 hA hfy
        rw [e₁, e₂, pure_bind, pure_bind]
        have h := ih x (Q - 1) (hQ' x) E hA (by omega)
        refine ⟨h.1.mono ?_, h.2.mono ?_⟩
        · gcongr; omega
        · gcongr; omega

/-- **Programming `V` in front of `W` is within `Q δ` of the private lookup `emulate2 Vf V`**, while the lookups
agree. -/
theorem close_prog_emulate2 (V Vf W : PE) {Lmax : ℕ} (hL : Lmax < Fintype.card KeccakState) {α : Type}
    (oa : OracleComp RandomPermutationOracles α) {Q : ℕ} (hQ : QueryCostAtMost oa permutationCallCost Q)
    (E : PE) (hA : Agree V Vf W E) (hlen : E.length + V.length + W.length + Q ≤ Lmax) :
    CloseF ((fun z ↦ (z.1, z.2.1)) <$> (simulateQ progImpl oa).run (E, V ++ W))
      ((fun z ↦ (z.1, z.2.1)) <$> (simulateQ progImpl (simulateQ (emulate2 Vf V) oa)).run (E, W))
      (Q * δ V Lmax) := by
  rw [run_progImpl, run_emulate2, Functor.map_map, Functor.map_map]
  simpa using (close_both2 V Vf W hL oa Q hQ E hA hlen).1

/-- **The private lookup `emulate2 Vf V` is within `2 Q δ` of programming `V` in front of `W`.** -/
theorem close_emulate_prog2 (V Vf W : PE) {Lmax : ℕ} (hL : Lmax < Fintype.card KeccakState) {α : Type}
    (oa : OracleComp RandomPermutationOracles α) {Q : ℕ} (hQ : QueryCostAtMost oa permutationCallCost Q)
    (E : PE) (hA : Agree V Vf W E) (hlen : E.length + V.length + W.length + Q ≤ Lmax) :
    CloseF ((fun z ↦ (z.1, z.2.1)) <$> (simulateQ progImpl (simulateQ (emulate2 Vf V) oa)).run (E, W))
      ((fun z ↦ (z.1, z.2.1)) <$> (simulateQ progImpl oa).run (E, V ++ W)) (2 * Q * δ V Lmax) := by
  rw [run_emulate2, run_progImpl, Functor.map_map, Functor.map_map]
  simpa using (close_both2 V Vf W hL oa Q hQ E hA hlen).2

end

end V5zCore.PlainZkTable.Emulate

/-- info: 'V5zCore.PlainZkTable.Emulate.close_prog_emulate2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.Emulate.close_prog_emulate2

/-- info: 'V5zCore.PlainZkTable.Emulate.close_emulate_prog2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.Emulate.close_emulate_prog2
