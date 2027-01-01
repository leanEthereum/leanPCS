module

public import LeanPcs.Common.TwoHash.Indiff.Games
public import LeanPcs.Common.TwoHash.Indiff.PermFlag

@[expose] public section

/-! # Indifferentiability: a random permutation is a random function, up to collisions

The real world over the lazily sampled random permutation (`realGame`) and over the lazily
sampled random function (`funImpl`) differ only when a fresh answer of the random function hits
an answer already given, in the same direction: probability at most `q² / |S|` for `q`
permutation calls in all, counting the sponge's (`realGame_funGame_le`).

The proof first unfolds the hash queries into the sponge's permutation queries (`toPerm`), so
that each step makes at most one fresh draw; then compares the two lazy samplers with a
collision flag (`Indiff.PermFlag`): a fresh draw of the random function that falls on a used
point raises the flag, and the random permutation redraws there (`permFlag`, `funFlag`). Until
the flag rises the two agree; a fresh permutation answer drawn by rejection is uniform over the
unused points (`uniformAvoiding_rejection`).
-/

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace LeanPcs.Common.TwoHash

section Setting

variable {Dg E C Msg : Type} [XorOp Dg] [XorOp E]

section

variable (P : Padding Msg (Dg × E)) (iv : SpState Dg E C)

/-- The distinguisher's queries in the permutation model: a hash query becomes the sponge's. -/
noncomputable def toPerm : QueryImpl (dSpec Msg Dg (SpState Dg E C))
    (OracleComp (unifSpec + permutationOracleSpec (SpState Dg E C)))
  | .inl n => liftM ((unifSpec + permutationOracleSpec (SpState Dg E C)).query (.inl n))
  | .inr (.inl m) => (spongeWith P iv (fun x ↦
      liftM ((unifSpec + permutationOracleSpec (SpState Dg E C)).query (.inr (.forward x)))) m :
      OracleComp (unifSpec + permutationOracleSpec (SpState Dg E C)) (List Dg))
  | .inr (.inr q) => liftM ((unifSpec + permutationOracleSpec (SpState Dg E C)).query (.inr q))

theorem simulateQ_absorbStates {σ : Type}
    (impl : QueryImpl (unifSpec + permutationOracleSpec (SpState Dg E C)) (StateT σ ProbComp))
    (s : SpState Dg E C) (bs : List (Dg × E)) :
    simulateQ impl (absorbStates (fun x ↦
      liftM ((unifSpec + permutationOracleSpec (SpState Dg E C)).query (.inr (.forward x)))) s bs) =
      absorbStates (fun x ↦ impl (.inr (.forward x))) s bs := by
  induction bs generalizing s with
  | nil => simp [absorbStates]
  | cons B bs ih =>
    simp only [absorbStates, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, simulateQ_pure, ih]

theorem isWeightBound_absorbStates (s : SpState Dg E C) (bs : List (Dg × E)) :
    QueryCostAtMost (absorbStates (fun x ↦
      (liftM ((unifSpec + permutationOracleSpec (SpState Dg E C)).query (.inr (.forward x))) :
        OracleComp (unifSpec + permutationOracleSpec (SpState Dg E C)) _)) s bs)
      permWeight bs.length := by
  induction bs generalizing s with
  | nil => trivial
  | cons B bs ih =>
    rw [absorbStates, List.length_cons, add_comm]
    exact QueryCostAtMost.bind (isWeightBound_query permWeight _) fun y ↦
      (QueryCostAtMost.bind (ih y) fun _ ↦ isWeightBound_pure _ permWeight 0)

/-- **The unfolded distinguisher makes at most `q` permutation queries.** -/
theorem isWeightBound_toPerm {α : Type} (D : OracleComp (dSpec Msg Dg (SpState Dg E C)) α)
    (q : ℕ) (hD : QueryCostAtMost D (queryCost (Dg := Dg) P) q) :
    QueryCostAtMost (simulateQ (toPerm P iv) D) permWeight q := by
  induction D using OracleComp.inductionOn generalizing q with
  | pure a => trivial
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at hD
    obtain ⟨ht, hk⟩ := hD
    rw [simulateQ_query_bind]
    have h1 : QueryCostAtMost (toPerm P iv t) permWeight (queryCost P t) := by
      rcases t with n | m | q'
      · exact isWeightBound_query permWeight (.inl n)
      · simp only [toPerm, spongeWith, queryCost]
        rw [QueryCostAtMost, isQueryBound_map_iff]
        exact isWeightBound_absorbStates iv (P.pad m)
      · exact isWeightBound_query permWeight (.inr q')
    have := h1.bind fun u ↦ ih u (q - queryCost P t) (hk u)
    rwa [Nat.add_sub_cancel' ht] at this

variable [DecidableEq Dg] [DecidableEq E] [DecidableEq C]
  [SampleableType Dg] [SampleableType E] [SampleableType C]

variable [Fintype Dg] [Fintype E] [Fintype C] in
/-- **The real world unfolds into the permutation model.** -/
theorem realGame_eq_toPerm {α : Type} (D : OracleComp (dSpec Msg Dg (SpState Dg E C)) α) :
    realGame P iv D = (simulateQ (permExt lazyRandomPermutation) (simulateQ (toPerm P iv) D)).run' [] := by
  rw [realGame, ← QueryImpl.simulateQ_compose]
  congr 2
  funext t
  rcases t with n | m | q
  · simp [toPerm, permExt, realImpl]
  · simp [toPerm, realImpl, spongeWith, simulateQ_absorbStates, permExt]
  · simp [toPerm, permExt, realImpl]

variable [P.Lawful]

/-- **The real world over random functions unfolds into the permutation model.** -/
theorem funGame_eq_toPerm {α : Type} (D : OracleComp (dSpec Msg Dg (SpState Dg E C)) α) :
    (simulateQ (funImpl P iv) D).run' [] =
      (simulateQ (permExt lazyFun) (simulateQ (toPerm P iv) D)).run' [] := by
  rw [← QueryImpl.simulateQ_compose]
  congr 2
  funext t
  rcases t with n | m | q
  · simp [toPerm, permExt, funImpl]
  · simp [toPerm, funImpl, spongeWith, simulateQ_absorbStates, permExt]
  · simp [toPerm, permExt, funImpl]

end

/-- For a distinguisher making at most `q` permutation calls in all (counting the sponge's), the
real world over the random permutation and over the random function give every event
probabilities within `q² / |S|`. -/
theorem realGame_funGame_le [XorCancel Dg] [XorCancel E]
    [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
    [Fintype Dg] [Fintype E] [Fintype C]
    [SampleableType Dg] [SampleableType E] [SampleableType C]
    (P : Padding Msg (Dg × E)) [P.Lawful] (iv : SpState Dg E C)
    {α : Type} (D : OracleComp (dSpec Msg Dg (SpState Dg E C)) α)
    (q : ℕ) (hD : QueryCostAtMost D (queryCost (Dg := Dg) P) q) (p : α → Prop) :
    Pr{let a ← realGame P iv D}[p a] ≤ Pr{let a ← (simulateQ (funImpl P iv) D).run' []}[p a] +
        q * (q / (Fintype.card (SpState Dg E C) : ℝ≥0∞)) ∧
      Pr{let a ← (simulateQ (funImpl P iv) D).run' []}[p a] ≤ Pr{let a ← realGame P iv D}[p a] +
        q * (q / (Fintype.card (SpState Dg E C) : ℝ≥0∞)) := by
  have hD' := isWeightBound_toPerm P iv D q hD
  rw [realGame_eq_toPerm, funGame_eq_toPerm]
  set D' := simulateQ (toPerm P iv) D
  have hcoin : ∀ (σ : Type) (n : ℕ) (s : σ),
      ((liftM (unifSpec.query n : ProbComp (Fin (n + 1))) : StateT σ ProbComp _)).run s =
        (fun u ↦ (u, s)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) := by
    intro σ n s; simp [map_eq_bind_pure_comp]
  have hperm : (simulateQ (permExt lazyRandomPermutation) D').run' [] =ᵈ
      (simulateQ (permExt permFlag) D').run' (([] : PermutationEdges (SpState Dg E C)), false) :=
    (run'_simulateQ_evalDistEq_of_inv (permExt permFlag) (permExt lazyRandomPermutation) (fun _ ↦ True)
      Prod.fst (fun _ _ _ _ _ ↦ trivial) (fun t s _ ↦ by
        rcases t with n | q'
        · simp [permExt, hcoin, Functor.map_map]
        · exact permFlag_proj q' s) D' (([] : PermutationEdges (SpState Dg E C)), false) trivial).symm
  have hfun : (simulateQ (permExt lazyFun) D').run' [] =
      (simulateQ (permExt funFlag) D').run' (([] : PermutationEdges (SpState Dg E C)), false) :=
    (OracleComp.run'_simulateQ_eq_of_query_map_eq (permExt funFlag) (permExt lazyFun)
      Prod.fst (fun t s ↦ by
        rcases t with n | q'
        · simp [permExt, hcoin, Functor.map_map]
        · exact funFlag_proj q' s) D' (([] : PermutationEdges (SpState Dg E C)), false)).symm
  have hagree : ∀ t (s : PermutationEdges (SpState Dg E C) × Bool), ¬ s.2 = true →
      ∀ r : _ → Prop, Pr{let z ← (permExt permFlag t).run s}[r z ∧ ¬ z.2.2 = true] =
        Pr{let z ← (permExt funFlag t).run s}[r z ∧ ¬ z.2.2 = true] := by
    intro t s _ r
    rcases t with n | q'
    · rfl
    · exact permFlag_funFlag_agree q' s r
  have hmono₁ := flag_mono (S := SpState Dg E C) permFlag (Or.inl rfl)
  have hmono₂ := flag_mono (S := SpState Dg E C) funFlag (Or.inr rfl)
  rw [hperm.prEvent_eq, hfun, StateT.run'_eq, StateT.run'_eq, prEvent_map, prEvent_map]
  constructor
  · refine (prEvent_run_le_add_bad (permExt permFlag) (permExt funFlag) (fun s ↦ s.2 = true)
      hagree hmono₁ hmono₂ D' _ p).trans ?_
    gcongr
    exact prEvent_flag_le funFlag (Or.inr rfl) D' q hD'
  · refine (prEvent_run_le_add_bad (permExt funFlag) (permExt permFlag) (fun s ↦ s.2 = true)
      (fun t s hs r ↦ (hagree t s hs r).symm) hmono₂ hmono₁ D' _ p).trans ?_
    gcongr
    exact prEvent_flag_le permFlag (Or.inl rfl) D' q hD'

end Setting

end LeanPcs.Common.TwoHash
