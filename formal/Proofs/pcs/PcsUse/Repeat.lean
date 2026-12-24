-- New here: leanPCS's extractor reads a log up to its coins and its repeated calls.
module

public import PcsUse.Prefix

/-!
# A log's coins and repeated calls

leanPCS's extractor reads a log through its permutation queries (`LeanPcs.commitQueries`: coins left out), replayed
by the indifferentiability simulator's bookkeeping (`Common.replay`), whose step ignores a call already answered
(`Common.replayStep`). So calls that repeat earlier ones, inserted anywhere after them, change nothing:

* `Common.replay_insert`: a replay is unchanged by entries whose queries an earlier part already holds;
* **`pcsExtractor_insert`**: leanPCS's extractor reads `L₁ ++ D ++ L₂` as `L₁ ++ L₂` when every call of `D` is one
  of `L₁`'s (its answer aside), and `D`'s coins are anything.
-/

@[expose] public section

namespace Common

variable {Dg E C : Type} [XorOp Dg] [XorOp E] [DecidableEq Dg] [DecidableEq E] [DecidableEq C]

theorem forwardLookup_isSome_cons {S : Type} [DecidableEq S] {L : PermutationEdges S} {x : S} (e : S × S)
    (h : (forwardLookup L x).isSome) : (forwardLookup (e :: L) x).isSome := by
  obtain ⟨a, b⟩ := e
  simp only [forwardLookup]
  split_ifs
  · rfl
  · exact h

theorem inverseLookup_isSome_cons {S : Type} [DecidableEq S] {L : PermutationEdges S} {y : S} (e : S × S)
    (h : (inverseLookup L y).isSome) : (inverseLookup (e :: L) y).isSome := by
  obtain ⟨a, b⟩ := e
  simp only [inverseLookup]
  split_ifs
  · rfl
  · exact h

/-- **A query already answered** in the simulator's bookkeeping: `π x` with an edge from `x`, `π⁻¹ y` with an edge
to `y`. -/
def Answered (σ : SimState Dg E C) : PermutationQuery (SpState Dg E C) → Prop
  | .forward x => (forwardLookup σ.edges x).isSome
  | .inverse y => (inverseLookup σ.edges y).isSome

/-- A step of the bookkeeping at an answered query changes nothing. -/
theorem replayStep_of_answered {σ : SimState Dg E C} {e : PermutationQuery (SpState Dg E C) × SpState Dg E C}
    (h : Answered σ e.1) : replayStep σ e = σ := by
  obtain ⟨q, a⟩ := e
  cases q with
  | forward x =>
    simp only [Answered, Option.isSome_iff_exists] at h
    obtain ⟨y, hy⟩ := h
    simp [replayStep, hy]
  | inverse y =>
    simp only [Answered, Option.isSome_iff_exists] at h
    obtain ⟨x, hx⟩ := h
    simp [replayStep, hx]

/-- A step of the bookkeeping keeps every query answered. -/
theorem answered_replayStep {σ : SimState Dg E C} {q : PermutationQuery (SpState Dg E C)} (h : Answered σ q)
    (e : PermutationQuery (SpState Dg E C) × SpState Dg E C) : Answered (replayStep σ e) q := by
  obtain ⟨q', a⟩ := e
  cases q' with
  | forward x =>
    simp only [replayStep]
    split
    · exact h
    · split <;> cases q <;> simp only [Answered] at h ⊢ <;>
        first | exact forwardLookup_isSome_cons _ h | exact inverseLookup_isSome_cons _ h
  | inverse y =>
    simp only [replayStep]
    split
    · exact h
    · cases q <;> simp only [Answered] at h ⊢ <;>
        first | exact forwardLookup_isSome_cons _ h | exact inverseLookup_isSome_cons _ h

/-- A step of the bookkeeping answers its query. -/
theorem answered_replayStep_self (σ : SimState Dg E C) (e : PermutationQuery (SpState Dg E C) × SpState Dg E C) :
    Answered (replayStep σ e) e.1 := by
  obtain ⟨q, a⟩ := e
  cases q with
  | forward x =>
    simp only [replayStep]
    split
    · rename_i y hy
      simp [Answered, hy]
    · split <;> simp [Answered, forwardLookup]
  | inverse y =>
    simp only [replayStep]
    split
    · rename_i x hx
      simp [Answered, hx]
    · simp [Answered, inverseLookup]

/-- After a part of a transcript, every query of the part is answered. -/
theorem answered_foldl (σ : SimState Dg E C) :
    ∀ (T : List (PermutationQuery (SpState Dg E C) × SpState Dg E C)),
      ∀ e ∈ T, Answered (T.foldl replayStep σ) e.1
  | [], _, h => by cases h
  | e' :: T, e, h => by
    rw [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · have : ∀ (T : List (PermutationQuery (SpState Dg E C) × SpState Dg E C)) (τ : SimState Dg E C),
          Answered τ e.1 → Answered (T.foldl replayStep τ) e.1 := by
        intro T
        induction T with
        | nil => exact fun _ h ↦ h
        | cons e'' T ih => exact fun τ h ↦ ih _ (answered_replayStep h e'')
      exact this T _ (answered_replayStep_self σ e)
    · exact answered_foldl _ T e h

/-- Entries at answered queries leave the bookkeeping as it is. -/
theorem foldl_of_answered (σ : SimState Dg E C) :
    ∀ (D : List (PermutationQuery (SpState Dg E C) × SpState Dg E C)), (∀ e ∈ D, Answered σ e.1) →
      D.foldl replayStep σ = σ
  | [], _ => rfl
  | e :: D, h => by
    rw [List.foldl_cons, replayStep_of_answered (h e List.mem_cons_self)]
    exact foldl_of_answered σ D fun e' he' ↦ h e' (List.mem_cons_of_mem _ he')

/-- **A replay is unchanged by repeated queries**: entries whose queries an earlier part holds, inserted after it. -/
theorem replay_insert (iv : SpState Dg E C) (T₁ D T₂ : List (PermutationQuery (SpState Dg E C) × SpState Dg E C))
    (h : ∀ e ∈ D, ∃ e' ∈ T₁, e'.1 = e.1) : replay iv (T₁ ++ D ++ T₂) = replay iv (T₁ ++ T₂) := by
  unfold replay
  rw [List.foldl_append, List.foldl_append, List.foldl_append,
    foldl_of_answered ((T₁.foldl replayStep (SimState.init iv))) D]
  intro e he
  obtain ⟨e', he', hq⟩ := h e he
  rw [← hq]
  exact answered_foldl _ T₁ e' he'

end Common

namespace PcsUse

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanPcs

/-- **leanPCS's hash evaluations are unchanged by repeated calls**: calls of `D` that `L₁` holds, after it. -/
theorem commitEvals_insert {L₁ D L₂ : Rpm.Log}
    (h : ∀ e ∈ commitQueries D, ∃ e' ∈ commitQueries L₁, e'.1 = e.1) :
    commitEvals (L₁ ++ D ++ L₂) = commitEvals (L₁ ++ L₂) := by
  unfold commitEvals pcsEvaluations LeanVM.RpmVcv.SpongeKit.evaluations Common.pathsOf
  rw [commitQueries_append, commitQueries_append, commitQueries_append, List.map_append, List.map_append,
    List.map_append, Common.replay_insert]
  intro e he
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
  obtain ⟨e', he', hq⟩ := h e₀ he₀
  exact ⟨_, List.mem_map_of_mem he', by simp [LeanVM.RpmVcv.SpongeKit.entryTo, hq]⟩

/-- **leanPCS's extractor is unchanged by repeated calls** and by coins: it reads `L₁ ++ D ++ L₂` as `L₁ ++ L₂`
when every call of `D` is one of `L₁`'s. -/
theorem pcsExtractor_insert (shape : LeanPcs.Shape) (c : LeanPcs.Commitment) {L₁ D L₂ : Rpm.Log}
    (h : ∀ e ∈ commitQueries D, ∃ e' ∈ commitQueries L₁, e'.1 = e.1) :
    pcsExtractor shape c (L₁ ++ D ++ L₂) = pcsExtractor shape c (L₁ ++ L₂) := by
  unfold pcsExtractor
  rw [commitEvals_insert h]

end PcsUse

/-- info: 'Common.replay_insert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Common.replay_insert

/-- info: 'PcsUse.pcsExtractor_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsUse.pcsExtractor_insert

end
