module

public import Recursion.Reduce

/-!
# The recursion's knowledge soundness, from π2's

**`break_cases`**: at a fixed permutation, an accepted frame from which π1's extractor finds no valid execution is
one of: π2 fails (`Pi2.Sound.Pi2Fails`); the collision adversary outputs an `h40` collision (the frame's statement
and the contract's are one, of different `h40` inputs, `h40Inputs`); π2's part holds and π1's recorded graph and its
verifier at Keccak-f[1600] differ (the merge hazard); or π1 is accepted, with Keccak-f[1600] as its Fiat–Shamir, on
the frame's public input, π2's extractor's stream and the frame's first three openings, while π1's extractor finds
no valid execution.

**`knowledgeSoundnessReduction_of`**: π2's soundness (`Pi2.Sound.Pi2Sound`) gives
`Security.Recursion.KnowledgeSoundnessReduction`, for every π1 extractor.
-/

@[expose] public section

namespace Recursion.Reduce

open OracleComp Spec LeanVM.Parameters LeanVM.Semantics
open Security.Recursion Pi2.Sound Recursion.Couple

/-! ## Lists of claims and their hashes -/

theorem length_flatten_claimHash (L : List Bytes) : (L.map Spec.Frame.claimHash).flatten.length = 40 * L.length := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    rw [List.map_cons, List.flatten_cons, List.length_append, ih, PcsUse.length_claimHash, List.length_cons]
    ring

theorem claimHash_length_mem {L : List Bytes} : ∀ h ∈ L.map Spec.Frame.claimHash, h.length = 40 := by
  intro h hh
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp hh
  exact PcsUse.length_claimHash c

/-- **Two claim lists of one list of hashes**: different, a pair at one place differs with one hash. -/
theorem exists_pair_of_map_eq : ∀ {L M : List Bytes}, L.map Spec.Frame.claimHash = M.map Spec.Frame.claimHash →
    L ≠ M → ∃ p ∈ L.zip M, p.1 ≠ p.2 ∧ Spec.Frame.claimHash p.1 = Spec.Frame.claimHash p.2
  | [], [], _, hne => absurd rfl hne
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: L, y :: M, h, hne => by
    simp only [List.map_cons, List.cons.injEq] at h
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨p, hp, h1, h2⟩ := exists_pair_of_map_eq h.2 fun he ↦ hne (by rw [he])
      exact ⟨p, by simp [hp], h1, h2⟩
    · exact ⟨(x, y), by simp, hxy, h.1⟩

/-- **The declared hashes split**: if they spell `X` then `own`'s hashes, the last `|own|` declared claims have
`own`'s hashes and those before spell `X`. -/
theorem split_hashes {D own : List Bytes} {X : Bytes}
    (h : (D.map Spec.Frame.claimHash).flatten = X ++ (own.map Spec.Frame.claimHash).flatten) :
    (D.drop (D.length - own.length)).map Spec.Frame.claimHash = own.map Spec.Frame.claimHash ∧
      ((D.take (D.length - own.length)).map Spec.Frame.claimHash).flatten = X := by
  have hl := congrArg List.length h
  rw [List.length_append, length_flatten_claimHash, length_flatten_claimHash] at hl
  have hge : own.length ≤ D.length := by omega
  rw [← List.take_append_drop (D.length - own.length) D, List.map_append, List.flatten_append] at h
  have hlen : ((D.drop (D.length - own.length)).map Spec.Frame.claimHash).flatten.length =
      (own.map Spec.Frame.claimHash).flatten.length := by
    rw [length_flatten_claimHash, length_flatten_claimHash, List.length_drop]
    congr 1
    omega
  obtain ⟨h1, h2⟩ := List.append_inj' h hlen
  exact ⟨PcsUse.flatten_inj (n := 40) (by decide) claimHash_length_mem claimHash_length_mem h2, h1⟩

/-! ## A frame accepted at a fixed permutation -/

variable (cells : StreamCells) (pcsExtractor : LeanPcs.CommitmentExtractor) (pi1Extractor : Security.Pi1.Extractor)
  (deployment : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program) (σ : Equiv.Perm KeccakState)

/-- **What an accepted traced check read.** -/
theorem accepted_facts {st : Setup} {a : Security.Frame.Attempt}
    (h : verdict deployment st a (acceptsAt deployment σ st a) = true) :
    ∃ input statement reduced, Spec.Frame.piopInput a.data = some input ∧ Spec.Frame.statement a.data = some statement ∧
      reduceAt deployment σ st input = some reduced ∧ statementOf (instanceAt deployment st) reduced = statement ∧
      blockOk statement a.openings (a.openings.map (verifyAt σ)) = true := by
  unfold acceptsAt at h
  rcases h1 : Spec.Frame.piopInput a.data with _ | input
  · simp only [h1, verdict, Bool.false_eq_true] at h
  rcases h2 : Spec.Frame.statement a.data with _ | statement
  · simp only [h1, h2, verdict, Bool.false_eq_true] at h
  rcases h3 : reduceAt deployment σ st input with _ | reduced
  · simp only [h1, h2, h3, verdict, Bool.false_eq_true] at h
  by_cases hs : statementOf (instanceAt deployment st) reduced = statement
  · simp only [h1, h2, h3, hs, ↓reduceIte, verdict, decide_true, Bool.true_and] at h
    exact ⟨input, statement, reduced, rfl, rfl, h3, hs, h⟩
  · simp only [h1, h2, h3, hs, ↓reduceIte, verdict, Bool.false_eq_true] at h

/-- **A break at a fixed permutation is one of four events.** -/
theorem break_cases (x : Pre)
    (hb : BreaksKnowledgeSoundness (extractorOf pi1Extractor pcsExtractor cells) deployment program
      ((mainAt deployment σ x).outcome deployment)) :
    Pi2Fails cells pcsExtractor deployment (mainAt deployment σ x) ∨
      Pi1Breaks pi1Extractor deployment program (pi1At cells pcsExtractor deployment σ x) ∨
      HitsHazard deployment (pi1At cells pcsExtractor deployment σ x) ∨
      ∃ c ∈ collisionAt cells pcsExtractor deployment σ x, H40Collision c := by
  obtain ⟨hacc, hkv⟩ := hb
  rcases x with _ | ⟨st, a, log⟩
  · simp [mainAt, TraceOutcome.outcome, TraceOutcome.accepted] at hacc
  have hacc' : verdict deployment st a (acceptsAt deployment σ st a) = true := hacc
  obtain ⟨input, statement, reduced, h1, h2, h3, hs, hbl⟩ := accepted_facts deployment σ hacc'
  unfold blockOk at hbl
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hbl
  obtain ⟨⟨⟨⟨-, -⟩, hwf⟩, hver⟩, hst⟩ := hbl
  set D := a.openings.map Prod.fst with hD
  set own := (instanceAt deployment st).claims reduced
  have hcoll : collisionAt cells pcsExtractor deployment σ (some (st, a, log)) =
      h40Inputs (instanceAt deployment st) reduced D (pi1ClaimsOf cells pcsExtractor deployment st a log) := by
    simp only [collisionAt, h1, h3]
    rfl
  have hmem_claim : ∀ p ∈ (D.take (D.length - own.length)).zip
        ((pi1ClaimsOf cells pcsExtractor deployment st a log).take reduced.hashes.length) ++
        (D.drop (D.length - own.length)).zip own,
      (Spec.Frame.claimTag, p.1, p.2) ∈ collisionAt cells pcsExtractor deployment σ (some (st, a, log)) := by
    intro p hp
    rw [hcoll]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
  -- The statements' `h40` inputs.
  by_cases hflat : (D.map Spec.Frame.claimHash).flatten = (reduced.hashes ++ own.map Spec.Frame.claimHash).flatten
  swap
  · refine Or.inr (Or.inr (Or.inr ⟨(Spec.Frame.statementTag, (D.map Spec.Frame.claimHash).flatten,
      (reduced.hashes ++ own.map Spec.Frame.claimHash).flatten), ?_, hflat, ?_⟩))
    · rw [hcoll]; exact List.mem_cons_self
    · show Spec.Frame.h40 Spec.Frame.statementTag (D.map Spec.Frame.claimHash).flatten =
        Spec.Frame.h40 Spec.Frame.statementTag (reduced.hashes ++ own.map Spec.Frame.claimHash).flatten
      rw [← Spec.Frame.pcsStatement_eq, hst, ← hs]
      rfl
  rw [List.flatten_append] at hflat
  obtain ⟨hdrop, htake⟩ := split_hashes hflat
  -- π2's own claims.
  by_cases hown : D.drop (D.length - own.length) = own
  swap
  · obtain ⟨p, hp, hne, heq⟩ := exists_pair_of_map_eq hdrop hown
    exact Or.inr (Or.inr (Or.inr ⟨_, hmem_claim p (List.mem_append_right _ hp), hne, heq⟩))
  have hR : (mainAt deployment σ (some (st, a, log))).reduced = some reduced := by
    simp [mainAt, TraceOutcome.reduced, acceptsAt, h1, h2, h3, hs]
  by_cases hgood : Pi2Good cells pcsExtractor deployment (mainAt deployment σ (some (st, a, log)))
  swap
  · exact Or.inl ⟨hacc, ⟨st, reduced, rfl, hR, hown⟩, hgood⟩
  obtain ⟨st', reduced', C, hst', hR', hrun, hC3, hhash⟩ := hgood
  cases hst'
  rw [hR] at hR'
  cases hR'
  -- The merge hazard.
  set att := pi1Attempt cells pcsExtractor deployment st a log
  by_cases hhaz : Id.run (Spec.Pi1.verifyWith Spec.Frame.keccakPermutation deployment.pi1Shape st.pi1 programIv
      att.publicInput att.stream) = some C
  swap
  · refine Or.inr (Or.inr (Or.inl ⟨st, rfl, ?_⟩))
    simp only [mainAt] at hrun
    simp only [att, pi1Attempt] at hhaz
    simp only [mergeHazard, pi1At, pi1Attempt, hrun, Option.isSome_some, Bool.true_and, bne_iff_ne, ne_eq]
    exact fun he ↦ hhaz he.symm
  -- π1's hashed claims.
  have hpi1 : pi1ClaimsOf cells pcsExtractor deployment st a log = C := by
    unfold pi1ClaimsOf
    simp only [att, pi1Attempt] at hhaz
    rw [hhaz]
    rfl
  rw [hhash] at htake
  have htake' := PcsUse.flatten_inj (n := 40) (by decide) claimHash_length_mem claimHash_length_mem htake
  have hk : D.length - own.length = 3 := by
    have := congrArg List.length htake'
    simp only [List.length_map, List.length_take, hC3] at this
    have hge : own.length ≤ D.length := by
      have := congrArg List.length hdrop
      simp only [List.length_map, List.length_drop] at this
      omega
    omega
  have hhl : reduced.hashes.length = 3 := by rw [hhash, List.length_map, hC3]
  by_cases htk : D.take (D.length - own.length) = C
  swap
  · obtain ⟨p, hp, hne, heq⟩ := exists_pair_of_map_eq htake' htk
    refine Or.inr (Or.inr (Or.inr ⟨_, hmem_claim p (List.mem_append_left _ ?_), hne, heq⟩))
    rw [hpi1, hhl, ← hC3, List.take_length]
    exact hp
  -- π1 accepted.
  rw [hk] at htk
  refine Or.inr (Or.inl ⟨?_, hkv⟩)
  show pi1AcceptsAt deployment σ st att = true
  unfold pi1AcceptsAt
  rw [hhaz]
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  refine ⟨⟨?_, fun c hc ↦ ?_⟩, fun b hb ↦ ?_⟩
  · simp only [att, pi1Attempt, List.map_take]
    exact htk
  · rw [← htk] at hc
    exact hwf c (List.mem_of_mem_take hc)
  · simp only [att, pi1Attempt, List.map_take] at hb
    exact hver b (List.mem_of_mem_take hb)

/-! ## The reduction -/

/-- **The recursion's knowledge soundness from π2's**: for every π1 extractor, π2's soundness at the cells `cells` and
leanPCS's extractor gives the explicit reduction. -/
theorem knowledgeSoundnessReduction_of (fold : Spec.Pi2.Fold) (h : Pi2Sound fold cells pcsExtractor) :
    KnowledgeSoundnessReduction fold pi1Extractor pcsExtractor cells := by
  intro deployment hd program adversary Q hQ
  have h2 := h deployment hd program adversary Q hQ
  rw [Pr_experiment]
  have key : ∀ σ : Equiv.Perm KeccakState,
      Pr{let o ← atPerm σ (pre deployment program adversary >>= mainSuffix deployment)}[
          BreaksKnowledgeSoundness (extractorOf pi1Extractor pcsExtractor cells) deployment program
            (o.outcome deployment)] ≤
        Pr{let o ← atPerm σ (pre deployment program adversary >>= mainSuffix deployment)}[
            Pi2Fails cells pcsExtractor deployment o] +
          Pr{let o ← atPerm σ (pre deployment program adversary >>=
            pi1Suffix cells pcsExtractor deployment program)}[Pi1Breaks pi1Extractor deployment program o] +
          Pr{let o ← atPerm σ (pre deployment program adversary >>=
            pi1Suffix cells pcsExtractor deployment program)}[HitsHazard deployment o] +
          Pr{let o ← atPerm σ (pre deployment program adversary >>=
            collisionSuffix cells pcsExtractor deployment)}[∃ c ∈ o, H40Collision c] := by
    intro σ
    rw [Pr_atPerm_bind σ _ _ _ (atPerm_mainSuffix deployment σ),
      Pr_atPerm_bind σ _ _ _ (atPerm_mainSuffix deployment σ),
      Pr_atPerm_bind σ _ _ _ (atPerm_pi1Suffix cells pcsExtractor deployment program σ),
      Pr_atPerm_bind σ _ _ _ (atPerm_pi1Suffix cells pcsExtractor deployment program σ),
      Pr_atPerm_bind σ _ _ _ (atPerm_collisionSuffix cells pcsExtractor deployment σ)]
    have e1 : Pr{let x ← atPerm σ (pre deployment program adversary)}[
          BreaksKnowledgeSoundness (extractorOf pi1Extractor pcsExtractor cells) deployment program
            ((mainAt deployment σ x).outcome deployment)] ≤
        Pr{let x ← atPerm σ (pre deployment program adversary)}[
          Pi2Fails cells pcsExtractor deployment (mainAt deployment σ x) ∨
            (Pi1Breaks pi1Extractor deployment program (pi1At cells pcsExtractor deployment σ x) ∨
              (HitsHazard deployment (pi1At cells pcsExtractor deployment σ x) ∨
                ∃ c ∈ collisionAt cells pcsExtractor deployment σ x, H40Collision c))] :=
      prEvent_mono _ _ _ fun x hb ↦ break_cases cells pcsExtractor pi1Extractor deployment program σ x hb
    have e2 : Pr{let x ← atPerm σ (pre deployment program adversary)}[
          Pi2Fails cells pcsExtractor deployment (mainAt deployment σ x) ∨
            (Pi1Breaks pi1Extractor deployment program (pi1At cells pcsExtractor deployment σ x) ∨
              (HitsHazard deployment (pi1At cells pcsExtractor deployment σ x) ∨
                ∃ c ∈ collisionAt cells pcsExtractor deployment σ x, H40Collision c))] ≤
        Pr{let x ← atPerm σ (pre deployment program adversary)}[
          Pi2Fails cells pcsExtractor deployment (mainAt deployment σ x)] +
        Pr{let x ← atPerm σ (pre deployment program adversary)}[
            Pi1Breaks pi1Extractor deployment program (pi1At cells pcsExtractor deployment σ x) ∨
              (HitsHazard deployment (pi1At cells pcsExtractor deployment σ x) ∨
                ∃ c ∈ collisionAt cells pcsExtractor deployment σ x, H40Collision c)] :=
      prEvent_or_le _ _ _
    have e3 : Pr{let x ← atPerm σ (pre deployment program adversary)}[
            Pi1Breaks pi1Extractor deployment program (pi1At cells pcsExtractor deployment σ x) ∨
              (HitsHazard deployment (pi1At cells pcsExtractor deployment σ x) ∨
                ∃ c ∈ collisionAt cells pcsExtractor deployment σ x, H40Collision c)] ≤
        Pr{let x ← atPerm σ (pre deployment program adversary)}[
          Pi1Breaks pi1Extractor deployment program (pi1At cells pcsExtractor deployment σ x)] +
        Pr{let x ← atPerm σ (pre deployment program adversary)}[
          HitsHazard deployment (pi1At cells pcsExtractor deployment σ x) ∨
            ∃ c ∈ collisionAt cells pcsExtractor deployment σ x, H40Collision c] :=
      prEvent_or_le _ _ _
    have e4 : Pr{let x ← atPerm σ (pre deployment program adversary)}[
          HitsHazard deployment (pi1At cells pcsExtractor deployment σ x) ∨
            ∃ c ∈ collisionAt cells pcsExtractor deployment σ x, H40Collision c] ≤
        Pr{let x ← atPerm σ (pre deployment program adversary)}[
          HitsHazard deployment (pi1At cells pcsExtractor deployment σ x)] +
        Pr{let x ← atPerm σ (pre deployment program adversary)}[
          ∃ c ∈ collisionAt cells pcsExtractor deployment σ x, H40Collision c] :=
      prEvent_or_le _ _ _
    rw [add_assoc, add_assoc]
    exact e1.trans (e2.trans (add_le_add le_rfl (e3.trans (add_le_add le_rfl e4))))
  have hsum := Pr_le_add4 _ _ _ _ _ _ _ _ _ _ key
  rw [← experimentT_eq, ← pi1Experiment_eq, ← collisionExperiment_eq] at hsum
  refine hsum.trans ?_
  gcongr

end Recursion.Reduce

/-- info: 'Recursion.Reduce.break_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Reduce.break_cases

/-- info: 'Recursion.Reduce.knowledgeSoundnessReduction_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Reduce.knowledgeSoundnessReduction_of

end
