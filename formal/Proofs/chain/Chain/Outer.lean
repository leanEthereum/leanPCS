module

public import Chain.Reduce
import Chain.ClaimHashes
import PcsUse.Frame

/-!
# The chain's outer reduction

At a fixed permutation, an accepted frame whose π1 check by the recorded reading fails is π2 failing or an `h40`
collision of the game (`break_cases`). Otherwise π2's part gives π1's three claims as the frame's first three, each
opening is accepted, and π1's check passes. `outerReduction_of` gives `Security.Pi1.OuterReduction` from
`OuterSound`.
-/

@[expose] public section

namespace Chain

open OracleComp Spec LeanVM.Protocol.KeccakHash
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Parameters (keccakRC keccakRho keccakPi)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Security Security.Pi1 Chain.Couple
open Pi2.Sound (Reads TraceOutcome blockOk)

variable (σ : Equiv.Perm KeccakState)

/-- An accepted traced check read a reduction, a statement and the block's verdicts. -/
theorem accepted_facts {inst : Spec.Pi2.Instance} {a : Frame.Attempt} (h : verdict inst a (acceptsAt σ inst a) = true) :
    ∃ input statement reduced, Spec.Frame.piopInput a.data = some input ∧ Spec.Frame.statement a.data = some statement ∧
      reduceAt σ inst input = some reduced ∧ Recursion.statementOf inst reduced = statement ∧
      blockOk statement a.openings (a.openings.map (verifyAt σ)) = true := by
  unfold acceptsAt at h
  rcases h1 : Spec.Frame.piopInput a.data with _ | input
  · simp only [h1, verdict, Bool.false_eq_true] at h
  rcases h2 : Spec.Frame.statement a.data with _ | statement
  · simp only [h1, h2, verdict, Bool.false_eq_true] at h
  rcases h3 : reduceAt σ inst input with _ | reduced
  · simp only [h1, h2, h3, verdict, Bool.false_eq_true] at h
  by_cases hs : Recursion.statementOf inst reduced = statement
  · simp only [h1, h2, h3, hs, ↓reduceIte, verdict, decide_true, Bool.true_and] at h
    exact ⟨input, statement, reduced, rfl, rfl, h3, hs, h⟩
  · simp only [h1, h2, h3, hs, ↓reduceIte, verdict, Bool.false_eq_true] at h

/-- π1's attempt from the frame's first three openings. -/
theorem pi1Attempt_of {i : Input} {stream : Bytes} {openings : List Opening} (h : (openings.take 3).length = 3) :
    ∃ m, pi1Attempt i stream openings = some m ∧ m.input = i ∧ m.stream = stream ∧
      m.openings.toList = openings.take 3 := by
  unfold pi1Attempt
  simp only [h, ↓reduceDIte]
  exact ⟨_, rfl, rfl, rfl, by simp⟩

variable (d : Deployment) (fold : Spec.Pi2.Fold) (pcs : Security.LeanPcs.CommitmentExtractor)

/-- At a fixed permutation, a frame accepted while π1's check fails is π2 failing or a collision. -/
theorem break_cases (x : Pre) (h : (gameAt σ d fold pcs x).frame = true ∧
      (gameAt σ d fold pcs x).pi1 = false) :
    Pi2Fails d fold pcs (traceAt σ d fold x) ∨ Collision (gameAt σ d fold pcs x) := by
  obtain ⟨hframe, hmid⟩ := h
  rcases x with _ | ⟨s, a, calls⟩
  · simp [gameAt] at hframe
  rcases hi : inputOf d a.data with _ | i
  · simp [gameAt, hi, frameAt] at hframe
  have hv : verdict (d.instanceAt fold s) a (acceptsAt σ (d.instanceAt fold s) a) = true := by
    simp only [gameAt, hi] at hframe
    split at hframe <;> simpa [frameAt, hi] using hframe
  obtain ⟨input, statement, reduced, h1, h2, h3, hs, hbl⟩ := accepted_facts σ hv
  unfold blockOk at hbl
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, and_assoc] at hbl
  obtain ⟨-, -, hwf, hver, hst⟩ := hbl
  have hcol : (gameAt σ d fold pcs (some (s, a, calls))).collisions =
      Recursion.h40Inputs (d.instanceAt fold s) reduced (a.openings.map Prod.fst)
        ((((extractStream d fold s pcs a.data (s.log ++ calls)).bind fun stream ↦
          Id.run (d.claimsWith .recorded Spec.keccakPerm s.fixed i stream)).map Vector.toList).getD []) := by
    simp only [gameAt, hi, h1, h3]
    split <;> rfl
  unfold Collision
  rw [hcol]
  set D := a.openings.map Prod.fst with hD
  set own := (d.instanceAt fold s).claims reduced
  -- The statements' `h40` inputs.
  by_cases hin : Spec.Frame.statementInput (D.map Spec.Frame.claimHash) =
      Spec.Frame.statementInput (reduced.hashes ++ own.map Spec.Frame.claimHash)
  swap
  · exact Or.inr (h40Inputs_statement (hst.trans hs.symm) hin)
  have hflat := List.append_inj_left' hin rfl
  rw [List.flatten_append] at hflat
  obtain ⟨hdrop, htake⟩ := split_hashes hflat
  -- π2's own claims.
  by_cases hown : D.drop (D.length - own.length) = own
  swap
  · exact Or.inr (h40Inputs_of_map_eq hdrop hown fun p hp ↦ List.mem_append_right _ hp)
  have hR : (traceAt σ d fold (some (s, a, calls))).reduced = some reduced := by
    simp [traceAt, TraceOutcome.reduced, acceptsAt, h1, h2, h3, hs]
  have hacc : accepted d fold (traceAt σ d fold (some (s, a, calls))) = true := by
    simp only [accepted, traceAt, hi, Option.isSome_some, Bool.true_and]
    exact hv
  by_cases hgood : Pi2Good d fold pcs (traceAt σ d fold (some (s, a, calls)))
  swap
  · exact Or.inl ⟨hacc, ⟨s, reduced, rfl, hR, hown⟩, hgood⟩
  obtain ⟨s', reduced', i', stream', C, hs', hR', hi', hstream', hC, hhash⟩ := hgood
  cases hs'
  rw [hR] at hR'
  cases hR'
  simp only [traceAt, hi, Option.some.injEq] at hi'
  subst hi'
  have hsome : extractStream d fold s pcs a.data (s.log ++ calls) = some stream' := hstream'
  rw [hsome, Option.bind_some, hC]
  simp only [Option.map_some, Option.getD_some]
  -- π1's claims, as π2's part gives them.
  rw [hhash] at htake
  have htake' := PcsUse.flatten_inj (n := 40) (by decide) claimHash_length_mem claimHash_length_mem htake
  have hk : D.length - own.length = 3 := by
    have := congrArg List.length htake'
    simp only [List.length_map, List.length_take, Vector.length_toList] at this
    have := congrArg List.length hdrop
    simp only [List.length_map, List.length_drop] at this
    omega
  have hhl : reduced.hashes.length = 3 := by rw [hhash, List.length_map, Vector.length_toList]
  by_cases htk : D.take (D.length - own.length) = C.toList
  swap
  · refine Or.inr (h40Inputs_of_map_eq htake' htk fun p hp ↦ List.mem_append_left _ ?_)
    have hC3 : C.toList.take 3 = C.toList := List.take_of_length_le (by simp)
    rw [hhl, hC3]
    exact hp
  -- π1's check passes.
  exfalso
  rw [hk] at htk
  have hlen : (a.openings.take 3).length = 3 := by
    have := congrArg List.length htk
    simpa [D] using this
  obtain ⟨m, hm, hmi, hms, hmo⟩ := pi1Attempt_of (i := i) (stream := stream') hlen
  have hfst : (a.openings.take 3).map Prod.fst = C.toList := by rw [List.map_take]; exact htk
  have hwfC : C.toList.all Spec.Frame.wellFormed = true :=
    List.all_eq_true.mpr fun c hc ↦ hwf c (List.mem_of_mem_take (htk ▸ hc))
  have hverC : ((a.openings.take 3).map (verifyAt σ)).all id = true :=
    List.all_eq_true.mpr fun b hb ↦ hver b (List.mem_of_mem_take (by rwa [List.map_take] at hb))
  have hcheck : checkedAt σ d.toProtocol s.fixed m = true := by
    simp only [checkedAt, hmi, hms, hC, hmo, hfst, hwfC, hverC, bne_self_eq_false, Bool.not_true, Bool.or_false,
      Bool.not_false, Bool.true_and]
  simp only [gameAt, hi, hsome, hm, hcheck, Bool.true_eq_false] at hmid

/-- The chain's outer reduction follows from π2's soundness on π1. -/
theorem outerReduction_of (hpure : RecordedPure d.toProtocol) (h : OuterSound d fold pcs) :
    OuterReduction d fold pcs := by
  intro a q budget
  dsimp only
  unfold probability
  have key : ∀ σ : Equiv.Perm KeccakState,
      Pr{let o ← atPerm σ (chainGame d fold pcs a)}[o.frame = true ∧ o.pi1 = false] ≤
        Pr{let o ← atPerm σ (experimentT d fold a)}[Pi2Fails d fold pcs o] +
          Pr{let o ← atPerm σ (chainGame d fold pcs a)}[Collision o] := by
    intro σ
    rw [chainGame_eq, experimentT_eq,
      Pr_atPerm_bind σ _ _ _ (atPerm_gameSuffix σ d fold pcs hpure),
      Pr_atPerm_bind σ _ _ _ (atPerm_gameSuffix σ d fold pcs hpure),
      Pr_atPerm_bind σ _ _ _ (atPerm_traceSuffix σ d fold)]
    exact (prEvent_mono _ _ _ fun x hx ↦ break_cases σ d fold pcs x hx).trans (prEvent_or_le _ _ _)
  have hs := h a q budget
  unfold probability at hs
  exact (Pr_le_add2 _ _ _ _ _ _ key).trans (Rat.add_le_add_right.mpr hs)

end Chain

end
