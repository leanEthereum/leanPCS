module

public import PcsUse.Multi

/-!
# The proof frame's binding

What a frame proves (`Spec.Frame.blockProvesWith`, `Security.Frame.frameAccepts`): the claims the block
opened have the statement the PIOP contract returned.

* **At Keccak-f[1600]** (`pcs_statement` as π2's circuit and the deployed chain compute it): two lists of claims
  of one `pcs_statement` are equal, or Keccak-256 has a collision (`pcsStatement_inj`, `claimHash_inj`,
  `statementOfHashes_inj`; `keccakCollision_of_statementCollision` for `Security.Frame.StatementCollision`).
* **A frame accepted, its openings extracted** (`frame_extracted`): in a game whose frame is checked by
  `Security.Frame.frameAccepts`, the frame is accepted while some opened claim does not hold of the words
  leanPCS's extractor reads under its commitment from the game's log, with probability at most
  `16 · extractionBound (Q + Qpiop + 16 · verifierCallBound)`: `frameAccepts` is a game with openings
  (`frameAccepts_eq`, `PcsUse.Multi`) of at most `MAX_PCS_CLAIMS_PER_STATEMENT = 16` claims.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace PcsUse

open LeanVM LeanVM.Parameters LeanVM.Semantics Spec
open Security.Frame (recorded)

/-! ## `pcs_statement` at Keccak-f[1600] -/

/-- **A collision of Keccak-256**: two different byte strings of one hash. -/
def KeccakCollision : Prop := ∃ x y : Bytes, x ≠ y ∧ keccak256 x = keccak256 y

theorem length_wordBytes (w : UInt64) : (LeanVM.Protocol.KeccakHash.wordBytes w).length = 8 := by
  simp [LeanVM.Protocol.KeccakHash.wordBytes]

/-- Keccak-256 has 32 bytes. -/
theorem length_keccak256 (x : Bytes) : (keccak256 x).length = 32 := by
  show (LeanVM.Protocol.KeccakHash.digestBytes _).length = 32
  simp [LeanVM.Protocol.KeccakHash.digestBytes, List.length_flatMap, length_wordBytes]

/-- `h40` has 40 bytes. -/
theorem length_h40 (tag x : Bytes) : (Frame.h40 tag x).length = 40 := by
  rw [Frame.h40_eq, List.length_append, length_keccak256, List.length_take, length_keccak256]
  rfl

/-- **`h40` is injective, or Keccak-256 has a collision.** -/
theorem h40_inj {tag x y : Bytes} (h : Frame.h40 tag x = Frame.h40 tag y) : x = y ∨ KeccakCollision := by
  by_cases hxy : x = y
  · exact Or.inl hxy
  refine Or.inr ⟨Frame.tag32 tag ++ x ++ [0], Frame.tag32 tag ++ y ++ [0], fun he ↦ hxy ?_, ?_⟩
  · simpa using he
  · have h' := congrArg (List.take 32) h
    rwa [Frame.h40_eq, Frame.h40_eq, List.take_left' (length_keccak256 _),
      List.take_left' (length_keccak256 _)] at h'

/-- A claim's hash has 40 bytes. -/
theorem length_claimHash (claim : Bytes) : (Frame.claimHash claim).length = 40 := length_h40 _ _

/-- **A claim's hash is injective, or Keccak-256 has a collision.** -/
theorem claimHash_inj {c c' : Bytes} (h : Frame.claimHash c = Frame.claimHash c') :
    c = c' ∨ KeccakCollision :=
  h40_inj h

/-- Lists of byte strings of one length `n > 0` are their concatenations. -/
theorem flatten_inj {n : ℕ} (hn : 0 < n) :
    ∀ {H H' : List Bytes}, (∀ h ∈ H, h.length = n) → (∀ h ∈ H', h.length = n) →
      H.flatten = H'.flatten → H = H'
  | [], [], _, _, _ => rfl
  | [], h :: _, _, hH', he => by
    have := congrArg List.length he
    simp only [List.flatten_nil, List.length_nil, List.flatten_cons, List.length_append,
      hH' h List.mem_cons_self] at this
    omega
  | h :: _, [], hH, _, he => by
    have := congrArg List.length he
    simp only [List.flatten_nil, List.length_nil, List.flatten_cons, List.length_append,
      hH h List.mem_cons_self] at this
    omega
  | h :: H, h' :: H', hH, hH', he => by
    rw [List.flatten_cons, List.flatten_cons] at he
    have hl : h.length = h'.length := by rw [hH h List.mem_cons_self, hH' h' List.mem_cons_self]
    obtain ⟨rfl, he'⟩ := List.append_inj he hl
    rw [flatten_inj hn (fun g hg ↦ hH g (List.mem_cons_of_mem _ hg))
      (fun g hg ↦ hH' g (List.mem_cons_of_mem _ hg)) he']

/-- **The statement of hashes of 40 bytes is injective, or Keccak-256 has a collision.** -/
theorem statementOfHashes_inj {H H' : List Bytes} (hH : ∀ h ∈ H, h.length = 40)
    (hH' : ∀ h ∈ H', h.length = 40)
    (h : Frame.statementOfHashes H = Frame.statementOfHashes H') : H = H' ∨ KeccakCollision :=
  (h40_inj (show Frame.h40 Frame.statementTag H.flatten = Frame.h40 Frame.statementTag H'.flatten
    from h)).imp (flatten_inj (n := 40) (by decide) hH hH') id

/-- Claims of equal hashes are equal, or Keccak-256 has a collision. -/
theorem map_claimHash_inj : ∀ {L L' : List Bytes},
    L.map Frame.claimHash = L'.map Frame.claimHash → L = L' ∨ KeccakCollision
  | [], [], _ => Or.inl rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | c :: L, c' :: L', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases claimHash_inj h.1 with rfl | hc
    · exact (map_claimHash_inj h.2).imp (congrArg _) id
    · exact Or.inr hc

/-- **`pcs_statement` is injective, or Keccak-256 has a collision.** -/
theorem pcsStatement_inj {L L' : List Bytes} (h : Frame.pcsStatement L = Frame.pcsStatement L') :
    L = L' ∨ KeccakCollision := by
  rw [Frame.pcsStatement_eq, Frame.pcsStatement_eq] at h
  rcases h40_inj h with he | hc
  · refine map_claimHash_inj (flatten_inj (n := 40) (by decide) ?_ ?_ he) <;>
      · intro g hg
        obtain ⟨c, -, rfl⟩ := List.mem_map.mp hg
        exact length_claimHash c
  · exact Or.inr hc

/-- **Two claim lists of one `pcs_statement` give a collision of Keccak-256.** -/
theorem keccakCollision_of_statementCollision {L L' : List Bytes}
    (h : Security.Frame.StatementCollision L L') : KeccakCollision :=
  (pcsStatement_inj h.2).resolve_left h.1

/-! ## A frame as a game with openings -/

/-- The frame's check before its openings: the PIOP contract on `claim ‖ transcript`, if the frame
parses. -/
def framePre (piop : Bytes → Rpm.Comp (Option Bytes)) (data : Bytes) : Rpm.Comp (Option Bytes) :=
  match Frame.piopInput data, Frame.statement data with
  | some input, some _ => piop input
  | _, _ => pure none

/-- The block opens the frame's claims if the contract returned the frame's statement. -/
def frameGate (data : Bytes) (returned : Option Bytes) : Bool :=
  match returned, Frame.statement data with
  | some r, some s => decide (r = s)
  | _, _ => false

/-- After the openings, `pcs_statement` of the claims, if the block opened them. -/
def framePost (pcsStatementOf : List Bytes → Rpm.Comp Bytes) (data : Bytes)
    (openings : List (Bytes × Bytes)) (returned : Option Bytes) : Rpm.Comp (Option Bytes) :=
  if frameGate data returned then some <$> pcsStatementOf (openings.map Prod.fst) else pure none

/-- The frame's verdict from the contract's return, the openings' verdicts and `pcs_statement`. -/
def frameVerdict (data : Bytes) (openings : List (Bytes × Bytes)) (returned : Option Bytes)
    (verdicts : List Bool) (computed : Option Bytes) : Bool :=
  match computed, Frame.statement data with
  | some c, some s =>
    frameGate data returned && decide (1 ≤ openings.length) &&
      decide (openings.length ≤ Frame.maxPcsClaimsPerStatement) &&
      (openings.map Prod.fst).all Frame.wellFormed && verdicts.all id && c == s
  | _, _ => false

/-- **`frameAccepts` is a check, the openings verified if the gate opens, then a verdict.** -/
theorem frameAccepts_eq (piop : Bytes → Rpm.Comp (Option Bytes))
    (pcsStatementOf : List Bytes → Rpm.Comp Bytes) (data : Bytes)
    (openings : List (Bytes × Bytes)) :
    Security.Frame.frameAccepts piop pcsStatementOf data openings =
      framePre piop data >>= fun b ↦
        (if frameGate data b then openings.mapM verifyOpening else pure []) >>= fun vs ↦
          frameVerdict data openings b vs <$> framePost pcsStatementOf data openings b := by
  unfold Security.Frame.frameAccepts framePre
  rcases hi : Frame.piopInput data with _ | input <;> rcases hs : Frame.statement data with _ | st
  · rfl
  · rfl
  · rfl
  · dsimp only
    refine bind_congr fun b ↦ ?_
    rcases b with _ | r
    · rfl
    · by_cases hr : r = st
      · subst hr
        simp only [frameGate, framePost, frameVerdict, hs, ite_true, decide_true,
          Spec.Frame.blockProvesWith, Functor.map_map, Bool.true_and, List.length_map]
        rfl
      · simp only [framePost, frameGate, hs, hr, decide_false, Bool.false_eq_true, ite_false]
        rfl

section FrameGame

variable {α : Type} (game : Rpm.Comp α) (piop : α → Bytes → Rpm.Comp (Option Bytes))
  (pcsStatementOf : List Bytes → Rpm.Comp Bytes) (attempt : α → Security.Frame.Attempt)

/-- **A game that submits a frame**: `game`, its calls recorded, then its frame checked
(`Security.Frame.frameAccepts`, the contract `piop` at the game's value). It outputs the game's
value and log, and the verdict. -/
def frameExperiment : Rpm.Comp (α × Rpm.Log × Bool) :=
  recorded game >>= fun p ↦ (fun accepted ↦ (p.1, p.2, accepted)) <$>
    Security.Frame.frameAccepts (piop p.1) pcsStatementOf (attempt p.1).data (attempt p.1).openings

/-- The frame game's check, gate, openings and `pcs_statement`, as a game with openings. -/
def frameOpenings : Rpm.Comp (OpeningOutcome α (Option Bytes) (Option Bytes)) :=
  openingExperiment game (fun a ↦ framePre (piop a) (attempt a).data)
    (fun a b ↦ frameGate (attempt a).data b) (fun a ↦ (attempt a).openings)
    (fun a b _ ↦ framePost pcsStatementOf (attempt a).data (attempt a).openings b)

/-- **The frame game is a game with openings**, read through `frameVerdict`. -/
theorem frameExperiment_eq :
    frameExperiment game piop pcsStatementOf attempt =
      (fun z ↦ (z.value, z.log, frameVerdict (attempt z.value).data (attempt z.value).openings
        z.checked z.verdicts z.rest)) <$> frameOpenings game piop pcsStatementOf attempt := by
  unfold frameExperiment frameOpenings openingExperiment
  simp only [map_bind, map_pure]
  refine bind_congr fun p ↦ ?_
  rw [frameAccepts_eq]
  simp only [map_bind]
  refine bind_congr fun _ ↦ bind_congr fun _ ↦ ?_
  rw [map_eq_bind_pure_comp, bind_map_left]
  rfl

/-- **A frame accepted, its openings extracted.** A game of at most `Q` calls whose contract makes
at most `Qpiop`: the frame is accepted while some opened claim does not hold of the words leanPCS's
extractor reads under its commitment from the game's log, with probability at most
`16 · extractionBound (Q + Qpiop + 16 · verifierCallBound)`. -/
theorem frame_extracted {Q Qpiop : ℕ} (hgame : game.QueryCostAtMost Rpm.permutationCallCost Q)
    (hpiop : ∀ a input, (piop a input).QueryCostAtMost Rpm.permutationCallCost Qpiop) :
    Rpm.Pr (Rpm.run (frameExperiment game piop pcsStatementOf attempt))
        (fun z ↦ z.2.2 = true ∧ ∃ o ∈ (attempt z.1).openings,
          ¬ ClaimExtracted LeanPcs.pcsExtractor z.2.1 o.1) ≤
      Frame.maxPcsClaimsPerStatement * LeanPcs.extractionBound
        (Q + (Qpiop + Frame.maxPcsClaimsPerStatement * LeanPcs.verifierCallBound)) := by
  have hpre : ∀ a, (framePre (piop a) (attempt a).data).QueryCostAtMost Rpm.permutationCallCost
      Qpiop := fun a ↦ by
    unfold framePre
    split
    · exact hpiop _ _
    · exact trivial
  let pre : α → Rpm.Comp (Option Bytes) := fun a ↦ framePre (piop a) (attempt a).data
  let gate : α → Option Bytes → Bool := fun a b ↦ frameGate (attempt a).data b
  let ops : α → List (Bytes × Bytes) := fun a ↦ (attempt a).openings
  let post : α → Option Bytes → List Bool → Rpm.Comp (Option Bytes) :=
    fun a b _ ↦ framePost pcsStatementOf (attempt a).data (attempt a).openings b
  let B : OpeningOutcome α (Option Bytes) (Option Bytes) → Prop :=
    fun z ↦ ∃ i < Frame.maxPcsClaimsPerStatement, BrokenAt ops LeanPcs.pcsExtractor i z
  have hfix := Pr_run_map (fixVerdicts gate ops) (openingExperiment game pre gate ops post) B
  rw [← openingExperiment_fixVerdicts] at hfix
  calc _ = Rpm.Pr (Rpm.run (openingExperiment game pre gate ops post)) (fun z ↦
          frameVerdict (attempt (fixVerdicts gate ops z).value).data
            (attempt (fixVerdicts gate ops z).value).openings (fixVerdicts gate ops z).checked
            (fixVerdicts gate ops z).verdicts (fixVerdicts gate ops z).rest = true ∧
          ∃ o ∈ (attempt (fixVerdicts gate ops z).value).openings,
            ¬ ClaimExtracted LeanPcs.pcsExtractor (fixVerdicts gate ops z).log o.1) := by
        rw [frameExperiment_eq, Pr_run_map, frameOpenings]
        conv_lhs => rw [openingExperiment_fixVerdicts]
        rw [Pr_run_map]
    _ ≤ Rpm.Pr (Rpm.run (openingExperiment game pre gate ops post))
          (fun z ↦ B (fixVerdicts gate ops z)) := Pr_run_mono _ ?_
    _ = Rpm.Pr (Rpm.run (openingExperiment game pre gate ops post)) B := hfix.symm
    _ ≤ _ := openings_extracted_lt game pre gate ops post LeanPcs.pcsExtractor
          LeanPcs.extraction_holds Frame.maxPcsClaimsPerStatement hgame hpre
  rintro z ⟨hacc, o, ho, hno⟩
  simp only [fixVerdicts, frameVerdict] at hacc ho hno ⊢
  split at hacc
  · simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hacc
    obtain ⟨⟨⟨⟨⟨hg, -⟩, hlen⟩, -⟩, hv⟩, -⟩ := hacc
    obtain ⟨i, hoi⟩ := List.mem_iff_getElem?.mp ho
    have hi := (List.getElem?_eq_some_iff.mp hoi).1
    refine ⟨i, lt_of_lt_of_le hi (of_decide_eq_true hlen), o, ?_, hoi, hno⟩
    simp only [gate, hg, ite_true] at hv ⊢
    have hi' : i < (fixLen (ops z.value).length z.verdicts).length := by
      rw [length_fixLen]
      exact hi
    rw [List.getElem?_eq_getElem hi']
    exact congrArg some (hv _ (List.getElem_mem hi'))
  · exact absurd hacc (by simp)

/-- **A frame accepted, its first `k` openings extracted**: as `frame_extracted`, for the openings
of index below `k` (where the frame's claims are known to number `k`, as a PIOP's), at
`k · extractionBound (Q + Qpiop + k · verifierCallBound)`. -/
theorem frame_extracted_lt (k : ℕ) {Q Qpiop : ℕ}
    (hgame : game.QueryCostAtMost Rpm.permutationCallCost Q)
    (hpiop : ∀ a input, (piop a input).QueryCostAtMost Rpm.permutationCallCost Qpiop) :
    Rpm.Pr (Rpm.run (frameExperiment game piop pcsStatementOf attempt))
        (fun z ↦ z.2.2 = true ∧ ∃ i < k, ∃ o, (attempt z.1).openings[i]? = some o ∧
          ¬ ClaimExtracted LeanPcs.pcsExtractor z.2.1 o.1) ≤
      k * LeanPcs.extractionBound (Q + (Qpiop + k * LeanPcs.verifierCallBound)) := by
  have hpre : ∀ a, (framePre (piop a) (attempt a).data).QueryCostAtMost Rpm.permutationCallCost
      Qpiop := fun a ↦ by
    unfold framePre
    split
    · exact hpiop _ _
    · exact trivial
  let pre : α → Rpm.Comp (Option Bytes) := fun a ↦ framePre (piop a) (attempt a).data
  let gate : α → Option Bytes → Bool := fun a b ↦ frameGate (attempt a).data b
  let ops : α → List (Bytes × Bytes) := fun a ↦ (attempt a).openings
  let post : α → Option Bytes → List Bool → Rpm.Comp (Option Bytes) :=
    fun a b _ ↦ framePost pcsStatementOf (attempt a).data (attempt a).openings b
  let B : OpeningOutcome α (Option Bytes) (Option Bytes) → Prop :=
    fun z ↦ ∃ i < k, BrokenAt ops LeanPcs.pcsExtractor i z
  have hfix := Pr_run_map (fixVerdicts gate ops) (openingExperiment game pre gate ops post) B
  rw [← openingExperiment_fixVerdicts] at hfix
  calc _ = Rpm.Pr (Rpm.run (openingExperiment game pre gate ops post)) (fun z ↦
          frameVerdict (attempt (fixVerdicts gate ops z).value).data
            (attempt (fixVerdicts gate ops z).value).openings (fixVerdicts gate ops z).checked
            (fixVerdicts gate ops z).verdicts (fixVerdicts gate ops z).rest = true ∧
          ∃ i < k, ∃ o, (attempt (fixVerdicts gate ops z).value).openings[i]? = some o ∧
            ¬ ClaimExtracted LeanPcs.pcsExtractor (fixVerdicts gate ops z).log o.1) := by
        rw [frameExperiment_eq, Pr_run_map, frameOpenings]
        conv_lhs => rw [openingExperiment_fixVerdicts]
        rw [Pr_run_map]
    _ ≤ Rpm.Pr (Rpm.run (openingExperiment game pre gate ops post))
          (fun z ↦ B (fixVerdicts gate ops z)) := Pr_run_mono _ ?_
    _ = Rpm.Pr (Rpm.run (openingExperiment game pre gate ops post)) B := hfix.symm
    _ ≤ _ := openings_extracted_lt game pre gate ops post LeanPcs.pcsExtractor
          LeanPcs.extraction_holds k hgame hpre
  rintro z ⟨hacc, i, hik, o, hoi, hno⟩
  simp only [fixVerdicts, frameVerdict] at hacc hoi hno ⊢
  split at hacc
  · simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hacc
    obtain ⟨⟨⟨⟨⟨hg, -⟩, -⟩, -⟩, hv⟩, -⟩ := hacc
    have hi := (List.getElem?_eq_some_iff.mp hoi).1
    refine ⟨i, hik, o, ?_, hoi, hno⟩
    simp only [gate, hg, ite_true] at hv ⊢
    have hi' : i < (fixLen (ops z.value).length z.verdicts).length := by
      rw [length_fixLen]
      exact hi
    rw [List.getElem?_eq_getElem hi']
    exact congrArg some (hv _ (List.getElem_mem hi'))
  · exact absurd hacc (by simp)

end FrameGame

end PcsUse

/-- info: 'PcsUse.pcsStatement_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsUse.pcsStatement_inj

/-- info: 'PcsUse.frame_extracted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsUse.frame_extracted

end
