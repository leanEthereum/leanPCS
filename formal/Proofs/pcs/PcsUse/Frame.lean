module

public import LeanVM.Protocol.KeccakHash
public import PcsUse.Multi
public import LeanPcs.OpenPruned

/-!
# The proof frame's binding

What a frame proves (`Spec.Frame.blockProvesWith`, `Security.Frame.frameAccepts`): the claims the block
opened have the statement the PIOP contract returned.

* **A frame accepted, its openings extracted**: in a game whose frame is checked by
  `Security.Frame.frameAccepts`, the frame is accepted while one of `k` opened claims does not hold of the
  words leanPCS's extractor reads under its commitment from the game's log, with probability at most
  `k · extractionBound (Q + Qpiop + m · verifierCallBound)`, the claims' indices at most `m`
  (`frame_extracted_idx`): `frameAccepts` is a game with openings (`frameAccepts_eq`, `PcsUse.Multi`). The first
  `k` claims (`frame_extracted_lt`, `m = k`), or the last `k` (`frame_extracted_last`, `m = 64`: an accepted frame
  opens at most `MAX_PCS_CLAIMS_PER_STATEMENT = 64` claims).
-/

@[expose] public section

namespace Spec.Frame

open LeanVM.Semantics (KeccakState)

/-- `keccakPermutation` in `Id` is `Spec.keccakPerm`, the permutation of every pure name. -/
theorem keccakPermutation_id : (keccakPermutation : KeccakState → Id KeccakState) = keccakPerm := rfl

/-- `h40` is the EIP draft's formula: SHAKE256-320 of `tag32 ‖ x` at Keccak-f[1600]. -/
theorem h40_eq (tag x : Bytes) :
    h40 tag x = Spec.LeanPcs.digestBytes (Id.run (Spec.LeanPcs.shake256_320With keccakPerm (tag32 tag ++ x))) := rfl

/-- `pcs_statement` is the statement of the claims' hashes. -/
theorem pcsStatement_eq (claims : List Bytes) :
    pcsStatement claims = h40 statementTag (statementInput (claims.map claimHash)) := by
  have hmap : (claims.mapM (claimHashWith keccakPerm) : Id (List Bytes)) = pure (claims.map claimHash) := by
    induction claims with
    | nil => rfl
    | cons c cs ih => rw [List.mapM_cons, ih]; rfl
  unfold pcsStatement pcsStatementWith
  rw [hmap]
  rfl

end Spec.Frame

open Security

open OracleComp OracleSpec
open scoped ENNReal

namespace PcsUse

open LeanPcs LeanVM.Parameters Spec
open Security.Frame (recorded)

/-! ## The frame hashes -/

/-- `h40With` maps the SHAKE256-320 digest to its bytes. -/
theorem h40With_eq_map {m : Type → Type} [Monad m] [LawfulMonad m]
    (π : LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState) (tag x : Bytes) :
    LeanPcs.h40With π tag x = LeanPcs.digestBytes <$> LeanPcs.shake256_320With π (Frame.tag32 tag ++ x) :=
  bind_pure_comp LeanPcs.digestBytes (LeanPcs.shake256_320With π (Frame.tag32 tag ++ x))

/-- A claim's hash has 40 bytes. -/
theorem length_claimHash (claim : Bytes) : (Frame.claimHash claim).length = 40 := LeanPcs.digestBytes_length _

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

/-- **A frame accepted, `k` openings chosen from the game's value extracted.** A game of at most `Q` calls whose
contract makes at most `Qpiop`, and `k` indices read off the game's value, each at most `m`: the frame is accepted
while the claim opened at one of them does not hold of the words leanPCS's extractor reads under its commitment
from the game's log, with probability at most `k · extractionBound (Q + Qpiop + m · verifierCallBound)`. -/
theorem frame_extracted_idx (k m : ℕ) (idx : ℕ → α → ℕ) (hidx : ∀ j < k, ∀ a, idx j a ≤ m) {Q Qpiop : ℕ}
    (hgame : game.QueryCostAtMost Rpm.permutationCallCost Q)
    (hpiop : ∀ a input, (piop a input).QueryCostAtMost Rpm.permutationCallCost Qpiop) :
    Rpm.Pr (Rpm.run (frameExperiment game piop pcsStatementOf attempt))
        (fun z ↦ z.2.2 = true ∧ ∃ j < k, ∃ o, (attempt z.1).openings[idx j z.1]? = some o ∧
          ¬ ClaimExtracted LeanPcs.pcsExtractor z.2.1 o.1) ≤
      k * Security.LeanPcs.extractionBound (Q + (Qpiop + m * LeanPcs.verifierCallBound)) := by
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
    fun z ↦ ∃ j < k, BrokenAt ops LeanPcs.pcsExtractor (idx j z.value) z
  have hfix := Pr_run_map (fixVerdicts gate ops) (openingExperiment game pre gate ops post) B
  rw [← openingExperiment_fixVerdicts] at hfix
  calc _ = Rpm.Pr (Rpm.run (openingExperiment game pre gate ops post)) (fun z ↦
          frameVerdict (attempt (fixVerdicts gate ops z).value).data
            (attempt (fixVerdicts gate ops z).value).openings (fixVerdicts gate ops z).checked
            (fixVerdicts gate ops z).verdicts (fixVerdicts gate ops z).rest = true ∧
          ∃ j < k, ∃ o, (attempt (fixVerdicts gate ops z).value).openings[idx j (fixVerdicts gate ops z).value]? =
            some o ∧
            ¬ ClaimExtracted LeanPcs.pcsExtractor (fixVerdicts gate ops z).log o.1) := by
        rw [frameExperiment_eq, Pr_run_map, frameOpenings]
        conv_lhs => rw [openingExperiment_fixVerdicts]
        rw [Pr_run_map]
    _ ≤ Rpm.Pr (Rpm.run (openingExperiment game pre gate ops post))
          (fun z ↦ B (fixVerdicts gate ops z)) := Pr_run_mono _ ?_
    _ = Rpm.Pr (Rpm.run (openingExperiment game pre gate ops post)) B := hfix.symm
    _ ≤ _ := openings_extracted_idx game pre gate ops post LeanPcs.pcsExtractor
          LeanPcs.extraction_holds k idx hidx hgame hpre
  rintro z ⟨hacc, j, hjk, o, hoi, hno⟩
  simp only [fixVerdicts, frameVerdict] at hacc hoi hno ⊢
  split at hacc
  · simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hacc
    obtain ⟨⟨⟨⟨⟨hg, -⟩, -⟩, -⟩, hv⟩, -⟩ := hacc
    have hi := (List.getElem?_eq_some_iff.mp hoi).1
    refine ⟨j, hjk, o, ?_, hoi, hno⟩
    simp only [gate, hg, ite_true] at hv ⊢
    have hi' : idx j z.value < (fixLen (ops z.value).length z.verdicts).length := by
      rw [length_fixLen]
      exact hi
    rw [List.getElem?_eq_getElem hi']
    exact congrArg some (hv _ (List.getElem_mem hi'))
  · exact absurd hacc (by simp)

/-- **A frame accepted, its first `k` openings extracted**: with probability at most
`k · extractionBound (Q + Qpiop + k · verifierCallBound)` (`frame_extracted_idx`). -/
theorem frame_extracted_lt (k : ℕ) {Q Qpiop : ℕ}
    (hgame : game.QueryCostAtMost Rpm.permutationCallCost Q)
    (hpiop : ∀ a input, (piop a input).QueryCostAtMost Rpm.permutationCallCost Qpiop) :
    Rpm.Pr (Rpm.run (frameExperiment game piop pcsStatementOf attempt))
        (fun z ↦ z.2.2 = true ∧ ∃ i < k, ∃ o, (attempt z.1).openings[i]? = some o ∧
          ¬ ClaimExtracted LeanPcs.pcsExtractor z.2.1 o.1) ≤
      k * Security.LeanPcs.extractionBound (Q + (Qpiop + k * LeanPcs.verifierCallBound)) :=
  frame_extracted_idx game piop pcsStatementOf attempt k k (fun j _ ↦ j) (fun _ hj _ ↦ hj.le) hgame hpiop

/-- An accepted frame opens at most `MAX_PCS_CLAIMS_PER_STATEMENT` claims. -/
theorem frameVerdict_length {data : Bytes} {openings : List (Bytes × Bytes)} {returned : Option Bytes}
    {verdicts : List Bool} {computed : Option Bytes}
    (h : frameVerdict data openings returned verdicts computed = true) :
    openings.length ≤ Frame.maxPcsClaimsPerStatement := by
  unfold frameVerdict at h
  split at h
  · simp only [Bool.and_eq_true] at h
    exact of_decide_eq_true h.1.1.1.2
  · exact absurd h (by simp)

/-- **A frame accepted, its last `k` openings extracted.** A game of at most `Q` calls whose contract makes at
most `Qpiop`: the frame is accepted while one of its last `k` opened claims does not hold of the words leanPCS's
extractor reads under its commitment from the game's log, with probability at most
`k · extractionBound (Q + Qpiop + 64 · verifierCallBound)`: `frame_extracted_idx` at the indices
`len − 1 − j`, `j < k`, below `64` since an accepted frame opens at most `64` claims (`frameVerdict_length`). -/
theorem frame_extracted_last (k : ℕ) {Q Qpiop : ℕ} (hgame : game.QueryCostAtMost Rpm.permutationCallCost Q)
    (hpiop : ∀ a input, (piop a input).QueryCostAtMost Rpm.permutationCallCost Qpiop) :
    Rpm.Pr (Rpm.run (frameExperiment game piop pcsStatementOf attempt))
        (fun z ↦ z.2.2 = true ∧ ∃ o ∈ (attempt z.1).openings.drop ((attempt z.1).openings.length - k),
          ¬ ClaimExtracted LeanPcs.pcsExtractor z.2.1 o.1) ≤
      k * Security.LeanPcs.extractionBound
        (Q + (Qpiop + Frame.maxPcsClaimsPerStatement * LeanPcs.verifierCallBound)) := by
  refine le_trans ?_ (frame_extracted_idx game piop pcsStatementOf attempt k Frame.maxPcsClaimsPerStatement
    (fun j a ↦ min ((attempt a).openings.length - (j + 1)) Frame.maxPcsClaimsPerStatement)
    (fun _ _ _ ↦ min_le_right _ _) hgame hpiop)
  rw [frameExperiment_eq, Pr_run_map, Pr_run_map]
  refine Pr_run_mono _ fun z ⟨hacc, o, ho, hno⟩ ↦ ⟨hacc, ?_⟩
  obtain ⟨i, hoi⟩ := List.mem_iff_getElem?.mp ho
  let L := (attempt z.value).openings
  have hoi' : L[L.length - k + i]? = some o := by
    rw [List.getElem?_drop] at hoi
    exact hoi
  have hlt : L.length - k + i < L.length := (List.getElem?_eq_some_iff.mp hoi').1
  have hle : L.length ≤ Frame.maxPcsClaimsPerStatement := frameVerdict_length hacc
  have e : min (L.length - (L.length - 1 - (L.length - k + i) + 1)) Frame.maxPcsClaimsPerStatement =
      L.length - k + i := by omega
  exact ⟨L.length - 1 - (L.length - k + i), by omega, o, (congrArg (fun n ↦ L[n]?) e).trans hoi', hno⟩

end FrameGame

end PcsUse

end
