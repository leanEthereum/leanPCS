-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Adapted from
-- `Proofs/membership/Membership/Soundness/Chals.lean`, for v5p at `2^23` rows and any circuit.
module

public import LeanPcs.Sound.Seedings
public import Membership.Soundness.Chals
public import Plain.Soundness.Games
public import PcsUse.TranscriptChain

/-!
# The challenges: four chain hashes

Past its checks, the plain PIOP contract's draw of the challenges (`chalsWith`) is four hashes of the chain
(`Spec.Chain`, the sponge with the domain byte `0x02`; membership's `chalsBody`, `chalsWith_cases`): the label's
state (`plainLabel`), then the state with `W`'s root and answer (`α`, the new state's last 24 bytes), with `T`'s
(`s`), and one wide step with the five revealed values' bytes (`t` and `r`, the rate's bytes `16 .. 40` and
`40 .. 64`). So it makes at most `5` calls (`chalsWith_cost`: messages of `132`, `104`, `104` and `160` bytes); the
PIOP contract at most `2^9` (`piop_cost`: the challenges, then `pcs_statement` of claims of `25`, `25`, `28`
coordinates); the capped frame check at most `checkCalls` (`acceptsC_cost`: 64 openings' and two
`pcs_statement`s' calls besides); the capped experiment at most `gameCalls Q` (`experimentC_cost`).
-/

@[expose] public section

open Security

namespace Plain.Soundness

open PcsUse.Chain (cost_bind cost_bind_always cost_mono cost_pure cost_map cost_mapM)

open Spec Spec.Membership Spec.Field Spec.Keccak LeanPcs.Protocol Spec.Plain
open Membership.Soundness (chalsBody chainState_cost_le chainRate_cost_le always_chainState length_halvesRoot
  length_iv pcsStatement_cost pcsStatement_cost_max)
open Plain.Model (gameCalls)
open Security.Membership (checkCalls)

/-! ## The four hashes -/

section Body

variable {m : Type → Type} [Monad m] [LawfulMonad m] (π : KeccakState → m KeccakState)

/-- **The challenges are none, or the four hashes** on the statement and the bytes the input's stream names. -/
theorem chalsWith_cases (index : Spec.LeanPcs.Commitment) (input : Bytes) :
    chalsWith π index input = pure none ∨
      ∃ st w0 w1 wOod t0 t1 tOod x c sum nU nV wRoot tRoot,
        parseInput input = (st, [w0, w1, wOod, t0, t1, tOod, x, c, sum, nU, nV]) ∧ st.wellFormed = true ∧
        halvesRoot (w0, w1) = some wRoot ∧ halvesRoot (t0, t1) = some tRoot ∧
        chalsWith π index input = chalsBody π (plainLabel index st) (wRoot ++ elementBytes wOod)
          (tRoot ++ elementBytes tOod) ([x, c, sum, nU, nV].flatMap elementBytes) := by
  unfold chalsWith
  by_cases h1 : (input.length != inputLen || input.take 2 != [32, 40]) = true
  · left
    simp only [h1, ↓reduceIte]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    generalize hp : parseInput input = p
    obtain ⟨st, stream⟩ := p
    by_cases h2 : (!st.wellFormed) = true
    · left
      simp only [h2, ↓reduceIte]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      rcases stream with _ | ⟨w0, _ | ⟨w1, _ | ⟨wOod, _ | ⟨t0, _ | ⟨t1, _ | ⟨tOod, _ | ⟨x, _ | ⟨c, _ | ⟨sum, _ |
        ⟨nU, _ | ⟨nV, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (left; rfl)
      by_cases h3 : (!plainSupported plainLogRows) = true
      · left
        simp only [h3, ↓reduceIte]
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        cases hw : halvesRoot (w0, w1) with
        | none => left; rfl
        | some wRoot =>
          cases ht : halvesRoot (t0, t1) with
          | none => left; rfl
          | some tRoot =>
            right
            refine ⟨st, w0, w1, wOod, t0, t1, tOod, x, c, sum, nU, nV, wRoot, tRoot, rfl, by simpa using h2, hw, ht,
              ?_⟩
            simp [Chain.initWith, Chain.sampleWith, Chain.sampleTwoWith, Chain.absorb, chalsBody,
              map_eq_bind_pure_comp]

end Body

/-! ## Calls -/

/-- `plainName` has `18` bytes. -/
theorem length_name : plainName.length = 18 := by decide

/-- **The label of a well-formed statement has `132` bytes**: one block. -/
theorem length_label (index : Spec.LeanPcs.Commitment) {st : Statement} (h : st.wellFormed = true) :
    (plainLabel index st).length = 132 := by
  simp only [Statement.wellFormed, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hm, hp⟩, -⟩ := h
  simp only [plainLabel, Statement.resolvedClaim, Spec.Frame.ResolvedClaim.bytes, List.length_append,
    length_name, length_iv, List.length_cons, List.length_nil, hm, hp]

/-- **The challenges make at most `5` calls**: one for each of the first three hashes, two for the wide step. -/
theorem chalsWith_cost (index : Spec.LeanPcs.Commitment) (input : Bytes) :
    (chalsWith Rpm.queryPermutation index input).QueryCostAtMost Rpm.permutationCallCost 5 := by
  rcases chalsWith_cases Rpm.queryPermutation index input with h | ⟨st, w0, w1, wOod, t0, t1, tOod, x, c, sum, nU, nV,
    wRoot, tRoot, -, hwf, hw, ht, h⟩
  · rw [h]
    exact trivial
  · rw [h]
    unfold chalsBody
    have hw' := length_halvesRoot hw
    have ht' := length_halvesRoot ht
    refine cost_bind_always (a := 1) (b := 4) (chainState_cost_le _ (n := 132) (length_label index hwf).le)
      (always_chainState _) fun s0 h0 ↦ ?_
    refine cost_bind_always (a := 1) (b := 3) (chainState_cost_le _ (n := 104) (by simp [h0, hw']))
      (always_chainState _) fun sα hα ↦ ?_
    refine cost_bind_always (a := 1) (b := 2) (chainState_cost_le _ (n := 104) (by simp [hα, ht']))
      (always_chainState _) fun ss hs ↦ ?_
    refine cost_bind (a := 2) (b := 0) (chainRate_cost_le _ (n := 160) (by simp [hs])) fun _ ↦ ?_
    exact cost_pure _ _

/-! ## The PIOP contract's and the frame check's calls -/

/-- `W`'s claim, the index's and `T`'s have `25`, `25` and `28` coordinates, so at most `858` bytes. -/
theorem claimBytesOf_facts {index : Spec.LeanPcs.Commitment} {input : Bytes} {chals : Chals} {claims : List Bytes}
    (h : claimBytesOf index input chals = some claims) : claims.length = 3 ∧ ∀ c ∈ claims, c.length ≤ 858 := by
  unfold claimBytesOf at h
  rcases hc : claimsOfInput index input chals with _ | ⟨cm, cl⟩
  · rw [hc] at h; cases h
  rw [hc] at h
  cases h
  obtain ⟨-, -, -, _, _, _, _, _, _, _, _, _, _, _, _, _, -, hca, -⟩ := claimsOfInput_spec hc
  obtain ⟨h1, h2, h3⟩ := _root_.Plain.Claims.claimsAt_lengths hca
  refine ⟨rfl, fun c hc' ↦ ?_⟩
  simp only [Claims.pcsClaims, List.mem_cons, List.not_mem_nil, or_false] at hc'
  rcases hc' with rfl | rfl | rfl <;> simp only [Claim.bytes, LeanPcs.length_claimBytes] <;> omega

/-- **The PIOP contract makes at most `2^9` calls.** -/
theorem piop_cost (index : Spec.LeanPcs.Commitment) (input : Bytes) :
    (Plain.Model.piop index input).QueryCostAtMost Rpm.permutationCallCost (2 ^ 9) := by
  unfold Plain.Model.piop Spec.Plain.plainVerifyFrameWith
  rw [verifyFrameAt_eq, bind_map_left]
  refine cost_mono (cost_bind (b := 2 ^ 8) (chalsWith_cost index input) fun o ↦ ?_) (by norm_num)
  rcases o with _ | chals
  · exact trivial
  · rcases h : claimBytesOf index input chals with _ | claims
    · simp only [Option.bind_some, h]
      exact trivial
    · simp only [Option.bind_some, h]
      obtain ⟨h3, hl⟩ := claimBytesOf_facts h
      exact cost_map _ (pcsStatement_cost claims (by omega) hl)

/-- **The frame check of a frame that could be accepted makes at most `checkCalls` calls**: the chain's `5`, the
returned `pcs_statement`'s `2^8` and the block's `2^9`, 64 openings' `verifierCallBound` each. -/
theorem acceptsC_cost (index : Spec.LeanPcs.Commitment) (attempt : Security.Frame.Attempt) :
    (acceptsC index attempt).QueryCostAtMost Rpm.permutationCallCost checkCalls := by
  unfold acceptsC
  split
  · rename_i hcap
    unfold capped at hcap
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcap
    obtain ⟨hk, hwf⟩ := hcap
    have hl : ∀ c ∈ attempt.openings.map Prod.fst, c.length ≤ 858 := fun c hc ↦ by
      have := hwf c hc
      unfold Spec.Frame.wellFormed at this
      split at this
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
        obtain ⟨⟨⟨-, -⟩, hn⟩, hlen⟩ := this
        rw [hlen]
        unfold Spec.Frame.claimLen Spec.Frame.maxPcsVariables at *
        unfold Spec.Frame.rootLen Spec.Frame.elementLen
        omega
      · simp at this
    unfold acceptsT
    split
    · refine cost_mono (cost_bind (b := 2 ^ 8 + (64 * LeanPcs.verifierCallBound + 2 ^ 9)) (chalsWith_cost _ _)
        fun o ↦ ?_) (by unfold checkCalls LeanPcs.verifierCallBound; norm_num)
      rcases o with _ | chals
      · exact trivial
      · dsimp only
        split
        · exact trivial
        · rename_i claims h
          obtain ⟨h3, hl3⟩ := claimBytesOf_facts h
          refine cost_bind (pcsStatement_cost claims (by omega) hl3) fun returned ↦ ?_
          split
          · refine cost_bind ?_ fun _ ↦ ?_
            · refine cost_mono (cost_mapM _ _ fun o _ ↦ PcsUse.verifyBytesWith_cost _ _ _) ?_
              have h64 : attempt.openings.length ≤ 64 := by
                simpa [Spec.Frame.maxPcsClaimsPerStatement] using hk
              exact Nat.mul_le_mul_right _ h64
            · rw [← Nat.add_zero (2 ^ 9)]
              refine cost_bind (pcsStatement_cost_max _ (by simpa using hk) fun c hc ↦ (hl c hc).trans (by norm_num))
                fun _ ↦ cost_pure _ 0
          · exact trivial
    · exact trivial
  · exact trivial

/-- **The capped experiment makes at most `gameCalls Q` calls**: the setup's, the adversary's, the frame check's. -/
theorem experimentC_cost (sigma : Array Nat) {adversary : Security.Membership.Adversary} {Q : ℕ}
    (h : Budget adversary Q) :
    (experimentC sigma adversary).QueryCostAtMost Rpm.permutationCallCost (gameCalls Q) := by
  refine cost_bind (PcsUse.recordedSeq_cost (setupC_cost sigma) (adv_cost h)) fun z ↦ ?_
  unfold checkWith
  split
  · exact trivial
  · exact cost_map _ (acceptsC_cost _ _)

end Plain.Soundness

end
