module

public import LeanPcs.Sound.Seedings
public import Membership.Soundness.Games
public import PcsUse.TranscriptChain

/-!
# The challenges: five SHAKE256-320 calls

Past its checks, the PIOP contract's draw of the challenges (`chalsWith`) is five SHAKE256-320 calls (`chalsBody`,
`chalsWith_cases`): of the label, then of each 40-byte state with the scalars sent since (`pend`), the challenge the
last 24 bytes of each new state. So it makes at most `9` calls (`chalsWith_cost`: messages of `152`, `136`, `136`,
`200` and `40` bytes); the PIOP contract at most `2^9` (`piop_cost`: the challenges, then `pcs_statement` of claims of
`26`, `24`, `28` coordinates); the capped frame check at most `checkCalls` (`acceptsC_cost`: sixteen openings' and
two `pcs_statement`s' calls besides); the capped experiment at most `gameCalls Q` (`experimentC_cost`).
-/

@[expose] public section

open Security

namespace Membership.Soundness

open PcsUse.Chain (cost_bind cost_mono cost_pure cost_map cost_mapM)
open PcsUse.TranscriptChain (chalOf stateOf)

open Spec Spec.Membership Spec.Field Spec.Keccak LeanPcs.Protocol
open Security.Frame (recorded)
open PcsUse (Always)

/-! ## The five calls -/

/-- The scalars sent since the last challenge, as the chain absorbs them: each a 32-byte word. -/
def pend (xs : List E) : Bytes := xs.flatMap fun x ↦ List.replicate 8 0 ++ elementBytes x

section Body

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- **The challenges' five calls**: the label's, then each state's with the scalars sent since. -/
def chalsBody (lab : Bytes) (ws ts xs : List E) : m (Option Chals) := do
  let h0 ← Spec.LeanPcs.shake256_320With π lab
  let hα ← Spec.LeanPcs.shake256_320With π (Spec.LeanPcs.digestBytes h0 ++ pend ws)
  let hs ← Spec.LeanPcs.shake256_320With π (Spec.LeanPcs.digestBytes hα ++ pend ts)
  let ht ← Spec.LeanPcs.shake256_320With π (Spec.LeanPcs.digestBytes hs ++ pend xs)
  let hr ← Spec.LeanPcs.shake256_320With π (Spec.LeanPcs.digestBytes ht)
  return some (chalOf hα, chalOf hs, chalOf ht, chalOf hr)

variable [LawfulMonad m]

/-- **The challenges are none, or the five calls** on the statement and the stream the input names. -/
theorem chalsWith_cases (index : Spec.LeanPcs.Commitment) (input : Bytes) :
    chalsWith π index input = pure none ∨
      ∃ st w0 w1 wOod t0 t1 tOod x c sum nU nV,
        parseInput input = (st, [w0, w1, wOod, t0, t1, tOod, x, c, sum, nU, nV]) ∧ st.wellFormed = true ∧
        chalsWith π index input = chalsBody π (label index st) [w0, w1, wOod] [t0, t1, tOod] [x, c, sum, nU, nV] := by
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
      by_cases h3 : (!supported logRows || w0.c2 != 0 || t0.c2 != 0) = true
      · left
        simp only [h3, ↓reduceIte]
      · right
        refine ⟨st, w0, w1, wOod, t0, t1, tOod, x, c, sum, nU, nV, rfl, by simpa using h2, ?_⟩
        simp [h3, Chain.initWith, Chain.sampleWith, Chain.absorbAll, Chain.absorb, chainHashWith, chalsBody, pend,
          chalOf, PcsUse.TranscriptChain.stateOf, map_eq_bind_pure_comp]

end Body

/-! ## Calls -/

/-- The pending scalars take `32` bytes each. -/
theorem length_pend (xs : List E) : (pend xs).length = 32 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [pend, List.flatMap_cons, List.length_append, List.length_replicate,
      Base.Keccak.length_elementBytes, List.length_cons] at ih ⊢
    rw [ih]
    ring

/-- A chain message is `40 + 32 · |xs|` bytes long. -/
theorem length_msg (d : Spec.LeanPcs.Digest320) (xs : List E) :
    (stateOf d ++ pend xs).length = 40 + 32 * xs.length := by
  rw [List.length_append, PcsUse.TranscriptChain.length_stateOf, length_pend]

/-- The first `40` bytes of a chain message are the state. -/
theorem take_msg (d : Spec.LeanPcs.Digest320) (xs : List E) : (stateOf d ++ pend xs).take 40 = stateOf d :=
  List.take_left' (PcsUse.TranscriptChain.length_stateOf d)

/-- A chain message, tagged, starts with its state. -/
theorem take_msg_tagged (d : Spec.LeanPcs.Digest320) (xs : List E) :
    (stateOf d ++ pend xs ++ [LeanPcs.shakeTag]).take 40 = stateOf d := by
  rw [List.take_append_of_le_length (by rw [length_msg]; omega), take_msg]

/-- `name` has `14` bytes. -/
theorem length_name : name.length = 14 := by decide

/-- **The label of a well-formed statement has `152` bytes.** -/
theorem length_label (index : Spec.LeanPcs.Commitment) {st : Statement} (h : st.wellFormed = true) :
    (label index st).length = 152 := by
  simp only [Statement.wellFormed, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hm, hp⟩, -⟩ := h
  simp only [label, Statement.resolvedClaim, Spec.Frame.ResolvedClaim.bytes, List.length_append,
    length_name, LeanPcs.digestBytes_length, Base.Keccak.length_elementBytes, List.length_cons, List.length_nil, hm,
    hp]

/-- **The challenges make at most `9` calls.** -/
theorem chalsWith_cost (index : Spec.LeanPcs.Commitment) (input : Bytes) :
    (chalsWith Rpm.queryPermutation index input).QueryCostAtMost Rpm.permutationCallCost 9 := by
  rcases chalsWith_cases Rpm.queryPermutation index input with h | ⟨st, w0, w1, wOod, t0, t1, tOod, x, c, sum, nU, nV,
    -, hwf, h⟩
  · rw [h]
    exact trivial
  · rw [h]
    unfold chalsBody
    have hd : ∀ (h : Spec.LeanPcs.Digest320) (xs : List E),
        (Spec.LeanPcs.digestBytes h ++ pend xs).length = 40 + 32 * xs.length :=
      fun h xs ↦ by rw [List.length_append, LeanPcs.digestBytes_length, length_pend]
    refine cost_bind (a := 2) (b := 7) (shake_cost_le _ (n := 152) (length_label index hwf).le) fun h0 ↦ ?_
    refine cost_bind (a := 2) (b := 5) (shake_cost_le _ (n := 136) (by rw [hd]; rfl)) fun hα ↦ ?_
    refine cost_bind (a := 2) (b := 3) (shake_cost_le _ (n := 136) (by rw [hd]; rfl)) fun hs ↦ ?_
    refine cost_bind (a := 2) (b := 1) (shake_cost_le _ (n := 200) (by rw [hd]; rfl)) fun ht ↦ ?_
    refine cost_bind (a := 1) (b := 0) (shake_cost_le _ (n := 40) (LeanPcs.digestBytes_length _).le) fun _ ↦ ?_
    exact cost_pure _ _

/-! ## The PIOP contract's and the frame check's calls -/

/-- `W`'s claim, the index's and `T`'s have `26`, `24` and `28` coordinates, so at most `858` bytes. -/
theorem claimBytesOf_facts {index : Spec.LeanPcs.Commitment} {input : Bytes} {chals : Chals} {claims : List Bytes}
    (h : claimBytesOf index input chals = some claims) : claims.length = 3 ∧ ∀ c ∈ claims, c.length ≤ 858 := by
  unfold claimBytesOf at h
  rcases hc : claimsOfInput index input chals with _ | ⟨cm, cl⟩
  · rw [hc] at h; cases h
  rw [hc] at h
  cases h
  obtain ⟨-, -, -, _, _, _, _, _, _, _, _, _, _, _, _, _, -, hca, -⟩ := claimsOfInput_spec hc
  obtain ⟨h1, h2, h3⟩ := _root_.Membership.Claims.claimsAt_lengths hca
  refine ⟨rfl, fun c hc' ↦ ?_⟩
  simp only [Claims.pcsClaims, List.mem_cons, List.not_mem_nil, or_false] at hc'
  rcases hc' with rfl | rfl | rfl <;> simp only [Claim.bytes, LeanPcs.length_claimBytes] <;> omega

/-- **The PIOP contract makes at most `2^9` calls.** -/
theorem piop_cost (index : Spec.LeanPcs.Commitment) (input : Bytes) :
    (Security.Membership.piop index input).QueryCostAtMost Rpm.permutationCallCost (2 ^ 9) := by
  unfold Security.Membership.piop Spec.Membership.verifyFrameWith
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

/-- **The frame check of a frame that could be accepted makes at most `checkCalls` calls**: the challenges' `9`, two
`pcs_statement`s' `2^8` each, sixteen openings' `verifierCallBound` each. -/
theorem acceptsC_cost (index : Spec.LeanPcs.Commitment) (attempt : Security.Frame.Attempt) :
    (acceptsC index attempt).QueryCostAtMost Rpm.permutationCallCost Security.Membership.checkCalls := by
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
    · refine cost_mono (cost_bind (b := 2 ^ 8 + (16 * LeanPcs.verifierCallBound + 2 ^ 8)) (chalsWith_cost _ _)
        fun o ↦ ?_) (by unfold Security.Membership.checkCalls LeanPcs.verifierCallBound; norm_num)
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
              have h16 : attempt.openings.length ≤ 16 := by
                simpa [Spec.Frame.maxPcsClaimsPerStatement] using hk
              exact Nat.mul_le_mul_right _ h16
            · rw [← Nat.add_zero (2 ^ 8)]
              refine cost_bind (pcsStatement_cost _ (by simpa [Spec.Frame.maxPcsClaimsPerStatement] using hk) hl)
                fun _ ↦ cost_pure _ 0
          · exact trivial
    · exact trivial
  · exact trivial

/-- **The capped experiment makes at most `gameCalls Q` calls**: the setup's, the adversary's, the frame check's. -/
theorem experimentC_cost {adversary : Security.Membership.Adversary} {Q : ℕ} (h : Budget adversary Q) :
    (experimentC adversary).QueryCostAtMost Rpm.permutationCallCost (Security.Membership.gameCalls Q) := by
  refine cost_bind (PcsUse.recordedSeq_cost setupC_cost (adv_cost h)) fun z ↦ ?_
  unfold checkWith
  split
  · exact trivial
  · exact cost_map _ (acceptsC_cost _ _)

end Membership.Soundness

end
