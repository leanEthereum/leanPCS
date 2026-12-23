module

public import Membership.Soundness.Games

/-!
# The challenges: five Keccak-256 calls

Past its checks, the PIOP contract's draw of the challenges (`chalsWith`) is five Keccak-256 calls (`chalsBody`,
`chalsWith_cases`): of the label, then of each state with the scalars sent since (`pend`), the challenge the last 24
bytes of each new state. So it makes at most `8` calls (`chalsWith_cost`); the PIOP contract at most `2^9`
(`piop_cost`: the challenges, then `pcs_statement` of claims of `26`, `24`, `28` coordinates); the capped frame check
at most `2^20` (`acceptsC_cost`: sixteen openings' and two `pcs_statement`s' calls besides); the capped experiment at
most `Q + 2^40 + 2^20` (`experimentC_cost`).
-/

@[expose] public section

namespace Membership.Soundness

open Spec Spec.Membership LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open Security.Frame (recorded)
open PcsUse (Always)

/-! ## The five calls -/

/-- The scalars sent since the last challenge, as the chain absorbs them: each a 32-byte word. -/
def pend (xs : List E) : Bytes := xs.flatMap fun x ↦ List.replicate 8 0 ++ elementBytes x

/-- The challenge of a Keccak-256 digest: its last 24 bytes. -/
def chalOfDigest (h : Digest256) : E := elementOfBytes ((KeccakHash.digestBytes h).drop 8)

section Body

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- **The challenges' five calls**: the label's, then each state's with the scalars sent since. -/
def chalsBody (lab : Bytes) (ws ts xs : List E) : m (Option Chals) := do
  let h0 ← KeccakHash.keccak256With π lab
  let hα ← KeccakHash.keccak256With π (KeccakHash.digestBytes h0 ++ pend ws)
  let hs ← KeccakHash.keccak256With π (KeccakHash.digestBytes hα ++ pend ts)
  let ht ← KeccakHash.keccak256With π (KeccakHash.digestBytes hs ++ pend xs)
  let hr ← KeccakHash.keccak256With π (KeccakHash.digestBytes ht)
  return some (chalOfDigest hα, chalOfDigest hs, chalOfDigest ht, chalOfDigest hr)

variable [LawfulMonad m]

/-- **The challenges are none, or the five calls** on the statement and the stream the input names. -/
theorem chalsWith_cases (index : LeanPcs.Commitment) (input : Bytes) :
    chalsWith π index input = pure none ∨
      ∃ st w0 w1 wOod t0 t1 tOod x c sum nU nV,
        parseInput input = (st, [w0, w1, wOod, t0, t1, tOod, x, c, sum, nU, nV]) ∧ st.wellFormed = true ∧
        chalsWith π index input = chalsBody π (label index st) [w0, w1, wOod] [t0, t1, tOod] [x, c, sum, nU, nV] := by
  unfold chalsWith
  by_cases h1 : (input.length != inputLen || input.take 2 != [32, 64]) = true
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
        simp only [h3, Bool.false_eq_true, ↓reduceIte, Chain.initWith, Chain.sampleWith, Chain.absorbAll,
          Chain.absorb, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, chalsBody, bind_assoc,
          pure_bind, List.flatMap_nil, List.append_nil, pend, chalOfDigest]

end Body

/-! ## Calls -/

theorem length_pend (xs : List E) : (pend xs).length = 32 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [pend, List.flatMap_cons, List.length_append, List.length_replicate,
      Base.Keccak.length_elementBytes, List.length_cons] at ih ⊢
    rw [ih]
    ring

theorem length_name : name.length = 14 := by decide

/-- **The label of a well-formed statement has `176` bytes.** -/
theorem length_label (index : LeanPcs.Commitment) {st : Statement} (h : st.wellFormed = true) :
    (label index st).length = 176 := by
  simp only [Statement.wellFormed, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hy, hr⟩, hp⟩, -⟩ := h
  simp only [label, Statement.resolvedClaim, Spec.Frame.ResolvedClaim.bytes, Statement.msg, List.length_append,
    length_name, LeanPcs.digestBytes_length, Base.Keccak.length_elementBytes, List.length_cons, List.length_nil, hy,
    hr, hp]

/-- **The challenges make at most `8` calls.** -/
theorem chalsWith_cost (index : LeanPcs.Commitment) (input : Bytes) :
    (chalsWith Rpm.queryPermutation index input).QueryCostAtMost Rpm.permutationCallCost 8 := by
  rcases chalsWith_cases Rpm.queryPermutation index input with h | ⟨st, w0, w1, wOod, t0, t1, tOod, x, c, sum, nU, nV,
    -, hwf, h⟩
  · rw [h]
    exact trivial
  · rw [h]
    unfold chalsBody
    have hd : ∀ (h : Digest256) (xs : List E), (KeccakHash.digestBytes h ++ pend xs).length = 32 + 32 * xs.length :=
      fun h xs ↦ by rw [List.length_append, KeccakHash.digestBytes_length, length_pend]
    refine cost_mono (cost_bind (b := 6) (keccak_cost_le _ (n := 176) (length_label index hwf).le) fun h0 ↦ ?_)
      (by decide)
    refine cost_bind (a := 1) (b := 5) (keccak_cost_le _ (n := 128) (by rw [hd]; rfl)) fun hα ↦ ?_
    refine cost_bind (a := 1) (b := 4) (keccak_cost_le _ (n := 128) (by rw [hd]; rfl)) fun hs ↦ ?_
    refine cost_bind (a := 2) (b := 2) (keccak_cost_le _ (n := 192) (by rw [hd]; rfl)) fun ht ↦ ?_
    refine cost_bind (a := 1) (b := 1) (keccak_cost_le _ (n := 32) (KeccakHash.digestBytes_length _).le) fun _ ↦ ?_
    exact cost_pure _ _

/-! ## The PIOP contract's and the frame check's calls -/

/-- A claim's bytes: `90 + 24 n`. -/
theorem length_claimBytes (shape : LeanPcs.Shape) (c : LeanPcs.Commitment) (cl : LeanPcs.PcsClaim shape.n) :
    (LeanPcs.claimBytes shape c cl).length = 90 + 24 * shape.n := by
  simp only [LeanPcs.claimBytes, LeanPcs.Commitment.bytes, List.length_append,
    LeanPcs.VCalls.flatMap_elementBytes_length, Vector.length_toList, LeanPcs.digestBytes_length,
    LeanPcs.length_elementBytes, List.length_cons, List.length_nil]
  omega

/-- `W`'s claim, the index's and `T`'s have `26`, `24` and `28` coordinates, so at most `858` bytes. -/
theorem claimBytesOf_facts {index : LeanPcs.Commitment} {input : Bytes} {chals : Chals} {claims : List Bytes}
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
  rcases hc' with rfl | rfl | rfl <;> simp only [Claim.bytes, length_claimBytes] <;> omega

/-- **The PIOP contract makes at most `2^9` calls.** -/
theorem piop_cost (index : LeanPcs.Commitment) (input : Bytes) :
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

/-- **The frame check of a frame that could be accepted makes at most `2^20` calls.** -/
theorem acceptsC_cost (index : LeanPcs.Commitment) (attempt : Security.Frame.Attempt) :
    (acceptsC index attempt).QueryCostAtMost Rpm.permutationCallCost (2 ^ 20) := by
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
    · refine cost_mono (cost_bind (b := 2 ^ 8 + (2 ^ 19 + 2 ^ 8)) (chalsWith_cost _ _) fun o ↦ ?_) (by norm_num)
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
              calc attempt.openings.length * LeanPcs.verifierCallBound
                  ≤ 16 * LeanPcs.verifierCallBound := Nat.mul_le_mul_right _ h16
                _ ≤ 2 ^ 19 := by unfold LeanPcs.verifierCallBound; norm_num
            · rw [← Nat.add_zero (2 ^ 8)]
              refine cost_bind (pcsStatement_cost _ (by simpa [Spec.Frame.maxPcsClaimsPerStatement] using hk) hl)
                fun _ ↦ cost_pure _ 0
          · exact trivial
    · exact trivial
  · exact trivial

/-- **The capped experiment makes at most `Q + 2^40 + 2^20` calls.** -/
theorem experimentC_cost {adversary : Security.Membership.Adversary} {Q : ℕ} (h : Budget adversary Q) :
    (experimentC adversary).QueryCostAtMost Rpm.permutationCallCost (2 ^ 40 + Q + 2 ^ 20) := by
  refine cost_bind (PcsUse.recordedSeq_cost setupC_cost (adv_cost h)) fun z ↦ ?_
  unfold checkWith
  split
  · exact trivial
  · exact cost_map _ (acceptsC_cost _ _)

end Membership.Soundness

/-- info: 'Membership.Soundness.chalsWith_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.chalsWith_cases

/-- info: 'Membership.Soundness.chalsWith_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.chalsWith_cost

/-- info: 'Membership.Soundness.piop_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.piop_cost

/-- info: 'Membership.Soundness.acceptsC_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.acceptsC_cost

/-- info: 'Membership.Soundness.experimentC_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.experimentC_cost

end
