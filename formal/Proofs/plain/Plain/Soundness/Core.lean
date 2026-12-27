-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Adapted from
-- `Proofs/membership/Membership/Soundness/Core.lean`, for v5p at `2^23` rows and any circuit.
module

public import Plain.Soundness.Events
public import Membership.Soundness.Core

/-!
# Knowledge soundness: the argument off the three events

What a circuit (its padded wiring `σ`, as an F1 wiring) and the plain claims (`Plain.Claims`) give, gathered as
`Ingredients σ`: F1's instance `P` with its index, the readings of plain `W` and `T` as F1's messages, numbered cells
from cells, (P5z), `Y³ ∉ K`, the claims holding only if F1's verifier accepts their polynomials (`accepts`), and cells
satisfying `P` satisfying the circuit (`relation`).

The bad sets are F1's: `α` (`bad₁`) and `s` (`bad₂`) whose drawing turns a false state of the round-by-round argument
true (`State₁ … State₄`), at most `E1 ≤ 3 · 2^25 + 4` (`badAlpha`) and `D2 = 2^26` (`badS`) of them; `t` passing the
conic witness claim on a wrong revealed triple (`bad₃t`, at most two, `badT`) and `r` passing the wiring claim on wrong
`next_u, next_v` (`bad₃r`, at most one, `badR`), the two ways F1's verifier accepts at a false `State₄`
(`Rounds.lean`'s step 1). **`extracts_of`**: an accepted traced outcome outside `FrameMismatch`, `PcsBreak` and
`ChainHit` (at these bad sets) is one from which the extractor finds a witness: the claims hold, so F1's verifier
accepts, so each state back to `State₁` holds, which is the relation on the extracted cells.
-/

@[expose] public section

namespace Plain.Soundness

open Spec Spec.Membership Spec.Field Spec.Plain
open Membership.F1 (Params Cell Msg₁ Msg₂ Index State₁ State₂ State₃ State₄)
open Membership.Claims (Holds)
open Membership.Soundness (resolvedClaim_of_input revealed)
open Plain.Model (badAlpha badS)
open Security.Membership (badT badR)

/-! ## The frame's bytes -/

/-- **What `claimsOfInput` returning claims says**: the input's length and lengths, a well-formed statement, eleven
scalars, the claims `plainClaimsAt` of the challenges and values, `W`'s and `T`'s commitments from the roots'
scalars. -/
theorem claimsOfInput_spec {index : Spec.LeanPcs.Commitment} {input : Bytes} {chals : Chals} {cm : Commitments}
    {cl : Claims} (h : claimsOfInput index input chals = some (cm, cl)) :
    input.length = inputLen ∧ input.take 2 = [32, 40] ∧ (parseInput input).1.wellFormed = true ∧
      ∃ w0 w1 wOod t0 t1 tOod x c sum nextU nextV wRoot tRoot,
        (parseInput input).2 = [w0, w1, wOod, t0, t1, tOod, x, c, sum, nextU, nextV] ∧
        plainClaimsAt plainLogRows (parseInput input).1.words chals.1 chals.2.1 chals.2.2.1 chals.2.2.2 x c sum nextU
          nextV =
          some cl ∧
        halvesRoot (w0, w1) = some wRoot ∧ halvesRoot (t0, t1) = some tRoot ∧
        cm = ⟨⟨Spec.LeanPcs.digestOfBytes wRoot, wOod⟩, ⟨Spec.LeanPcs.digestOfBytes tRoot, tOod⟩⟩ := by
  unfold claimsOfInput at h
  by_cases h1 : (input.length != inputLen || input.take 2 != [32, 40]) = true
  · simp only [h1, ↓reduceIte, reduceCtorEq] at h
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at h1
  generalize hp : parseInput input = p at h
  obtain ⟨statement, stream⟩ := p
  by_cases h2 : (!statement.wellFormed) = true
  · simp only [h2, ↓reduceIte, reduceCtorEq] at h
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
  simp only [Bool.not_eq_true'] at h2
  refine ⟨by simpa using h1.1, h1.2, by simpa [hp] using h2, ?_⟩
  rcases stream with _ | ⟨w0, _ | ⟨w1, _ | ⟨wOod, _ | ⟨t0, _ | ⟨t1, _ | ⟨tOod, _ | ⟨x, _ | ⟨c, _ | ⟨sum, _ |
    ⟨nextU, _ | ⟨nextV, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp only [reduceCtorEq] at h
  split_ifs at h
  rcases hc : plainClaimsAt plainLogRows statement.words chals.1 chals.2.1 chals.2.2.1 chals.2.2.2 x c sum nextU
    nextV with _ | cl'
  · rw [hc] at h; cases h
  rw [hc] at h
  rcases hw : halvesRoot (w0, w1) with _ | wRoot <;> rcases ht : halvesRoot (t0, t1) with _ | tRoot <;>
    rw [hw, ht] at h <;> simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨w0, w1, wOod, t0, t1, tOod, x, c, sum, nextU, nextV, wRoot, tRoot, by simp, by simpa [hp] using hc,
    by assumption, by assumption, rfl⟩

/-- `W`'s commitment the extractor reads is the PIOP's. -/
theorem witnessCommitment_eq {data input : Bytes} (hin : Spec.Frame.piopInput data = some input)
    {index : Spec.LeanPcs.Commitment} {chals : Chals} {cm : Commitments} {cl : Claims}
    (h : claimsOfInput index input chals = some (cm, cl)) : witnessCommitment data = some cm.witness := by
  obtain ⟨-, -, -, w0, w1, wOod, t0, t1, tOod, x, c, sum, nextU, nextV, wRoot, tRoot, hs, -, hw, -, rfl⟩ :=
    claimsOfInput_spec h
  simp [witnessCommitment, hin, hs, hw]

/-! ## The ingredients -/

/-- **What a circuit and the plain claims give** (`Plain.Claims`), for the circuit's padded wiring `σ`. -/
structure Ingredients (sigma : Array Nat) where
  /-- F1's instance on the half domain of `2^23` rows. -/
  P : Params K
  hR : P.R'.card = 2 ^ 23
  /-- The committed index, as F1's. -/
  I : Index P
  /-- `W`'s data as F1's first message. -/
  readW : WWords → Msg₁ P
  /-- `T`'s as F1's second message. -/
  readT : TWords → Msg₂ P E
  /-- Numbered cells from cells. -/
  witnessOf : (Cell P.R' → K) → Plain.Model.Cells
  p5z : P.P5z
  hY : y3 ∉ Set.range (algebraMap K E)
  /-- The claims hold of tables only if F1's verifier accepts their polynomials. -/
  accepts : ∀ (st : Statement) (α s t r x c sum nU nV : E) (cl : Claims) (W : WWords) (T : TWords),
    plainClaimsAt plainLogRows st.words α s t r x c sum nU nV = some cl → Holds W cl.witness →
      Holds (plainIndexWords sigma) cl.wiring →
      Holds T cl.copy →
        Membership.F1.Accepts y3 I (Membership.F0.stmtOf st) (readW W).1 (readT T).1 α s ![x, c, sum] nU nV t r
  /-- Cells satisfying `P` at a statement's pins, numbered, satisfy the circuit. -/
  relation : ∀ st : Statement, ∀ w, P.Sat (Membership.F0.stmtOf st) w → Satisfies sigma st.words (witnessOf w)

variable {sigma : Array Nat} (ing : Ingredients sigma)

/-- The extractor's decoding: the cells of `W`'s first message, numbered. -/
noncomputable def Ingredients.decode (W : WWords) : Plain.Model.Cells :=
  ing.witnessOf (Membership.F1.cells ing.P (ing.readW W).1)

/-! ## The bad sets -/

/-- `α` turning `State₁` true. -/
def bad₁ (st : Statement) (W : WWords) (α : E) : Prop :=
  ¬ State₁ (Membership.F0.stmtOf st) (ing.readW W) ∧ State₂ y3 ing.I (Membership.F0.stmtOf st) (ing.readW W) α

/-- `s` turning `State₃` true. -/
def bad₂ (st : Statement) (W : WWords) (α : E) (T : TWords) (s : E) : Prop :=
  ¬ State₃ y3 ing.I (Membership.F0.stmtOf st) (ing.readW W) α (ing.readT T) ∧
    State₄ y3 ing.I (Membership.F0.stmtOf st) (ing.readW W) α (ing.readT T) s

/-- `t` passing the conic witness claim on a wrong revealed triple. -/
def bad₃t (_st : Statement) (W : WWords) (_α : E) (_T : TWords) (s : E) (stream : List E) (t : E) : Prop :=
  Membership.F1.trueTriple (ing.readW W).1 s ≠ (revealed stream).1 ∧ 1 + t + s ≠ 0 ∧
    Membership.F1.wRead (Membership.F1.conicC0 t s) t s (Membership.F1.trueVals (ing.readW W).1 s) =
      Membership.F1.wRead (Membership.F1.conicC0 t s) t s (Membership.F1.expand (revealed stream).1)

/-- `r` passing the wiring claim on wrong `next_u, next_v`. -/
def bad₃r (_st : Statement) (_W : WWords) (_α : E) (_T : TWords) (s : E) (stream : List E) (r : E) : Prop :=
  ¬ ((revealed stream).2.1 = (Membership.F1.mapE ing.I.sigmaU).eval s ∧
      (revealed stream).2.2 = (Membership.F1.mapE ing.I.sigmaV).eval s) ∧
    (1 + r) * (Membership.F1.mapE ing.I.sigmaU).eval s + r * (Membership.F1.mapE ing.I.sigmaV).eval s =
      (1 + r) * (revealed stream).2.1 + r * (revealed stream).2.2

theorem card_cells_eq : Fintype.card (Cell ing.P.R') = 2 ^ 25 := by
  rw [Membership.F1.card_cells, ing.hR]; norm_num

open Classical in
/-- At most `badAlpha = 3 · 2^25 + 4` values of `α` are bad. -/
theorem card_bad₁ (st : Statement) (W : WWords) :
    (Finset.univ.filter (bad₁ ing st W)).card ≤ badAlpha := by
  by_cases h : State₁ (Membership.F0.stmtOf st) (ing.readW W)
  · rw [Finset.card_eq_zero.mpr]; · norm_num
    exact Finset.filter_eq_empty_iff.mpr fun α _ hb ↦ hb.1 h
  · refine (Finset.card_le_card fun α hα ↦ ?_).trans
      ((Membership.F1.card_state₂_le y3 ing.p5z ing.hY ing.I (Membership.F0.stmtOf st) (ing.readW W) h).trans ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
      exact hα.2
    · have := Membership.F1.E1_le (P := ing.P)
      rw [card_cells_eq] at this
      unfold badAlpha
      omega

open Classical in
/-- At most `badS = 2^26` values of `s` are bad. -/
theorem card_bad₂ (st : Statement) (W : WWords) (α : E) (T : TWords) :
    (Finset.univ.filter (bad₂ ing st W α T)).card ≤ badS := by
  by_cases h : State₃ y3 ing.I (Membership.F0.stmtOf st) (ing.readW W) α (ing.readT T)
  · rw [Finset.card_eq_zero.mpr]; · norm_num
    exact Finset.filter_eq_empty_iff.mpr fun s _ hb ↦ hb.1 h
  · refine (Finset.card_le_card fun s hs ↦ ?_).trans
      ((Membership.F1.card_state₄_le y3 ing.I (Membership.F0.stmtOf st) (ing.readW W) α (ing.readT T) h).trans ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact hs.2
    · unfold Membership.F1.D2
      rw [Membership.F1.card_T', ing.hR]; norm_num [badS]

open Classical in
/-- At most `badT = 2` values of `t` are bad. -/
theorem card_bad₃t (st : Statement) (W : WWords) (α : E) (T : TWords) (s : E) (stream : List E) :
    (Finset.univ.filter (bad₃t ing st W α T s stream)).card ≤ badT := by
  by_cases hv : Membership.F1.trueTriple (ing.readW W).1 s = (revealed stream).1
  · rw [Finset.card_eq_zero.mpr]; · norm_num
    exact Finset.filter_eq_empty_iff.mpr fun t _ hb ↦ hb.1 hv
  · have hxy : Membership.F1.trueVals (ing.readW W).1 s 0 ≠ Membership.F1.expand (revealed stream).1 0 ∨
        Membership.F1.trueVals (ing.readW W).1 s 1 + Membership.F1.trueVals (ing.readW W).1 s 2 ≠
          Membership.F1.expand (revealed stream).1 1 + Membership.F1.expand (revealed stream).1 2 ∨
        Membership.F1.trueVals (ing.readW W).1 s 3 ≠ Membership.F1.expand (revealed stream).1 3 := by
      by_contra hcon
      push Not at hcon
      apply hv
      funext i
      fin_cases i
      · exact hcon.1
      · exact hcon.2.2
      · simpa [Membership.F1.trueVals, Membership.F1.expand, Membership.F1.trueTriple] using hcon.2.1
    refine (Finset.card_le_card fun t ht ↦ ?_).trans (Membership.F1.card_conic_le s _ _ hxy)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ht.2

open Classical in
/-- At most `badR = 1` value of `r` is bad. -/
theorem card_bad₃r (st : Statement) (W : WWords) (α : E) (T : TWords) (s : E) (stream : List E) :
    (Finset.univ.filter (bad₃r ing st W α T s stream)).card ≤ badR := by
  by_cases hn : (revealed stream).2.1 = (Membership.F1.mapE ing.I.sigmaU).eval s ∧
      (revealed stream).2.2 = (Membership.F1.mapE ing.I.sigmaV).eval s
  · rw [Finset.card_eq_zero.mpr]; · norm_num
    exact Finset.filter_eq_empty_iff.mpr fun r _ hb ↦ hb.1 hn
  · refine (Finset.card_le_card fun r hr ↦ ?_).trans
      (Membership.F1.card_wiring_le _ _ _ _ hn)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact hr.2

/-! ## The argument -/

variable (pcsExt : Security.LeanPcs.CommitmentExtractor)

/-- **Off the three events, the extractor finds a witness.** -/
theorem extracts_of {o : TraceOutcome} (hacc : o.accepted = true) (hf : ¬ FrameMismatch o)
    (hp : ¬ PcsBreak sigma pcsExt o) (hc : ¬ ChainHit pcsExt (bad₁ ing) (bad₂ ing) (bad₃t ing) (bad₃r ing) o) :
    Plain.Model.Extracts sigma (extractor pcsExt ing.decode) o.attempt.data o.log := by
  obtain ⟨v, hv, -, hin, -, -, hcl, -⟩ := view_of_accepted hacc
  have hL : o.attempt.openings.map Prod.fst = v.claimBytes := by
    by_contra hne
    exact hf ⟨hacc, v, hv, hne⟩
  have hhold : ClaimsHold sigma pcsExt o.log v := by
    by_contra hne
    exact hp ⟨hacc, v, hv, hL, hne⟩
  obtain ⟨W, T, hW, hT, hhW, hhI, hhT⟩ := hhold
  obtain ⟨-, h2, -, w0, w1, wOod, t0, t1, tOod, x, c, sum, nU, nV, wRoot, tRoot, hs, hca, -, -, -⟩ :=
    claimsOfInput_spec hcl
  obtain ⟨claim, hrc, hst⟩ := resolvedClaim_of_input hin h2
  refine ⟨claim, hrc, ?_⟩
  rw [hst]
  set st := (parseInput v.input).1 with hst'
  -- the extractor reads `W` at the PIOP's commitment
  have hex : extractor pcsExt ing.decode st o.attempt.data o.log = ing.decode W := by
    unfold extractor
    rw [witnessCommitment_eq hin hcl]
    simp only [hW]
  rw [hex]
  -- F1's verifier accepts the extracted polynomials
  set α := v.reads.chals.1
  set s := v.reads.chals.2.1
  set t := v.reads.chals.2.2.1
  set r := v.reads.chals.2.2.2
  have hacc5 := ing.accepts st α s t r x c sum nU nV v.claims W T hca hhW hhI hhT
  -- the states, back to `State₁`
  have hbad : ¬ (bad₁ ing st W α ∨ bad₂ ing st W α T s ∨ bad₃t ing st W α T s v.parsed.2 t ∨
      bad₃r ing st W α T s v.parsed.2 r) := fun hb ↦ hc ⟨hacc, v, W, T, hv, hW, hT, hb⟩
  have hrev : revealed v.parsed.2 = (![x, c, sum], nU, nV) := by
    simp [View.parsed, hs, revealed]
  have hS4 : State₄ y3 ing.I (Membership.F0.stmtOf st) (ing.readW W) α (ing.readT T) s := by
    by_contra h4
    have hc5 : ¬ Membership.F1.ConsistentAt y3 ing.I (Membership.F0.stmtOf st) (ing.readW W).1 (ing.readT T).1 α s :=
      fun h' ↦ h4 (Or.inr h')
    obtain ⟨⟨hts, hw⟩, hwir, hcopy⟩ := hacc5
    by_cases hv3 : Membership.F1.trueTriple (ing.readW W).1 s = ![x, c, sum]
    · by_cases hn : nU = (Membership.F1.mapE ing.I.sigmaU).eval s ∧ nV = (Membership.F1.mapE ing.I.sigmaV).eval s
      · refine hc5
          ((Membership.F1.copyCheck_true y3 ing.I (Membership.F0.stmtOf st) (ing.readW W).1 (ing.readT T).1 α s).mp ?_)
        rw [hv3, ← hn.1, ← hn.2]
        exact hcopy
      · exact hbad (Or.inr (Or.inr (Or.inr ⟨by rw [hrev]; exact hn, by rw [hrev]; exact hwir⟩)))
    · exact hbad (Or.inr (Or.inr (Or.inl ⟨by rw [hrev]; exact hv3, hts, by rw [hrev]; exact hw⟩)))
  have hS3 : State₃ y3 ing.I (Membership.F0.stmtOf st) (ing.readW W) α (ing.readT T) := by
    by_contra h3
    exact hbad (Or.inr (Or.inl ⟨h3, hS4⟩))
  have hS1 : State₁ (Membership.F0.stmtOf st) (ing.readW W) := by
    rcases hS3 with h1 | hcons
    · exact h1
    · by_contra h1
      exact hbad (Or.inl ⟨h1, Or.inr ⟨ing.readT T, hcons⟩⟩)
  exact ing.relation st _ hS1

end Plain.Soundness

end
