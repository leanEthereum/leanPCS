module

public import Membership.Soundness.Events

/-!
# Knowledge soundness: the argument off the three events

What the circuit (F0) and the claims (`Membership.Claims`) give, gathered as `Ingredients`: F1's instance `P` with its
index, the readings of `W` and `T` as F1's messages, a witness from cells, (P5z), `Y³ ∉ K`, the claims holding only
if F1's verifier accepts their polynomials (`accepts`), and cells satisfying `P` spelling a witness (`relation`).

The bad sets are F1's: `α` (`bad₁`) and `s` (`bad₂`) whose drawing turns a false state of the round-by-round argument
true (`State₁ … State₄`), at most `E1 ≤ 2^27` and `D2 ≤ 2^27` of them; `t` passing the conic witness claim on a wrong
revealed triple (`bad₃t`, at most two) and `r` passing the wiring claim on wrong `next_u, next_v` (`bad₃r`, at most
one), the two ways F1's verifier accepts at a false `State₄` (`Rounds.lean`'s step 1). **`extracts_of`**: an
accepted traced outcome outside `FrameMismatch`, `PcsBreak` and `ChainHit` (at these bad sets) is one from which the
extractor finds a witness: the claims hold, so F1's verifier accepts, so each state back to `State₁` holds, which is
the relation on the extracted cells.
-/

@[expose] public section

namespace Membership.Soundness

open Spec Spec.Membership LeanVM.Parameters LeanVM.Semantics
open Membership.F1 (Params Cell Msg₁ Msg₂ Index State₁ State₂ State₃ State₄)

/-! ## The frame's bytes -/

theorem take_drop_prefix {L X : Bytes} {n k p : Nat} (hp : p ≤ L.length) (hk : n + k ≤ p) :
    ((L.take p ++ X).drop n).take k = (L.drop n).take k := by
  rw [List.drop_append_of_le_length (by simp; omega), List.take_append_of_le_length (by simp; omega),
    List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

/-- **The PIOP's statement is the frame's**: where the PIOP's input has the contract's length and lengths `32, 64`, the
frame names a resolved claim, whose statement is the one the PIOP parses. -/
theorem resolvedClaim_of_input {data input : Bytes} (h : Spec.Frame.piopInput data = some input)
    (h2 : input.take 2 = [32, 64]) :
    ∃ claim, Spec.Frame.resolvedClaim data = some claim ∧
      Security.Membership.statementOf claim = (parseInput input).1 := by
  unfold Spec.Frame.piopInput at h
  rcases hs : Spec.Frame.proofStart data with _ | e
  · rw [hs] at h; cases h
  rw [hs] at h
  have h' : data.take e ++ data.drop (e + Spec.Frame.statementLen) = input := by simpa using h
  subst h'
  unfold Spec.Frame.proofStart at hs
  rcases data with _ | ⟨k, _ | ⟨m, rest⟩⟩
  · cases hs
  · cases hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  split_ifs at hs with hc
  cases hs
  have hk : k = 32 ∧ m = 64 := by
    have : (k :: m :: rest).take (2 + k.toNat + m.toNat) = k :: m :: rest.take (k.toNat + m.toNat) := by
      rw [show 2 + k.toNat + m.toNat = (k.toNat + m.toNat) + 1 + 1 by omega]; rfl
    rw [this] at h2
    simpa using h2
  obtain ⟨rfl, rfl⟩ := hk
  have hps : Spec.Frame.proofStart (32 :: 64 :: rest) = some (2 + (32 : UInt8).toNat + (64 : UInt8).toNat) := by
    unfold Spec.Frame.proofStart
    simp only [Bool.and_eq_true, decide_eq_true_eq, hc, and_self, ↓reduceIte]
  refine ⟨_, by rw [Spec.Frame.resolvedClaim, hps]; rfl, ?_⟩
  have hlen := hc.1.2
  have e1 : (32 : UInt8).toNat = 32 := rfl
  have e2 : (64 : UInt8).toNat = 64 := rfl
  simp only [Spec.Frame.statementLen, Spec.Frame.h40Bytes, e1, e2] at hlen
  simp only [Security.Membership.statementOf, parseInput, Statement.mk.injEq, List.headD_cons, e1, e2,
    Spec.Frame.statementLen, Spec.Frame.h40Bytes]
  generalize (32 : UInt8) :: 64 :: rest = L at hlen ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [take_drop_prefix (by omega) (by omega), List.take_take]
    norm_num
  · rw [take_drop_prefix (by omega) (by omega), List.drop_take, List.drop_drop]
  · rw [take_drop_prefix (by omega) (by omega)]

/-- **What `claimsOfInput` returning claims says**: the input's length and lengths, a well-formed statement, eleven
scalars, the claims `claimsAt` of the challenges and values, `W`'s and `T`'s commitments from the roots' scalars. -/
theorem claimsOfInput_spec {index : LeanPcs.Commitment} {input : Bytes} {chals : Chals} {cm : Commitments}
    {cl : Claims} (h : claimsOfInput index input chals = some (cm, cl)) :
    input.length = inputLen ∧ input.take 2 = [32, 64] ∧ (parseInput input).1.wellFormed = true ∧
      ∃ w0 w1 wOod t0 t1 tOod x c sum nextU nextV wRoot tRoot,
        (parseInput input).2 = [w0, w1, wOod, t0, t1, tOod, x, c, sum, nextU, nextV] ∧
        claimsAt logRows (parseInput input).1.words chals.1 chals.2.1 chals.2.2.1 chals.2.2.2 x c sum nextU nextV =
          some cl ∧
        halvesRoot (w0, w1) = some wRoot ∧ halvesRoot (t0, t1) = some tRoot ∧
        cm = ⟨⟨LeanPcs.digestOfBytes wRoot, wOod⟩, ⟨LeanPcs.digestOfBytes tRoot, tOod⟩⟩ := by
  unfold claimsOfInput at h
  by_cases h1 : (input.length != inputLen || input.take 2 != [32, 64]) = true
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
  rcases hc : claimsAt logRows statement.words chals.1 chals.2.1 chals.2.2.1 chals.2.2.2 x c sum nextU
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
    {index : LeanPcs.Commitment} {chals : Chals} {cm : Commitments} {cl : Claims}
    (h : claimsOfInput index input chals = some (cm, cl)) : witnessCommitment data = some cm.witness := by
  obtain ⟨-, -, -, w0, w1, wOod, t0, t1, tOod, x, c, sum, nextU, nextV, wRoot, tRoot, hs, -, hw, -, rfl⟩ :=
    claimsOfInput_spec h
  simp [witnessCommitment, hin, hs, hw]

/-! ## The ingredients -/

/-- The statement's pinned values: its eight words, then `0`, `1`, `3`. -/
def pins (st : Statement) : Params.Stmt K := fun k ↦ anchorValues st.words k.val

/-- **What the circuit and the claims give** (F0, `Membership.Claims`). -/
structure Ingredients where
  /-- F1's instance on the deployed half domain. -/
  P : Params K
  hR : P.R'.card = 2 ^ 22
  /-- The committed index, as F1's. -/
  I : Index P
  /-- `W`'s data as F1's first message. -/
  readW : WWords → Msg₁ P
  /-- `T`'s as F1's second message. -/
  readT : TWords → Msg₂ P E
  /-- A witness from cells. -/
  witnessOf : (Cell P.R' → K) → Witness
  p5z : P.P5z
  hY : y3 ∉ Set.range (algebraMap K E)
  /-- The claims hold of tables only if F1's verifier accepts their polynomials. -/
  accepts : ∀ (st : Statement) (α s t r x c sum nU nV : E) (cl : Claims) (W : WWords) (T : TWords),
    claimsAt logRows st.words α s t r x c sum nU nV = some cl → Holds W cl.witness → Holds indexWords cl.wiring →
      Holds T cl.copy → Membership.F1.Accepts5 y3 I (pins st) (readW W).1 (readT T).1 α s ![x, c, sum] nU nV t r
  /-- Cells satisfying `P` at a statement's pins spell a witness of the statement. -/
  relation : ∀ st : Statement, st.y.length = 32 → st.root.length = 32 → ∀ w, P.Sat (pins st) w →
    Relation st (witnessOf w)

variable (ing : Ingredients)

/-- The extractor's decoding: the cells of `W`'s first message, then a witness. -/
noncomputable def Ingredients.decode (W : WWords) : Witness :=
  ing.witnessOf (Membership.F1.cells ing.P (ing.readW W).1)

/-! ## The bad sets -/

/-- `α` turning `State₁` true. -/
def bad₁ (st : Statement) (W : WWords) (α : E) : Prop :=
  ¬ State₁ (pins st) (ing.readW W) ∧ State₂ y3 ing.I (pins st) (ing.readW W) α

/-- `s` turning `State₃` true. -/
def bad₂ (st : Statement) (W : WWords) (α : E) (T : TWords) (s : E) : Prop :=
  ¬ State₃ y3 ing.I (pins st) (ing.readW W) α (ing.readT T) ∧ State₄ y3 ing.I (pins st) (ing.readW W) α (ing.readT T) s

/-- The revealed values a stream carries: `(X, C, S)`, `next_u`, `next_v`, its scalars `6 … 10`. -/
def revealed (stream : List E) : (Fin 3 → E) × E × E :=
  (![stream.getD 6 0, stream.getD 7 0, stream.getD 8 0], stream.getD 9 0, stream.getD 10 0)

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

theorem card_cells_eq : Fintype.card (Cell ing.P.R') = 2 ^ 24 := by
  rw [Membership.F1.card_cells, ing.hR]; norm_num

open Classical in
/-- At most `2^27` values of `α` are bad. -/
theorem card_bad₁ (st : Statement) (W : WWords) : (Finset.univ.filter (bad₁ ing st W)).card ≤ 2 ^ 27 := by
  by_cases h : State₁ (pins st) (ing.readW W)
  · rw [Finset.card_eq_zero.mpr]; · norm_num
    exact Finset.filter_eq_empty_iff.mpr fun α _ hb ↦ hb.1 h
  · refine (Finset.card_le_card fun α hα ↦ ?_).trans
      ((Membership.F1.card_state₂_le y3 ing.p5z ing.hY ing.I (pins st) (ing.readW W) h).trans ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
      exact hα.2
    · have := Membership.F1.E1_le (P := ing.P)
      rw [card_cells_eq] at this
      omega

open Classical in
/-- At most `2^27` values of `s` are bad. -/
theorem card_bad₂ (st : Statement) (W : WWords) (α : E) (T : TWords) :
    (Finset.univ.filter (bad₂ ing st W α T)).card ≤ 2 ^ 27 := by
  by_cases h : State₃ y3 ing.I (pins st) (ing.readW W) α (ing.readT T)
  · rw [Finset.card_eq_zero.mpr]; · norm_num
    exact Finset.filter_eq_empty_iff.mpr fun s _ hb ↦ hb.1 h
  · refine (Finset.card_le_card fun s hs ↦ ?_).trans
      ((Membership.F1.card_state₄_le y3 ing.I (pins st) (ing.readW W) α (ing.readT T) h).trans ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact hs.2
    · unfold Membership.F1.D2
      rw [Membership.F1.card_T', ing.hR]; norm_num

open Classical in
/-- At most `2^27` values of `t` are bad. -/
theorem card_bad₃t (st : Statement) (W : WWords) (α : E) (T : TWords) (s : E) (stream : List E) :
    (Finset.univ.filter (bad₃t ing st W α T s stream)).card ≤ 2 ^ 27 := by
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
    refine (Finset.card_le_card fun t ht ↦ ?_).trans ((Membership.F1.card_conic_le s _ _ hxy).trans (by norm_num))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ht.2

open Classical in
/-- At most `2^27` values of `r` are bad. -/
theorem card_bad₃r (st : Statement) (W : WWords) (α : E) (T : TWords) (s : E) (stream : List E) :
    (Finset.univ.filter (bad₃r ing st W α T s stream)).card ≤ 2 ^ 27 := by
  by_cases hn : (revealed stream).2.1 = (Membership.F1.mapE ing.I.sigmaU).eval s ∧
      (revealed stream).2.2 = (Membership.F1.mapE ing.I.sigmaV).eval s
  · rw [Finset.card_eq_zero.mpr]; · norm_num
    exact Finset.filter_eq_empty_iff.mpr fun r _ hb ↦ hb.1 hn
  · refine (Finset.card_le_card fun r hr ↦ ?_).trans
      ((Membership.F1.card_wiring_le _ _ _ _ hn).trans (by norm_num))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact hr.2

/-! ## The argument -/

variable (pcsExt : LeanPcs.CommitmentExtractor)

/-- **Off the three events, the extractor finds a witness.** -/
theorem extracts_of {o : TraceOutcome} (hacc : o.accepted = true) (hf : ¬ FrameMismatch o)
    (hp : ¬ PcsBreak pcsExt o) (hc : ¬ ChainHit pcsExt (bad₁ ing) (bad₂ ing) (bad₃t ing) (bad₃r ing) o) :
    Security.Membership.Extracts (extractor pcsExt ing.decode) o.attempt.data o.log := by
  obtain ⟨v, hv, -, hin, -, -, hcl, -⟩ := view_of_accepted hacc
  have hL : o.attempt.openings.map Prod.fst = v.claimBytes := by
    by_contra hne
    exact hf ⟨hacc, v, hv, hne⟩
  have hhold : ClaimsHold pcsExt o.log v := by
    by_contra hne
    exact hp ⟨hacc, v, hv, hL, hne⟩
  obtain ⟨W, T, hW, hT, hhW, hhI, hhT⟩ := hhold
  obtain ⟨-, h2, hwf, w0, w1, wOod, t0, t1, tOod, x, c, sum, nU, nV, wRoot, tRoot, hs, hca, -, -, -⟩ :=
    claimsOfInput_spec hcl
  obtain ⟨claim, hrc, hst⟩ := resolvedClaim_of_input hin h2
  refine ⟨claim, hrc, ?_⟩
  rw [hst]
  set st := (parseInput v.input).1 with hst'
  have hy : st.y.length = 32 ∧ st.root.length = 32 := by
    simp only [Statement.wellFormed, Bool.and_eq_true, beq_iff_eq] at hwf
    exact ⟨hwf.1.1.1, hwf.1.1.2⟩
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
  have hS4 : State₄ y3 ing.I (pins st) (ing.readW W) α (ing.readT T) s := by
    by_contra h4
    have hc5 : ¬ Membership.F1.ConsistentAt5 y3 ing.I (pins st) (ing.readW W).1 (ing.readT T).1 α s :=
      fun h' ↦ h4 (Or.inr h')
    obtain ⟨⟨hts, hw⟩, hwir, hcopy⟩ := hacc5
    by_cases hv3 : Membership.F1.trueTriple (ing.readW W).1 s = ![x, c, sum]
    · by_cases hn : nU = (Membership.F1.mapE ing.I.sigmaU).eval s ∧ nV = (Membership.F1.mapE ing.I.sigmaV).eval s
      · refine hc5 ((Membership.F1.copyCheck_true y3 ing.I (pins st) (ing.readW W).1 (ing.readT T).1 α s).mp ?_)
        rw [hv3, ← hn.1, ← hn.2]
        exact hcopy
      · exact hbad (Or.inr (Or.inr (Or.inr ⟨by rw [hrev]; exact hn, by rw [hrev]; exact hwir⟩)))
    · exact hbad (Or.inr (Or.inr (Or.inl ⟨by rw [hrev]; exact hv3, hts, by rw [hrev]; exact hw⟩)))
  have hS3 : State₃ y3 ing.I (pins st) (ing.readW W) α (ing.readT T) := by
    by_contra h3
    exact hbad (Or.inr (Or.inl ⟨h3, hS4⟩))
  have hS1 : State₁ (pins st) (ing.readW W) := by
    rcases hS3 with h1 | hcons
    · exact h1
    · by_contra h1
      exact hbad (Or.inl ⟨h1, Or.inr ⟨ing.readT T, hcons⟩⟩)
  exact ing.relation st hy.1 hy.2 _ hS1

end Membership.Soundness

/-- info: 'Membership.Soundness.resolvedClaim_of_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.resolvedClaim_of_input

/-- info: 'Membership.Soundness.claimsOfInput_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.claimsOfInput_spec

/-- info: 'Membership.Soundness.card_bad₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.card_bad₁

/-- info: 'Membership.Soundness.card_bad₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.card_bad₂

/-- info: 'Membership.Soundness.card_bad₃t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.card_bad₃t

/-- info: 'Membership.Soundness.card_bad₃r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.card_bad₃r

/-- info: 'Membership.Soundness.extracts_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.extracts_of

end
