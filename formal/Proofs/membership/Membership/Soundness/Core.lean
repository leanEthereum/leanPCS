module

public import Membership.Soundness.Events

/-!
# Knowledge soundness: the argument off the three events

What the circuit (F0) and the claims (`Membership.Claims`) give, gathered as `Ingredients`: F1's instance `P` with its
index, the readings of `W` and `T` as F1's messages, a witness from cells, (P5z), `Y³ ∉ K`, the claims holding only
if F1's verifier accepts their polynomials (`accepts`), and cells satisfying `P` spelling a witness (`relation`).

The bad sets are F1's: `α` (`bad₁`) and `s` (`bad₂`) whose drawing turns a false state of the round-by-round argument
true (`State₁ … State₄`), at most `E1 ≤ 3 · 2^24 + 4` (`badAlpha`) and `D2 = 2^25` (`badS`) of them; `t` passing the
conic witness claim on a wrong revealed triple (`bad₃t`, at most two, `badT`) and `r` passing the wiring claim on wrong
`next_u, next_v` (`bad₃r`, at most one, `badR`), the two ways F1's verifier accepts at a false `State₄`
(`Rounds.lean`'s step 1). **`extracts_of`**: an accepted traced outcome outside `FrameMismatch`, `PcsBreak` and
`ChainHit` (at these bad sets) is one from which the extractor finds a witness: the claims hold, so F1's verifier
accepts, so each state back to `State₁` holds, which is the relation on the extracted cells.
-/

@[expose] public section

namespace Membership.Soundness

open Spec Spec.Membership Spec.Field
open Membership.F1 (Params Cell Msg₁ Msg₂ Index State₁ State₂ State₃ State₄)
open Membership.Claims (Holds)

/-! ## The frame's bytes -/

theorem take_drop_prefix {L X : Bytes} {n k p : Nat} (hp : p ≤ L.length) (hk : n + k ≤ p) :
    ((L.take p ++ X).drop n).take k = (L.drop n).take k := by
  rw [List.drop_append_of_le_length (by simp; omega), List.take_append_of_le_length (by simp; omega),
    List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

/-- **The PIOP's statement is the frame's**: where the PIOP's input has the contract's length and lengths `32, 64`, the
frame names a resolved claim, whose statement is the one the PIOP parses. -/
theorem resolvedClaim_of_input {data input : Bytes} (h : Spec.Frame.piopInput data = some input)
    (h2 : input.take 2 = [32, 40]) :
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
  have hk : k = 32 ∧ m = 40 := by
    have : (k :: m :: rest).take (2 + k.toNat + m.toNat) = k :: m :: rest.take (k.toNat + m.toNat) := by
      rw [show 2 + k.toNat + m.toNat = (k.toNat + m.toNat) + 1 + 1 by omega]; rfl
    rw [this] at h2
    simpa using h2
  obtain ⟨rfl, rfl⟩ := hk
  have hps : Spec.Frame.proofStart (32 :: 40 :: rest) = some (2 + (32 : UInt8).toNat + (40 : UInt8).toNat) := by
    unfold Spec.Frame.proofStart
    simp only [Bool.and_eq_true, decide_eq_true_eq, hc, and_self, ↓reduceIte]
  refine ⟨_, by rw [Spec.Frame.resolvedClaim, hps]; rfl, ?_⟩
  have hlen := hc.1.2
  have e1 : (32 : UInt8).toNat = 32 := rfl
  have e2 : (40 : UInt8).toNat = 40 := rfl
  simp only [Spec.Frame.statementLen, Spec.Frame.h40Bytes, e1, e2] at hlen
  simp only [Security.Membership.statementOf, parseInput, Statement.mk.injEq, List.headD_cons, e1, e2,
    Spec.Frame.statementLen, Spec.Frame.h40Bytes]
  generalize (32 : UInt8) :: 40 :: rest = L at hlen ⊢
  refine ⟨?_, ?_⟩
  · rw [take_drop_prefix (by omega) (by omega)]
  · rw [take_drop_prefix (by omega) (by omega)]

/-- **What `claimsOfInput` returning claims says**: the input's length and lengths, a well-formed statement, eleven
scalars, the claims `claimsAt` of the challenges and values, `W`'s and `T`'s commitments from the roots' scalars. -/
theorem claimsOfInput_spec {index : Spec.LeanPcs.Commitment} {input : Bytes} {chals : Chals} {cm : Commitments}
    {cl : Claims} (h : claimsOfInput index input chals = some (cm, cl)) :
    input.length = inputLen ∧ input.take 2 = [32, 40] ∧ (parseInput input).1.wellFormed = true ∧
      ∃ w0 w1 wOod t0 t1 tOod x c sum nextU nextV wRoot tRoot,
        (parseInput input).2 = [w0, w1, wOod, t0, t1, tOod, x, c, sum, nextU, nextV] ∧
        claimsAt logRows (parseInput input).1.words chals.1 chals.2.1 chals.2.2.1 chals.2.2.2 x c sum nextU nextV =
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
    {index : Spec.LeanPcs.Commitment} {chals : Chals} {cm : Commitments} {cl : Claims}
    (h : claimsOfInput index input chals = some (cm, cl)) : witnessCommitment data = some cm.witness := by
  obtain ⟨-, -, -, w0, w1, wOod, t0, t1, tOod, x, c, sum, nextU, nextV, wRoot, tRoot, hs, -, hw, -, rfl⟩ :=
    claimsOfInput_spec h
  simp [witnessCommitment, hin, hs, hw]

/-! ## F1's bad sets -/

section Bad

variable {P : Params K} (I : Index P) {Wt Tt : Type} (readW : Wt → Msg₁ P) (readT : Tt → Msg₂ P E)

/-- The revealed values a stream carries: `(X, C, S)`, `next_u`, `next_v`, its scalars `6 … 10`. -/
def revealed (stream : List E) : (Fin 3 → E) × E × E :=
  (![stream.getD 6 0, stream.getD 7 0, stream.getD 8 0], stream.getD 9 0, stream.getD 10 0)

/-- `α` turning `State₁` true, at F1's index `I` and the reading `readW` of `W`'s words (v5g's and v5p's). -/
def bad₁Of (st : Statement) (W : Wt) (α : E) : Prop :=
  ¬ State₁ (F0.stmtOf st) (readW W) ∧ State₂ y3 I (F0.stmtOf st) (readW W) α

/-- `s` turning `State₃` true. -/
def bad₂Of (st : Statement) (W : Wt) (α : E) (T : Tt) (s : E) : Prop :=
  ¬ State₃ y3 I (F0.stmtOf st) (readW W) α (readT T) ∧ State₄ y3 I (F0.stmtOf st) (readW W) α (readT T) s

/-- `t` passing the conic witness claim on a wrong revealed triple. -/
def bad₃tOf (_st : Statement) (W : Wt) (_α : E) (_T : Tt) (s : E) (stream : List E) (t : E) : Prop :=
  Membership.F1.trueTriple (readW W).1 s ≠ (revealed stream).1 ∧ 1 + t + s ≠ 0 ∧
    Membership.F1.wRead (Membership.F1.conicC0 t s) t s (Membership.F1.trueVals (readW W).1 s) =
      Membership.F1.wRead (Membership.F1.conicC0 t s) t s (Membership.F1.expand (revealed stream).1)

/-- `r` passing the wiring claim on wrong `next_u, next_v`. -/
def bad₃rOf (_st : Statement) (_W : Wt) (_α : E) (_T : Tt) (s : E) (stream : List E) (r : E) : Prop :=
  ¬ ((revealed stream).2.1 = (Membership.F1.mapE I.sigmaU).eval s ∧
      (revealed stream).2.2 = (Membership.F1.mapE I.sigmaV).eval s) ∧
    (1 + r) * (Membership.F1.mapE I.sigmaU).eval s + r * (Membership.F1.mapE I.sigmaV).eval s =
      (1 + r) * (revealed stream).2.1 + r * (revealed stream).2.2

open Classical

/-- At most `3 · 2^(n+2) + 4` values of `α` are bad, on `2^n` rows (`E1 ≤ 3 |cells| + 4`). -/
theorem card_bad₁Of_le {n : ℕ} (hR : P.R'.card = 2 ^ n) (p5z : P.P5z) (hY : y3 ∉ Set.range (algebraMap K E))
    (st : Statement) (W : Wt) : (Finset.univ.filter (bad₁Of I readW st W)).card ≤ 3 * 2 ^ (n + 2) + 4 := by
  by_cases h : State₁ (F0.stmtOf st) (readW W)
  · rw [Finset.card_eq_zero.mpr]; · omega
    exact Finset.filter_eq_empty_iff.mpr fun α _ hb ↦ hb.1 h
  · refine (Finset.card_le_card fun α hα ↦ ?_).trans
      ((Membership.F1.card_state₂_le y3 p5z hY I (F0.stmtOf st) (readW W) h).trans ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
      exact hα.2
    · have := Membership.F1.E1_le (P := P)
      rw [Membership.F1.card_cells, hR] at this
      rw [pow_succ, pow_succ]
      omega

/-- At most `2^(n+3)` values of `s` are bad, on `2^n` rows (`D2 = 4 |T'|`). -/
theorem card_bad₂Of_le {n : ℕ} (hR : P.R'.card = 2 ^ n) (st : Statement) (W : Wt) (α : E) (T : Tt) :
    (Finset.univ.filter (bad₂Of I readW readT st W α T)).card ≤ 2 ^ (n + 3) := by
  by_cases h : State₃ y3 I (F0.stmtOf st) (readW W) α (readT T)
  · rw [Finset.card_eq_zero.mpr]; · exact Nat.zero_le _
    exact Finset.filter_eq_empty_iff.mpr fun s _ hb ↦ hb.1 h
  · refine (Finset.card_le_card fun s hs ↦ ?_).trans
      ((Membership.F1.card_state₄_le y3 I (F0.stmtOf st) (readW W) α (readT T) h).trans ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact hs.2
    · unfold Membership.F1.D2
      rw [Membership.F1.card_T', hR, pow_succ, pow_succ, pow_succ]
      omega

/-- At most `badT = 2` values of `t` are bad. -/
theorem card_bad₃tOf_le (st : Statement) (W : Wt) (α : E) (T : Tt) (s : E) (stream : List E) :
    (Finset.univ.filter (bad₃tOf readW st W α T s stream)).card ≤ Security.Membership.badT := by
  by_cases hv : Membership.F1.trueTriple (readW W).1 s = (revealed stream).1
  · rw [Finset.card_eq_zero.mpr]; · norm_num
    exact Finset.filter_eq_empty_iff.mpr fun t _ hb ↦ hb.1 hv
  · have hxy : Membership.F1.trueVals (readW W).1 s 0 ≠ Membership.F1.expand (revealed stream).1 0 ∨
        Membership.F1.trueVals (readW W).1 s 1 + Membership.F1.trueVals (readW W).1 s 2 ≠
          Membership.F1.expand (revealed stream).1 1 + Membership.F1.expand (revealed stream).1 2 ∨
        Membership.F1.trueVals (readW W).1 s 3 ≠ Membership.F1.expand (revealed stream).1 3 := by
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

/-- At most `badR = 1` value of `r` is bad. -/
theorem card_bad₃rOf_le (st : Statement) (W : Wt) (α : E) (T : Tt) (s : E) (stream : List E) :
    (Finset.univ.filter (bad₃rOf I st W α T s stream)).card ≤ Security.Membership.badR := by
  by_cases hn : (revealed stream).2.1 = (Membership.F1.mapE I.sigmaU).eval s ∧
      (revealed stream).2.2 = (Membership.F1.mapE I.sigmaV).eval s
  · rw [Finset.card_eq_zero.mpr]; · norm_num
    exact Finset.filter_eq_empty_iff.mpr fun r _ hb ↦ hb.1 hn
  · refine (Finset.card_le_card fun r hr ↦ ?_).trans (Membership.F1.card_wiring_le _ _ _ _ hn)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact hr.2

/-- **F1's verifier accepting off the bad sets gives `State₁`**: on the revealed values `X, C, S, next_u, next_v` of
the stream, each state back to `State₁` holds (`Rounds.lean`'s steps). -/
theorem state₁_of_accepts {st : Statement} {W : Wt} {T : Tt} {α s t r x c sum nU nV : E} {stream : List E}
    (hacc : Membership.F1.Accepts y3 I (F0.stmtOf st) (readW W).1 (readT T).1 α s ![x, c, sum] nU nV t r)
    (hbad : ¬ (bad₁Of I readW st W α ∨ bad₂Of I readW readT st W α T s ∨ bad₃tOf readW st W α T s stream t ∨
      bad₃rOf I st W α T s stream r))
    (hrev : revealed stream = (![x, c, sum], nU, nV)) : State₁ (F0.stmtOf st) (readW W) := by
  have hS4 : State₄ y3 I (F0.stmtOf st) (readW W) α (readT T) s := by
    by_contra h4
    have hc5 : ¬ Membership.F1.ConsistentAt y3 I (F0.stmtOf st) (readW W).1 (readT T).1 α s :=
      fun h' ↦ h4 (Or.inr h')
    obtain ⟨⟨hts, hw⟩, hwir, hcopy⟩ := hacc
    by_cases hv3 : Membership.F1.trueTriple (readW W).1 s = ![x, c, sum]
    · by_cases hn : nU = (Membership.F1.mapE I.sigmaU).eval s ∧ nV = (Membership.F1.mapE I.sigmaV).eval s
      · refine hc5 ((Membership.F1.copyCheck_true y3 I (F0.stmtOf st) (readW W).1 (readT T).1 α s).mp ?_)
        rw [hv3, ← hn.1, ← hn.2]
        exact hcopy
      · exact hbad (Or.inr (Or.inr (Or.inr ⟨by rw [hrev]; exact hn, by rw [hrev]; exact hwir⟩)))
    · exact hbad (Or.inr (Or.inr (Or.inl ⟨by rw [hrev]; exact hv3, hts, by rw [hrev]; exact hw⟩)))
  have hS3 : State₃ y3 I (F0.stmtOf st) (readW W) α (readT T) := by
    by_contra h3
    exact hbad (Or.inr (Or.inl ⟨h3, hS4⟩))
  rcases hS3 with h1 | hcons
  · exact h1
  · by_contra h1
    exact hbad (Or.inl ⟨h1, Or.inr ⟨readT T, hcons⟩⟩)

end Bad

/-! ## The ingredients -/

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
    claimsAt logRows st.words α s t r x c sum nU nV = some cl → Holds W cl.witness → Holds (indexWords ()) cl.wiring →
      Holds T cl.copy →
        Membership.F1.Accepts y3 I (F0.stmtOf st) (readW W).1 (readT T).1 α s ![x, c, sum] nU nV t r
  /-- Cells satisfying `P` at a statement's pins spell a witness of the statement. -/
  relation : ∀ st : Statement, st.msg.length = 40 → ∀ w, P.Sat (F0.stmtOf st) w →
    Relation st (witnessOf w)

variable (ing : Ingredients)

/-- The extractor's decoding: the cells of `W`'s first message, then a witness. -/
noncomputable def Ingredients.decode (W : WWords) : Witness :=
  ing.witnessOf (Membership.F1.cells ing.P (ing.readW W).1)

/-! ## The bad sets -/

/-- F1's bad sets at the ingredients' index and readings (`bad₁Of` to `bad₃rOf`). -/
abbrev bad₁ : Statement → WWords → E → Prop := bad₁Of ing.I ing.readW
abbrev bad₂ : Statement → WWords → E → TWords → E → Prop := bad₂Of ing.I ing.readW ing.readT
abbrev bad₃t : Statement → WWords → E → TWords → E → List E → E → Prop := bad₃tOf ing.readW
abbrev bad₃r : Statement → WWords → E → TWords → E → List E → E → Prop := bad₃rOf ing.I

open Classical in
/-- At most `badAlpha = 3 · 2^24 + 4` values of `α` are bad. -/
theorem card_bad₁ (st : Statement) (W : WWords) :
    (Finset.univ.filter (bad₁ ing st W)).card ≤ Security.Membership.badAlpha :=
  card_bad₁Of_le ing.I ing.readW ing.hR ing.p5z ing.hY st W

open Classical in
/-- At most `badS = 2^25` values of `s` are bad. -/
theorem card_bad₂ (st : Statement) (W : WWords) (α : E) (T : TWords) :
    (Finset.univ.filter (bad₂ ing st W α T)).card ≤ Security.Membership.badS :=
  card_bad₂Of_le ing.I ing.readW ing.readT ing.hR st W α T

open Classical in
/-- At most `badT = 2` values of `t` are bad. -/
theorem card_bad₃t (st : Statement) (W : WWords) (α : E) (T : TWords) (s : E) (stream : List E) :
    (Finset.univ.filter (bad₃t ing st W α T s stream)).card ≤ Security.Membership.badT :=
  card_bad₃tOf_le ing.readW st W α T s stream

open Classical in
/-- At most `badR = 1` value of `r` is bad. -/
theorem card_bad₃r (st : Statement) (W : WWords) (α : E) (T : TWords) (s : E) (stream : List E) :
    (Finset.univ.filter (bad₃r ing st W α T s stream)).card ≤ Security.Membership.badR :=
  card_bad₃rOf_le ing.I st W α T s stream

variable (pcsExt : Security.LeanPcs.CommitmentExtractor)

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
  have hy : st.msg.length = 40 := by
    simp only [Statement.wellFormed, Bool.and_eq_true, beq_iff_eq] at hwf
    exact hwf.1.1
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
  exact ing.relation st hy _ (state₁_of_accepts ing.I ing.readW ing.readT hacc5 hbad hrev)

end Membership.Soundness

end
