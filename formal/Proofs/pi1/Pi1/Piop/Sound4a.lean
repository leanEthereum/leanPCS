-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Piop.Op4
public import Pi1.Rounds.Draws

@[expose] public section

/-!
# π1-rec4's states, and its rounds but `C2`'s and the values'

**The states** (`uniSK4`) are π1-rec3's (`uniSK3`, for Flock's front on the Keccak-f block `kFlockRbr3 F hT κ` and the
identity model `I : UniIdsK3`) on the transcript read as π1-rec3's (`opT`), except after `C2`'s round, where no
π1-rec3 state exists (the map half drawn): there (`c2St`) Flock's front is done and its structured terminal zero, and
either `t` is a root of the merge polynomial, or Flock's state holds with `f_0 … f_3` and the identities vanish at
`t` for some values and some `f_4, f_5`. **The errors** (`uniErrK4`): round `0` the bus's and Flock's first
round's; Flock's and the batch's π1-rec3's; `C2`'s and the values' in `Pi1.Piop.Sound4b`.
-/

namespace Pi1.Piop

open LeanVM.Parameters Pi1.Rounds Pi1.Flock Finset LeanPcs.Field
open Pi1.Flock.Keccak (stateOfK kBad3 HitInK HitRoundK dBound3K)
open scoped ENNReal
open Pi1.Rounds (prEvent_draws_take prEvent_draws_drop prEvent_draws_fubini)

section Hit

variable {F : KeccakVm.KeccakFlockSpec} {κ : ℕ} (B : Keccak.KBadFamily κ)
  (qf : LeanVM.Protocol.Column (KeccakVm.kWords + κ))

theorem hitInK_of_round (done : Done) (msg : UMsg) (c : List E) (h : HitRoundK B qf done msg c) :
    HitInK B qf (done ++ [(msg, c)]) := by
  unfold HitInK
  split
  · simp_all
  · refine ⟨done.length, by simp, ?_⟩
    rw [List.take_left' rfl, List.getElem_append_right (le_refl _)]
    simpa using h

theorem hitInK_of_prefix (done : Done) (x : UMsg × List E) (h : HitInK B qf done) :
    HitInK B qf (done ++ [x]) := by
  have h' : ∃ j, ∃ hj : j < done.length, HitRoundK B qf (done.take j) (done[j]'hj).1 (done[j]'hj).2 := by
    unfold HitInK at h
    split at h
    · exact h.elim
    · exact h
  obtain ⟨j, hj, hr⟩ := h'
  unfold HitInK
  split
  · simp_all
  · refine ⟨j, by simp; omega, ?_⟩
    rw [List.take_append_of_le_length hj.le, List.getElem_append_left hj]
    exact hr

/-- **A round extended**: a hit in it is a hit in its first challenges or in the new ones, after them. -/
theorem hitRound_append (done : Done) (msg : UMsg) (fs y : List E) (h : HitRoundK B qf done msg (fs ++ y)) :
    HitRoundK B qf done msg fs ∨ ∃ i < y.length, y.getD i 0 ∈ B qf done msg (fs ++ y.take i) := by
  obtain ⟨i, hi, hm⟩ := h
  by_cases hlt : i < fs.length
  · left
    refine ⟨i, hlt, ?_⟩
    rwa [List.getD_append _ _ _ _ hlt, List.take_append_of_le_length hlt.le] at hm
  · right
    simp only [List.length_append] at hi
    refine ⟨i - fs.length, by omega, ?_⟩
    rw [List.getD_append_right _ _ _ _ (by omega), List.take_append, List.take_of_length_le (by omega)] at hm
    exact hm

/-- A state turned true by further challenges has one of them in its bad set. -/
theorem state_extend {done : Done} {msg : UMsg} {fs : List E} {y : List E}
    (hn : ¬ stateOfK F B qf (done ++ [(msg, fs)])) (h : stateOfK F B qf (done ++ [(msg, fs ++ y)])) :
    ∃ i < y.length, y.getD i 0 ∈ B qf done msg (fs ++ y.take i) := by
  simp only [Keccak.stateOfK, not_or] at hn
  rcases h with h | h
  · exact absurd h hn.1
  rcases Keccak.hitInK_append B qf done msg _ h with h | h
  · exact absurd (hitInK_of_prefix B qf done _ h) hn.2
  rcases hitRound_append B qf done msg fs y h with h | h
  · exact absurd (hitInK_of_round B qf done msg fs h) hn.2
  · exact h

/-- A round with no challenge cannot turn the state true. -/
theorem state_of_empty {done : Done} {msg : UMsg} (h : stateOfK F B qf (done ++ [(msg, [])])) :
    stateOfK F B qf done := by
  rcases h with h | h
  · exact Or.inl h
  rcases Keccak.hitInK_append B qf done msg [] h with h | h
  · exact Or.inr h
  · obtain ⟨i, hi, -⟩ := h
    simp at hi

end Hit

/-! ## The states -/

section States

variable {F : KeccakVm.KeccakFlockSpec} {St : Type} {rel : St → Stk → Prop} {κ : ℕ} (hT : Keccak.TerminalSpecK F)
  {np : ℕ}
  (I : UniIdsK3 F rel (kFlockRbr3 F hT κ) np) (BR : PairBatch np)

theorem nF3 : (kFlockRbr3 F hT κ).prog.rounds.length = 29 + κ := Keccak.length_kRounds κ _

/-- **The state after `C2`'s round**: `C1`'s and `C2`'s candidates, Flock's front done and its structured terminal
zero, and either `t` a root of the merge polynomial, or Flock's state with `f_0 … f_3` and the identities vanishing
at `t` for some values and some further map. -/
def c2St (s : St) (q : Op Stk) : Prop :=
  ∃ c1, (rd q 0).1.1 = some c1 ∧ ∃ c2, (rd q (flockEnd κ)).1.1 = some c2 ∧
    DoneFits (Keccak.kRoundsPre κ Keccak.r0Rec3) (vFrontO κ q) ∧ ((rd q (flockEnd κ)).1.2.take 64).length = 64 ∧
    Keccak.kTerm κ (Keccak.sampRec3 κ) (vFrontO κ q) ((rd q (flockEnd κ)).1.2.take 64) = 0 ∧
    ((I.zb (vFrontO κ q ++ [((none, (rd q (flockEnd κ)).1.2.take 64), (rd q (flockEnd κ)).2.drop 1)])).eval
        ((rd q (flockEnd κ)).2.headD 0) = 0 ∨
      (stateOfK F (kBad3 F κ) (I.qf c1)
          (vFrontO κ q ++ [((none, (rd q (flockEnd κ)).1.2.take 64), (rd q (flockEnd κ)).2.drop 1)]) ∧
        ∃ vals g, ∀ d ∈ I.diffs s c1 ((rd q 0).2.take 3)
          (vFrontO κ q ++ [((none, (rd q (flockEnd κ)).1.2.take 64), (rd q (flockEnd κ)).2.drop 1 ++ g)]) c2
          ((rd q (flockEnd κ)).2.headD 0) vals, ∀ x ∈ d, x = 0))

/-- **The state after the opened rounds `q`**: π1-rec3's on `q` read as π1-rec3's, but after `C2`'s round. -/
def uniSK4 (s : St) (q : Op Stk) : Prop :=
  if q.length = 29 + κ then c2St hT I s q else uniSK3 (kFlockRbr3 F hT κ) I BR s (opT κ q)

/-- **The state before a round's challenges**: before round `0`, the relation of `C1`'s candidate; before `C2`'s
round's, the identities as polynomials for `C2`'s candidate, Flock's state on its front, its front done and its
terminal zero; else the state after the rounds before. -/
def uniPreK4 (s : St) (p : Op Stk) (m : Option Stk × List E) : Prop :=
  if p.length = 0 then ∃ c, m.1 = some c ∧ rel s c
  else if p.length = flockEnd κ then ∃ c1 c2, (rd p 0).1.1 = some c1 ∧ m.1 = some c2 ∧
      (∀ P ∈ I.polys s c1 ((rd p 0).2.take 3) (vFrontO κ p ++ [((none, m.2.take 64), [])]) c2, P = 0) ∧
      stateOfK F (kBad3 F κ) (I.qf c1) (vFrontO κ p) ∧
        DoneFits (Keccak.kRoundsPre κ Keccak.r0Rec3) (vFrontO κ p) ∧
      (m.2.take 64).length = 64 ∧ Keccak.kTerm κ (Keccak.sampRec3 κ) (vFrontO κ p) (m.2.take 64) = 0
  else uniSK4 hT I BR s p

/-- **The state after a round's challenges.** -/
def uniPostK4 (s : St) (p : Op Stk) (m : Option Stk × List E) (c : List E) : Prop :=
  uniSK4 hT I BR s (p ++ [(m, c)])

/-- **The rounds' errors.** -/
noncomputable def uniErrK4 (j : ℕ) : ℝ≥0∞ :=
  if j = 0 then I.errMain + (kFlockRbr3 F hT κ).err 0
  else if j ≤ 27 + κ then (kFlockRbr3 F hT κ).err j
  else if j = flockEnd κ then
    ((I.degSum + I.degBad : ℕ) : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞) + ((60 : ℕ) : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞)
  else if j = 29 + κ then
    ((I.nRel - 1 + (3 - 1) : ℕ) : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞) + ((30 : ℕ) : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞)
  else if j < 30 + κ + np then BR.errPair else BR.errLast

/-- Except after `C2`'s round, `uniSK4` is `uniSK3` on the opened transcript `opT`. -/
theorem uniSK4_ne (s : St) (q : Op Stk) (h : q.length ≠ 29 + κ) :
    uniSK4 hT I BR s q = uniSK3 (kFlockRbr3 F hT κ) I BR s (opT κ q) := by
  unfold uniSK4
  rw [ite_eq_right h]

/-- Except at rounds `0` and `28 + κ`, `uniPreK4` is `uniSK4`. -/
theorem uniPreK4_ne (s : St) (p : Op Stk) (m : Option Stk × List E) (h0 : p.length ≠ 0)
    (h1 : p.length ≠ flockEnd κ) : uniPreK4 hT I BR s p m = uniSK4 hT I BR s p := by
  unfold uniPreK4
  rw [ite_eq_right h0, ite_eq_right h1]

/-- Past `28 + κ` rounds, appending a round keeps `vFrontO`. -/
theorem vFrontO_append (p : Op Stk) (x : (Option Stk × List E) × List E) (h : flockEnd κ ≤ p.length) :
    vFrontO κ (p ++ [x]) = vFrontO κ p := by
  have hr : rd (p ++ [x]) 0 = rd p 0 := rd_append_lt _ _ 0 (by omega)
  unfold vFrontO
  rw [hr, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

/-- `uniSK3` at a transcript of at most `nF + 1` rounds. -/
theorem uniSK3_le (s : St) (q : Op Stk) (hq : q.length ≤ 30 + κ) :
    uniSK3 (kFlockRbr3 F hT κ) I BR s q ↔ ∃ c1, (rd q 0).1.1 = some c1 ∧
      I.MainOK s c1 (rd q 0).2 ∧
      DoneFits ((kFlockRbr3 F hT κ).prog.rounds.take (q.length - 1)) (fdOf (29 + κ) q) ∧
      (kFlockRbr3 F hT κ).S (I.qf c1) (fdOf (29 + κ) q) := by
  unfold uniSK3
  rw [nF3 hT]
  refine exists_congr fun c1 => and_congr_right fun _ => ?_
  rw [ite_eq_left (by omega)]

/-- `uniSK3` at a transcript past the values' round. -/
theorem uniSK3_ge (s : St) (q : Op Stk) (hq : 32 + κ ≤ q.length) :
    uniSK3 (kFlockRbr3 F hT κ) I BR s q ↔ ∃ c1, (rd q 0).1.1 = some c1 ∧
      ∃ c2, (rd q (30 + κ)).1.1 = some c2 ∧ FlockDoneK3 (kFlockRbr3 F hT κ) (fdOf (29 + κ) q) ∧
      (kFlockRbr3 F hT κ).prog.ZerosVanish (fdOf (29 + κ) q) [] ∧
      ((I.zb (fdOf (29 + κ) q)).eval ((rd q (30 + κ)).2.headD 0) = 0 ∨
        BR.St (I.prod s c1 (rd q 0).2 (fdOf (29 + κ) q) c2 ((rd q (30 + κ)).2.headD 0)
            (rd q (31 + κ)).1.2 ((rd q (31 + κ)).2.headD 0) ((rd q (31 + κ)).2.getD 1 0))
          (I.target s c1 (rd q 0).2 (fdOf (29 + κ) q) c2 ((rd q (30 + κ)).2.headD 0)
            (rd q (31 + κ)).1.2 ((rd q (31 + κ)).2.headD 0) ((rd q (31 + κ)).2.getD 1 0))
          (brOf (29 + κ) q)) := by
  unfold uniSK3
  rw [nF3 hT]
  refine exists_congr fun c1 => and_congr_right fun _ => ?_
  rw [ite_eq_right (by omega)]
  refine exists_congr fun c2 => ?_
  rw [show 29 + κ + 1 = 30 + κ by omega, show 29 + κ + 2 = 31 + κ by omega, ite_eq_right (by omega)]

/-! ## Draws of one -/

theorem prEvent_draws_one (Q : List E → Prop) :
    Pr{let y ← Pi1.Rounds.draws E 1}[Q [y.headD 0]] = Pr{let y ← Pi1.Rounds.draws E 1}[Q y] := by
  simp [Pi1.Rounds.draws]

theorem getD_three (c : List E) : c.getD 3 0 = (c.drop 3).headD 0 := by
  rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩ <;> rfl

/-! ## The rounds' soundness -/

section Sound

variable (hzb : ∀ (fd : Done) (x y : UMsg × List E), fd.length = flockEnd κ → I.zb (fd ++ [x]) = I.zb (fd ++ [y]))
  (hpolys : ∀ (s : St) (c1 : Stk) (ch : List E) (fd : Done) (x y : UMsg × List E) (c2 : Stk),
    fd.length = flockEnd κ → I.polys s c1 ch (fd ++ [x]) c2 = I.polys s c1 ch (fd ++ [y]) c2)

/-- **Round `0`**: the bus at `c, β, γ` (`mainSound`) and Flock's first challenge `c'` (its first round's bad set). -/
theorem uniSoundK4_zero (s : St) (m : Option Stk × List E) :
    Pr{let c ← Pi1.Rounds.draws E (3 + 1)}[¬ uniPreK4 hT I BR s [] m ∧ uniPostK4 hT I BR s [] m c] ≤
      I.errMain + (kFlockRbr3 F hT κ).err 0 := by
  have hpre : uniPreK4 hT I BR s [] m = ∃ c, m.1 = some c ∧ rel s c := by
    unfold uniPreK4
    rw [ite_eq_left (List.length_nil : ([] : Op Stk).length = 0)]
  have hpost : ∀ c : List E, uniPostK4 hT I BR s [] m c ↔ ∃ c1, m.1 = some c1 ∧ I.MainOK s c1 (c.take 3) ∧
      DoneFits ((kFlockRbr3 F hT κ).prog.rounds.take 1) [((none, []), [c.getD 3 0])] ∧
      (kFlockRbr3 F hT κ).S (I.qf c1) [((none, []), [c.getD 3 0])] := by
    intro c
    unfold uniPostK4
    rw [uniSK4_ne hT I BR s _ (by simp; omega),
        uniSK3_le hT I BR s _ (by rw [length_opT_le _ (by simp) (by simp; omega)]; simp; omega),
      length_opT_le _ (by simp) (by simp; omega), fdOf_opT_le _ (by simp) (by simp; omega), rd_opT_zero]
    simp [r0Op, rd, vFrontO]
  rcases hm : m.1 with _ | c1
  · refine prEvent_le_of_forall_not _ _ _ fun c ⟨_, hp⟩ => ?_
    obtain ⟨c1, h1, -⟩ := (hpost c).mp hp
    rw [hm] at h1
    cases h1
  have hb1 :
      Pr{let c ← Pi1.Rounds.draws E (3 + 1)}[¬ I.MainHolds s c1 ∧ I.MainOK s c1 (c.take 3)] ≤ I.errMain := by
    rw [prEvent_draws_take 3 1 (fun x => ¬ I.MainHolds s c1 ∧ I.MainOK s c1 x)]
    exact I.mainSound s c1
  have hb2 : Pr{let c ← Pi1.Rounds.draws E (3 + 1)}[¬ (kFlockRbr3 F hT κ).S (I.qf c1) [] ∧
      (kFlockRbr3 F hT κ).S (I.qf c1) [((none, []), [c.getD 3 0])]] ≤
        (kFlockRbr3 F hT κ).err 0 := by
    simp only [getD_three]
    rw [prEvent_draws_drop 3 1 (fun y => ¬ (kFlockRbr3 F hT κ).S (I.qf c1) [] ∧
      (kFlockRbr3 F hT κ).S (I.qf c1) [((none, []), [y.headD 0])]),
      prEvent_draws_one (fun y => ¬ (kFlockRbr3 F hT κ).S (I.qf c1) [] ∧
        (kFlockRbr3 F hT κ).S (I.qf c1) [((none, []), y)])]
    have h := (kFlockRbr3 F hT κ).step 0 (by rw [nF3 hT]; omega) (I.qf c1) [] (none, [])
      (by simp [DoneFits]) (by simp [UMsg.Fits, kFlockRbr3, ofFamily, Keccak.kProg3, Keccak.kProgWith,
        Keccak.kRounds, Keccak.kRoundsPre])
    simpa [kFlockRbr3, ofFamily, Keccak.kProg3, Keccak.kProgWith, Keccak.kRounds, Keccak.kRoundsPre] using h
  refine (prEvent_mono _ _ _ fun c ⟨hn, hp⟩ => ?_).trans ((prEvent_or_le _ _ _).trans (add_le_add hb1 hb2))
  obtain ⟨c1', h1, hOK, -, hS⟩ := (hpost c).mp hp
  rw [hm] at h1
  cases h1
  rw [hpre] at hn
  by_cases hmain : I.MainHolds s c1
  · right
    refine ⟨fun hS0 => hn ⟨c1, hm, I.rel_of s c1 hmain ((kFlockRbr3 F hT κ).S_nil _ hS0)⟩, hS⟩
  · exact Or.inl ⟨hmain, hOK⟩

/-- **Flock's round `j`** (`1 ≤ j ≤ 27 + κ`): π1-rec3's Flock round `j` on `opT`. -/
theorem uniSoundK4_mid (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ 27 + κ) (s : St) (p : Op Stk) (hp : p.length = j)
    (m : Option Stk × List E) :
    Pr{let c ← Pi1.Rounds.draws E (((kFlockRbr3 F hT κ).prog.rounds[j]'(by rw [nF3 hT]; omega)).ns + 1)}[
      ¬ uniPreK4 hT I BR s p m ∧ uniPostK4 hT I BR s p m c] ≤ (kFlockRbr3 F hT κ).err j := by
  rw [uniPreK4_ne hT I BR s p m (by omega) (by omega), uniSK4_ne hT I BR s p (by omega)]
  have hpost : ∀ c, uniPostK4 hT I BR s p m c =
      uniSK3 (kFlockRbr3 F hT κ) I BR s (opT κ p ++ [(m, c)]) := fun c => by
    unfold uniPostK4
    rw [uniSK4_ne hT I BR s _ (by simp; omega), opT_append_le _ _ (by omega) (by omega)]
  simp only [hpost]
  have hl : (opT κ p).length = j + 1 := by rw [length_opT_le p (by omega) (by omega), hp]
  have h := uniSoundK3_flock (kFlockRbr3 F hT κ) I BR (j + 1) (by omega) (by rw [nF3 hT]; omega) s
    (opT κ p) hl m
  rw [uniPreK3_ne (kFlockRbr3 F hT κ) I BR s (opT κ p) m (by omega) (by rw [nF3 hT]; omega)] at h
  simpa [uniPostK3] using h

/-- **A round of the batch** (`30 + κ ≤ j ≤ 30 + κ + np`): π1-rec3's on `opT`. -/
theorem uniSoundK4_batch (j : ℕ) (h1 : 30 + κ ≤ j) (h2 : j ≤ 30 + κ + np) (s : St) (p : Op Stk)
    (hp : p.length = j) (m : Option Stk × List E) :
    Pr{let c ← Pi1.Rounds.draws E 1}[¬ uniPreK4 hT I BR s p m ∧ uniPostK4 hT I BR s p m c] ≤
      if j < 30 + κ + np then BR.errPair else BR.errLast := by
  rw [uniPreK4_ne hT I BR s p m (by omega) (by omega), uniSK4_ne hT I BR s p (by omega)]
  have hpost : ∀ c, uniPostK4 hT I BR s p m c =
      uniSK3 (kFlockRbr3 F hT κ) I BR s (opT κ p ++ [(m, c)]) := fun c => by
    unfold uniPostK4
    rw [uniSK4_ne hT I BR s _ (by simp; omega), opT_append_ge _ _ (by omega)]
  simp only [hpost]
  have hl : (opT κ p).length = j + 2 := by rw [length_opT_ge p (by omega), hp]
  have h := uniSoundK3_batch (kFlockRbr3 F hT κ) I BR (j + 2) (by rw [nF3 hT]; omega)
    (by rw [nF3 hT]; omega) s (opT κ p) hl m
  rw [uniPreK3_ne (kFlockRbr3 F hT κ) I BR s (opT κ p) m (by omega) (by rw [nF3 hT]; omega)] at h
  have hif : (if j + 2 < (kFlockRbr3 F hT κ).prog.rounds.length + 3 + np then BR.errPair
      else BR.errLast) = if j < 30 + κ + np then BR.errPair else BR.errLast := by
    rw [nF3 hT]
    by_cases hj : j < 30 + κ + np
    · rw [ite_eq_left hj, ite_eq_left (by omega)]
    · rw [ite_eq_right hj, ite_eq_right (by omega)]
  rw [hif] at h
  simpa [uniPostK3] using h

/-- Every bad set size of `dBound3K` after round `0` is at most `15`. -/
theorem dBound3K_le_15 (j i : ℕ) (hj : j ≠ 0) : dBound3K κ j i ≤ 15 := by
  unfold dBound3K
  rw [ite_eq_right hj]
  exact Keccak.dBoundK_le κ j i

/-- The last round of a fitting transcript fits the last round's specification. -/
theorem doneFits_last : ∀ (rs : List RoundSpec) (r : RoundSpec) (d : Done) (x : UMsg × List E),
    DoneFits (rs ++ [r]) (d ++ [x]) → x.1.Fits r ∧ x.2.length = r.ns + 1
  | [], r, [], x, h => ⟨h.1, h.2.1⟩
  | _ :: rs, r, _ :: d, x, h => doneFits_last rs r d x h.2.2
  | [], _, _ :: d, _, h => by
    rcases d with _ | ⟨y, d⟩ <;> exact h.2.2.elim
  | _ :: rs, _, [], _, h => by
    rcases rs with _ | ⟨y, rs⟩ <;> exact h.2.2.elim

end Sound

end States

end Pi1.Piop

end
