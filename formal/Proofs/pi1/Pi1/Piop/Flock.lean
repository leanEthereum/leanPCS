-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from
-- b928045d:formal/legacy/UniKeccakSound/UniKeccakSound/FlockInterfaceK.lean (`KFlockSound`), `Flock/RoundByRound.lean`
-- (`ofFamilyK`) and `Flock/Instance.lean` (`kFlockSoundRec3`), without the code-level link (`link`: π1's verifier is
-- `Spec.Pi1`'s, its link `Pi1.Sound.Code`'s).
module

public import Pi1.Flock.Keccak.Instance

@[expose] public section

/-!
# Flock's rounds on the Keccak-f block, round by round

`KFlockRbr F κ`: Flock's front as a chain program (`prog`: no root, no tail; its one zero the structured terminal's),
round-by-round sound from `KFlockHolds F κ` to its ring claim (`S`, `err`, `S_nil`, `step`, `finish`), on `q_flock` of
`2^(11 + κ)` cells. **`kFlockRbr3 F hT κ`**: π1-rec3's Flock program `kProg3 κ` with the bad family `kBad3 F κ` of
sizes `dBound3K κ`, given the structured terminal (`TerminalSpecK F`); round `j`'s error is
`Σ_{i ≤ ns_j} dBound3K κ j i / |E|` (`kFlockRbr3_err`).
-/

namespace Pi1.Piop

open UniSound hiding rd
open UniStatement LeanVM.Parameters LeanVM.Protocol Finset UniKeccakSound UniKeccakSound.KF
open scoped ENNReal

/-- **Flock's front on the Keccak-f block, round by round.** -/
structure KFlockRbr (F : KeccakVm.KeccakFlockSpec) (κ : ℕ) where
  /-- Flock's front as a chain program: its rounds, its zero (the structured terminal), its result. -/
  prog : ChainProg (List E × Flock.End)
  /-- Flock's state after its completed rounds `done`, for the column `qf`. -/
  S : Column (KeccakVm.kWords + κ) → Done → Prop
  /-- Round `j`'s error. -/
  err : ℕ → ℝ≥0∞
  /-- At the start the state holds only if the column satisfies Flock's predicate. -/
  S_nil : ∀ qf, S qf [] → KFlockHolds F κ qf
  /-- **Round by round**: round `j`'s challenges turn the state from false to true with probability at most
  `err j`. -/
  step : ∀ (j : ℕ) (hj : j < prog.rounds.length) (qf : Column (KeccakVm.kWords + κ))
    (done : Done) (msg : UMsg), DoneFits (prog.rounds.take j) done →
      msg.Fits (prog.rounds[j]'hj) →
        Pr{let c ← Compose.draws E ((prog.rounds[j]'hj).ns + 1)}[
          ¬ S qf done ∧ S qf (done ++ [(msg, c)])] ≤ err j
  /-- **At the end**: on a completed transcript whose zeros vanish, the ring switch's claim makes the state hold. -/
  finish : ∀ (qf : Column (KeccakVm.kWords + κ)) (done : Done), DoneFits prog.rounds done →
    prog.ZerosVanish done [] → FlockEndHoldsK qf (prog.out done []) → S qf done

variable {κ : ℕ}

/-- **The interface from a bad family that catches.** -/
noncomputable def ofFamily (F : KeccakVm.KeccakFlockSpec) (P : ChainProg (List E × UniStatement.Flock.End))
    (B : KBadFamily κ) (d : ℕ → ℕ → ℕ) (hB : ∀ qf done msg pre, (B qf done msg pre).card ≤ d done.length pre.length)
    (hcatch : CatchesK F P B) : KFlockRbr F κ where
  prog := P
  S := stateOfK F B
  err j := ((∑ i ∈ range ((((P.rounds[j]?).map (·.ns)).getD 0) + 1), d j i : ℕ) : ℝ≥0∞) /
    (Fintype.card E : ℝ≥0∞)
  S_nil := stateOfK_nil F B
  step j hj qf done msg hfit _ := by
    have hlen : done.length = j := by
      rw [FlockSound.Uni.doneFits_length hfit, List.length_take]
      omega
    have h := step_leK F B d hB qf done msg (P.rounds[j]'hj).ns
    rw [hlen] at h
    simpa [List.getElem?_eq_getElem hj] using h
  finish qf done hfit hz hend := hcatch qf done hfit hz hend

/-- **π1-rec3's Flock front on the Keccak-f block**, from its structured terminal. -/
noncomputable def kFlockRbr3 (F : KeccakVm.KeccakFlockSpec) (hT : TerminalSpecK F) (κ : ℕ) : KFlockRbr F κ :=
  ofFamily F (kProg3 κ) (kBad3 F κ) (dBound3K κ) (card_kBad3 F κ) (catches3K F hT)

theorem kFlockRbr3_prog (F : KeccakVm.KeccakFlockSpec) (hT : TerminalSpecK F) (κ : ℕ) :
    (kFlockRbr3 F hT κ).prog = kProg3 κ := rfl

theorem kFlockRbr3_S (F : KeccakVm.KeccakFlockSpec) (hT : TerminalSpecK F) (κ : ℕ) :
    (kFlockRbr3 F hT κ).S = stateOfK F (kBad3 F κ) := rfl

/-- **Its rounds' errors**, by the family's sizes. -/
theorem kFlockRbr3_err (F : KeccakVm.KeccakFlockSpec) (hT : TerminalSpecK F) (κ j : ℕ) :
    (kFlockRbr3 F hT κ).err j =
      ((∑ i ∈ range (((((kProg3 κ).rounds[j]?).map (·.ns)).getD 0) + 1), dBound3K κ j i : ℕ) : ℝ≥0∞) /
        (Fintype.card E : ℝ≥0∞) := rfl

theorem length_kProg3_rounds (κ : ℕ) : (kProg3 κ).rounds.length = 29 + κ := length_kRounds κ _

end Pi1.Piop

end

/-- info: 'Pi1.Piop.kFlockRbr3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Piop.kFlockRbr3
