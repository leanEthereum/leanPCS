-- Ported from b928045d:formal/legacy/Compose/Compose/ListChainK.lean (`RoundSpec`, `draws`, `Opened`, `Piop.LostWon`,
-- `Piop.exists_bad`, `Piop.exists_bad_of_lostWon`), b928045d:formal/legacy/UniSound/UniSound/Piop.lean (`RbrPiop`, `Op`)
-- and b928045d:formal/legacy/UniSound/UniSound/Prog.lean (`UMsg`, `Done`, `UMsg.Fits`, `DoneFits`): leanVM module style.
-- The legacy `Compose.Piop` was stated over a chain's specification (`ChainSpec`: the legacy Fiat–Shamir chain's
-- encoding), of which it read only the rounds; here the round-by-round notions take the rounds alone
-- (`RbrPiop`), and the lemmas on them are `Compose.Piop`'s, unchanged. The Fiat–Shamir chains of the legacy
-- files (`Compose.ListChainK`, `ChainProg`) are not ported. Their origin, as the legacy headers gave it:
-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import KeccakVmProofs.UniStatement.Basic
public import LeanVM.Protocol.FieldOracle

@[expose] public section

/-!
# Round-by-round soundness on a list of rounds

A protocol's **rounds** (`Compose.RoundSpec`): in each, the prover sends a root (two scalars) if the round has one,
then `nv` values; the verifier then draws `ns + 1` challenges. An **opened transcript** (`Compose.Opened`) holds,
round by round, the opened message (the root's candidate, a table the root may stand for, and the values) and the
challenges.

**Round-by-round knowledge soundness** (`UniSound.RbrPiop`): a state `pre s p m` before round `p.length`'s
challenges (after the opened rounds `p` and the opened message `m`), a state `post s p m c` after them, the next
round's state implying this round's after (`pre_post`), and each round's error `err j`: over `ns + 1` independent
uniform challenges (`Compose.draws`), the probability that the round turns `pre` false into `post` true, for every
prefix and message.

**The round-by-round argument** (`RbrPiop.exists_bad_of_lostWon`): a transcript lost at the start and won at the end
has a round that turns its state from lost to won.

The transcript as the verifier's code reads it (`UniSound.Done`): each completed round's message (`UMsg`, the root's
two halves and the scalars) and its challenges; `DoneFits rounds done` says the messages fit the rounds.
-/

open OracleSpec OracleComp
open scoped ENNReal

namespace Compose

/-- **A round of the chain**: the prover sends a root (two scalars) if `root`, then `nv` values
(one scalar each); the verifier then draws `ns + 1` challenges. -/
structure RoundSpec where
  root : Bool
  nv : ℕ
  ns : ℕ

/-- **`n` independent uniform draws.** -/
def draws (α : Type) [SampleableType α] : ℕ → ProbComp (List α)
  | 0 => pure []
  | n + 1 => ($ᵗ α : ProbComp α) >>= fun a => draws α n >>= fun l => pure (a :: l)

/-- **An opened transcript**: each round's opened message (its root's candidate, if it has a
root, and its values) and its challenges. -/
abbrev Opened (M F : Type) := List ((Option M × List F) × List F)

end Compose

namespace UniSound

open LeanVM.Parameters LeanVM.Semantics

/-- **An opened transcript** (`Compose.Opened`): each round's candidate (if it has a root) and
values, and its challenges. -/
abbrev Op (M : Type) := Compose.Opened M E

/-- **A protocol's round-by-round soundness on its rounds** (`Compose.Piop`, with the rounds in
place of the chain's specification). -/
structure RbrPiop (rounds : List Compose.RoundSpec) (St M : Type) where
  pre : St → Op M → Option M × List E → Prop
  post : St → Op M → Option M × List E → List E → Prop
  pre_post : ∀ s p m c m', pre s (p ++ [(m, c)]) m' → post s p m c
  err : ℕ → ℝ≥0∞
  sound : ∀ (j : ℕ) (s : St) (p : Op M) (m : Option M × List E), j < rounds.length →
    p.length = j → Pr{let c ← Compose.draws E ((rounds.getD j ⟨false, 0, 0⟩).ns + 1)}[
      ¬ pre s p m ∧ post s p m c] ≤ err j

namespace RbrPiop

variable {rounds : List Compose.RoundSpec} {St M : Type}

/-- **A transcript is lost at the start and won at the end**: the first round's state before its
challenges is lost, the last round's after its challenges won. -/
def LostWon (R : RbrPiop rounds St M) (s : St) : Op M → Prop
  | [] => False
  | (m, c) :: rest => ¬ R.pre s [] m ∧
      ∃ p m' c', (m, c) :: rest = p ++ [(m', c')] ∧ R.post s p m' c'

/-- **The round-by-round argument**: a transcript lost at the start and won at the end has a
round that turns its state from lost to won. -/
theorem exists_bad (R : RbrPiop rounds St M) (s : St) :
    ∀ (rest : Op M) (p : Op M) (m : Option M × List E) (c : List E),
      ¬ R.pre s p m → (∃ q m' c', p ++ (m, c) :: rest = q ++ [(m', c')] ∧ R.post s q m' c') →
        ∃ p' m' c' rest', p ++ (m, c) :: rest = p' ++ (m', c') :: rest' ∧ ¬ R.pre s p' m' ∧
          R.post s p' m' c'
  | [], p, m, c, hpre, ⟨q, m', c', he, hpost⟩ => by
    obtain ⟨rfl, he'⟩ := List.append_inj' he rfl
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at he'
    rcases he' with ⟨rfl, rfl⟩
    exact ⟨_, _, _, [], rfl, hpre, hpost⟩
  | (m₂, c₂) :: rest, p, m, c, hpre, hwin => by
    by_cases hpost : R.post s p m c
    · exact ⟨p, m, c, (m₂, c₂) :: rest, rfl, hpre, hpost⟩
    · have hpre₂ : ¬ R.pre s (p ++ [(m, c)]) m₂ := fun h => hpost (R.pre_post s p m c m₂ h)
      have e : p ++ (m, c) :: (m₂, c₂) :: rest = (p ++ [(m, c)]) ++ (m₂, c₂) :: rest := by simp
      rw [e] at hwin ⊢
      exact exists_bad R s rest (p ++ [(m, c)]) m₂ c₂ hpre₂ hwin

/-- The round-by-round argument on a whole transcript. -/
theorem exists_bad_of_lostWon (R : RbrPiop rounds St M) (s : St) (full : Op M) (h : R.LostWon s full) :
    ∃ p m c rest, full = p ++ (m, c) :: rest ∧ ¬ R.pre s p m ∧ R.post s p m c := by
  match full, h with
  | (m, c) :: rest, ⟨hpre, hwin⟩ =>
    exact R.exists_bad s rest [] m c hpre (by simpa using hwin)

end RbrPiop

/-! ## The transcript as the verifier's code reads it -/

/-- **A round's message as the channel reads it**: the root's two halves if the round has one,
then its scalars. -/
abbrev UMsg := Option (E × E) × List E

/-- **The transcript so far**: each completed round's message and its challenges. -/
abbrev Done := List (UMsg × List E)

/-- A message fits its round: a root exactly when the round has one, and `nv` scalars. -/
def UMsg.Fits (s : Compose.RoundSpec) (m : UMsg) : Prop := m.1.isSome = s.root ∧ m.2.length = s.nv

/-- **The rounds are completed** by `done`: one message fitting each round, `ns + 1` challenges
each. -/
def DoneFits : List Compose.RoundSpec → Done → Prop
  | [], [] => True
  | s :: rs, (m, c) :: d => m.Fits s ∧ c.length = s.ns + 1 ∧ DoneFits rs d
  | _, _ => False

end UniSound

end

/-- info: 'UniSound.RbrPiop.exists_bad_of_lostWon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UniSound.RbrPiop.exists_bad_of_lostWon
