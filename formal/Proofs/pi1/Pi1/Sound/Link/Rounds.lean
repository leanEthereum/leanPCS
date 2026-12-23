-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Link.Chunks
public import Pi1.Sound.End
public import Pi1.Sound.Chain.Bound

/-!
# The rounds' bound from π1's instance of the chain

**What π1's instance provides** (`Parts`, at a deployment): a chain program laid out in the stream whose rounds the
reduction runs (`obs`, the code link), the chain specification its layout names (`specOf`, round `k`'s commitment at
`shapes k`, the statement the label's last 32 bytes), a round-by-round PIOP `R` on its rounds, the decoding of
`C1`'s words, and the **link** (`link`): an accepted run's transcript, read off the stream's chunks, its zeros
vanishing and its claims and the setup's words extracted from the calls, with a decoded witness that is not a valid
execution, has words under its commitments as the extractor reads them (`WordsOn`) with which its opened transcript
is lost at the start and won at the end.

**`Pr_roundsBreak_le`**: then the rounds' break of `End.lean` has probability at most the capacity-bad steps' bound
(`PcsUse.capBad_le`) and the chain theorem's (`Chain.Pr_lostWon_le`), on the game made of the setup, the adversary and
the verifier: `capTerm Q' + chainBound L B n Q'`, `Q' = 2^40 + Q + Qv` (`roundsBound_of`).
-/

@[expose] public section

namespace Pi1.Sound.Link

open Spec Spec.Pi1 LeanVM.Parameters UniSound Pi1.Sound.Code Pi1.Sound.Rate Pi1.Sound.Chain Security.Pi1
open PcsUse (Always SpSt always_bind always_map always_recorded_bind)
open Security.Frame (recorded)

/-! ## Probabilities on the paths -/

theorem Pr_false {α : Type} (c : Rpm.Coins α) : Rpm.Pr c (fun _ ↦ False) = 0 := by
  induction c with
  | pure a => simp [Rpm.Pr_pure]
  | query n k ih => simp [Rpm.Pr_query, ih]

/-- **An event implied on every path** is no likelier than its consequence. -/
theorem Pr_le_of_always {α : Type} (G : Rpm.Comp α) {P E F : α → Prop} (hP : Always G P)
    (h : ∀ a, P a → E a → F a) : Rpm.Pr (Rpm.run G) E ≤ Rpm.Pr (Rpm.run G) F := by
  have h0 : Rpm.Pr (Rpm.run G) (fun a ↦ ¬ P a) ≤ Rpm.Pr (Rpm.run G) (fun _ ↦ False) :=
    PcsUse.Pr_run_le_of_runFrom _ _ _ _ (by
      rw [Pi1.Sound.Pr_runFrom_eq_zero_of_always hP [] _ fun a ha hna ↦ hna ha]
      exact zero_le)
  rw [Pr_false] at h0
  calc _ ≤ Rpm.Pr (Rpm.run G) (fun a ↦ F a ∨ ¬ P a) := PcsUse.Pr_run_mono _ fun a ha ↦ by
        by_cases hp : P a
        · exact Or.inl (h a hp ha)
        · exact Or.inr hp
    _ ≤ _ := (PcsUse.Pr_run_or_le _ _ _).trans (by linarith)

/-! ## π1's instance -/

/-- The statement a label names: its last 32 bytes (the public input, after the name and the IV). -/
def labelOf (lab : Bytes) : Option Bytes := some (lab.drop (lab.length - 32))

/-- **Round `k`'s words under its chunk's commitment**, as leanPCS's extractor reads them from `log` (the chain's
`WordsAt`, on the chunk). -/
def WordsOn (S : ChainSpec Bytes) (log : Rpm.Log) (k : ℕ) (chunk : Bytes) (w : Option Words) : Prop :=
  (S.commit k chunk = none → w = none) ∧
    ∀ sh cm, S.commit k chunk = some (sh, cm) →
      ∃ W, LeanPcs.pcsExtractor sh cm log = some W ∧ w = some ⟨sh.n, W⟩

/-- **What π1's instance of the chain provides**, at a deployment. -/
structure Parts (deployment : Deployment) where
  /-- The rounds. -/
  rounds : List Compose.RoundSpec
  /-- Their layout in the stream. -/
  layout : Layout
  /-- The chain program at the public input's words. -/
  prog : List E → ChainProg (Reduced E)
  prog_rounds : ∀ pw, (prog pw).rounds = rounds
  fits : layout.Fits rounds
  /-- **The code link**: the reduction is the chain program, observationally. -/
  obs : ∀ pw, ObsEq (m := Rpm.Comp) (reduce deployment.shape pw) (runW (prog pw) layout)
  /-- Round `k`'s commitment's shape, if it has one. -/
  shapes : ℕ → Option LeanPcs.Shape
  /-- The round-by-round PIOP. -/
  R : RbrPiop rounds Bytes Words
  /-- The decoding of `C1`'s words. -/
  decode : Decode
  /-- **The link**: an accepted run whose claims and setup are extracted and whose decoded witness is not valid is
  lost at the start and won at the end, with the words the extractor reads under its commitments. -/
  link : ∀ (pi stream : Bytes) (setup : LeanPcs.Commitment) (log : Rpm.Log) (done : Done) (tl : List E),
    pi.length = 32 → done.length = rounds.length →
    (∀ k (hk : k < done.length), (done[k]).1 = parseRound layout k (rounds.getD k ⟨false, 0, 0⟩)
        ((chunksFrom layout 0 rounds stream).getD k []) ∧
      ((chunksFrom layout 0 rounds stream).getD k []).length = layout.roundBytes k (rounds.getD k ⟨false, 0, 0⟩) ∧
      (done[k]).2.length = (rounds.getD k ⟨false, 0, 0⟩).ns + 1) →
    tl.length = (prog (publicWords pi)).tail →
    (prog (publicWords pi)).ZerosVanish done tl →
    (∀ i < 3, ∀ c, (claims setup ((prog (publicWords pi)).out done tl))[i]? = some c →
      PcsUse.ClaimExtracted LeanPcs.pcsExtractor log c) →
    LeanPcs.pcsExtractor (setupShape deployment.shape) setup log =
      some (setupWords deployment.program deployment.shape) →
    ¬ Spec.KeccakVm.KvHolds deployment.program pi
      (extractor LeanPcs.pcsExtractor decode deployment pi stream log) →
    ∃ ws : List (Option Words), (∀ k < rounds.length,
        WordsOn (specOf rounds layout shapes labelOf) log k ((chunksFrom layout 0 rounds stream).getD k [])
          (ws.getD k none)) ∧ R.LostWon pi (openedOf ws done)

variable {deployment : Deployment} (pa : Parts deployment)

/-- The chain specification of π1's instance. -/
def Parts.spec : ChainSpec Bytes := specOf pa.rounds pa.layout pa.shapes labelOf

end Pi1.Sound.Link

end
