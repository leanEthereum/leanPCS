module

public import LeanPcs.Zk.Masked.Step.FixedAnswer
public import LeanPcs.Zk.Step.LazyCloseFake

/-!
# The tables' step

The step in any masked layout (`ZkLayout`) and environment; its declarations that read neither are
`LeanPcs.Zk`'s, which this module imports.

`lazy_close_fake_of`: the Merkle-lazy worlds on the honest table and on the simulator's output
`true` with probabilities within `wordsError Q` (`LazyCloseFake`), from the bound on the bad
histories (`EverBadLe`), which `Step/EverBad.lean` proves.

Each world is the environment's choice, then the masks, the game's strategy in the environment
and the end (`lazyWorld_eq_strategyWorld`). The strategies of the two tables, cut at the first bad
history, are fixed-answer equivalent (`gameStrategy_fixedAnswerEquiv`), so the two worlds are
within the probability that the history of the run turns bad
(`Common.Interactive.adaptive_equiv_untilBad`), which is the same on the two tables. The step follows from a
bound on
that probability (`EverBadLe`, `lazy_close_fake_of`).
-/

@[expose] public section

namespace LeanPcs.Zk.Masked

variable {L : ZkLayout}

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol LeanVM.Protocol
  LeanVM.Protocol.KeccakHash
  LeanPcs.Field LeanPcs.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

/-- **Whether the history of the strategy's run turns bad**, after the environment's choice and
the state it leaves: on an admitted layout the masks are drawn and the strategy on the table that
`pick` gives runs in the environment, with its trace; never on another layout. -/
noncomputable def turnsBad (pick : (n : Nat) → Vector K (L.dataLen n) → Pick n)
    (c : EnvChoice L × (RomSim × RomCache)) : ProbComp Prop :=
  if L.Valid c.1.n c.1.logInvRate then
    masksLaw (c.1.n + 2) >>= fun masks ↦
      (fun y ↦ Rpm.Free.EverBad (GBad L c.1.logInvRate c.1.data) y.1.transcript) <$>
        (gameStrategy L (pick c.1.n c.1.data) c.1.logInvRate masks).runTrace
          (gameEnv plainBase c.1) (GameState.start c.1.n, c.2)
  else pure False

variable (L) in
/-- **The history turns bad rarely**: for an environment of at most `Q` calls,
in the run of the honest table's strategy in the environment after the environment's choice,
the history turns bad (`GBad`) with probability at most `wordsError Q`. -/
def EverBadLe : Prop :=
  ∀ (env : Environment L) (Q : Nat), env.CallsAtMost Q →
    Pr{let b ← choiceRun plainBase env (Common.SimState.init Common.KState320.zero, ∅) >>=
        turnsBad (realPick L)}[b] ≤ ENNReal.ofReal (wordsError L Q)

/-- After each choice of the environment, the game on the honest table outputs `true` with
probability at most that on the simulator's plus the probability that the history turns bad. -/
theorem strategyTail_real_le [ZkLayoutFacts L] (c : EnvChoice L × (RomSim × RomCache)) :
    Pr{let x ← strategyTail plainBase (realPick L) c}[x.1 = true] ≤
      Pr{let x ← strategyTail plainBase (fun n _ ↦ fakePick L n) c}[x.1 = true] +
        Pr{let b ← turnsBad (realPick L) c}[b] := by
  by_cases hvalid : L.Valid c.1.n c.1.logInvRate
  · have h := gameStrategy_fixedAnswerEquiv hvalid c.1.data
    have h1 := Common.Interactive.adaptive_equiv_untilBad (GBad L c.1.logInvRate c.1.data) h
      (gameEnv plainBase c.1) (GameState.start c.1.n, c.2) (gamePost plainBase c.1)
      (fun x ↦ x.1 = true)
    rw [← Common.Interactive.prEvent_everBad_eq (GBad L c.1.logInvRate c.1.data) h
      (gameEnv plainBase c.1) (GameState.start c.1.n, c.2)] at h1
    simpa only [strategyTail, turnsBad, hvalid, ↓reduceIte, map_bind, Functor.map_map] using h1
  · simp only [strategyTail, hvalid, ↓reduceIte]
    exact le_self_add

/-- After each choice of the environment, the game on the simulator's table outputs `true` with
probability at most that on the honest table plus the probability that the history turns bad. -/
theorem strategyTail_fake_le [ZkLayoutFacts L] (c : EnvChoice L × (RomSim × RomCache)) :
    Pr{let x ← strategyTail plainBase (fun n _ ↦ fakePick L n) c}[x.1 = true] ≤
      Pr{let x ← strategyTail plainBase (realPick L) c}[x.1 = true] +
        Pr{let b ← turnsBad (realPick L) c}[b] := by
  by_cases hvalid : L.Valid c.1.n c.1.logInvRate
  · have h := gameStrategy_fixedAnswerEquiv hvalid c.1.data
    have h1 := Common.Interactive.adaptive_equiv_untilBad (GBad L c.1.logInvRate c.1.data) h.symm
      (gameEnv plainBase c.1) (GameState.start c.1.n, c.2) (gamePost plainBase c.1)
      (fun x ↦ x.1 = true)
    simpa only [strategyTail, turnsBad, hvalid, ↓reduceIte, map_bind, Functor.map_map] using h1
  · simp only [strategyTail, hvalid, ↓reduceIte]
    exact le_self_add

/-- **The tables' step, from the bound on the bad histories.** If the history of the strategy's
run turns bad with probability at most `wordsError Q`, the Merkle-lazy worlds on the honest table
and on the simulator's are close (`LazyCloseFake`). -/
theorem lazy_close_fake_of [ZkLayoutFacts L] (hbad : EverBadLe L) : LazyCloseFake L := by
  intro env Q hD
  have hb := hbad env Q hD
  have key : ∀ pick : (n : Nat) → Vector K (L.dataLen n) → Pick n,
      Pr{let b ← lazyWorld pick env}[b = true] =
        Pr{let x ← strategyRun plainBase pick env
            (Common.SimState.init Common.KState320.zero, ∅)}[x.1 = true] := fun pick ↦ by
    rw [lazyWorld_eq_strategyWorld, strategyWorld, prEvent_map]
  rw [key, key]
  unfold strategyRun
  exact ⟨prEvent_bind_le_add_of_tail strategyTail_real_le hb,
    prEvent_bind_le_add_of_tail strategyTail_fake_le hb⟩

end LeanPcs.Zk.Masked

end
