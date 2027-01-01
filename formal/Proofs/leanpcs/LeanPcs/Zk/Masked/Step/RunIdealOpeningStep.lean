module

public import LeanPcs.Zk.Masked.Step.RunIdealOpening
public import LeanPcs.Zk.Masked.Step.RunIdealDriver

/-!
# The opening from a fresh start: the step

`opening_step_proved`, step S4 of the run against the ideal opening (`RunIdealSteps.lean`), from
its three steps: the run in the environment is the driver's run in the
oracles (`opening_run_le`), the driver's run is the ideal driver's but for `openErr` and
`grindError` (`opening_le_idealDriver`), and the ideal driver's challenges of level `0` are the
ideal ones (`idealDriver_coins_le_proved`).
-/

@[expose] public section

open Spec.LeanPcs.Zk Security

namespace LeanPcs.Zk.Masked

variable {L : ZkLayout}

open Spec.LeanPcs LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol
  LeanVM.Protocol
  LeanPcs.Field LeanPcs.Protocol.Compile LeanVM.Prover LeanVM.Protocol.Verifier
  LeanPcs.Protocol.Rpm
open LeanVM.Prover (prodRound)
open LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

/-- **The opening from a fresh start**: the challenges of level `0` of the history are a view
(`StopView`) of the ideal ones. -/
theorem opening_step_proved {choice : EnvChoice L}
    (hvalid : L.Valid choice.n choice.logInvRate) {N : Nat} (st : GState choice.n)
    (levels : Array (Array Digest320)) (p : Vector E choice.n) (v : E) (seed : KeccakState)
    (table : Vector K (2 ^ (choice.n + 2)))
    (hd : st.1.driver = openDriver L choice.n choice.logInvRate levels p v seed)
    (hs : Sized3 N st.2.1 st.2.2)
    (hfresh : FreshStartAt st.2.1 st.2.2 seed
      ((prodRound (level0Fold (L.point p).toList table [])).getD 2 0))
    (B : Vector E choice.n → Level0Coins → Prop) :
    Pr{let b ← (fun y ↦ B p (coinsOf (iopPart y.1.transcript)) ∨
          (Rpm.Free.Trace.finalState st y.1).1.driver.failed = true) <$>
        (iopMoves (tableMoves (zkLevels choice.n choice.logInvRate) (choice.n + 2)
          choice.logInvRate (L.point p).toList table)).runTrace (gameEnv plainBase choice) st}[b] ≤
      Pr{let b ← idealCoins choice.logInvRate
          (fun p coins ↦ ∃ c, StopView coins c ∧ B p c) p}[b] +
        ENNReal.ofReal (openErr N) + ENNReal.ofReal grindError := by
  have hheard : st.1.driver.heard = [] := by
    rw [hd]
    rfl
  have h1 := opening_run_le (choice := choice) (tableMoves (zkLevels choice.n choice.logInvRate)
    (choice.n + 2) choice.logInvRate (L.point p).toList table) st
    fun h f ↦ B p (coinsOf h) ∨ f = true
  simp only [hheard, List.nil_append] at h1
  rw [hd] at h1
  have h2 := opening_le_idealDriver hvalid st.2.1 st.2.2 levels p v seed table hs hfresh
    fun h ↦ B p (coinsOf h)
  have h3 := idealDriver_coins_le_proved hvalid levels p v seed table B
  exact h1.trans (h2.trans (add_le_add (add_le_add h3 le_rfl) le_rfl))

end LeanPcs.Zk.Masked

end
