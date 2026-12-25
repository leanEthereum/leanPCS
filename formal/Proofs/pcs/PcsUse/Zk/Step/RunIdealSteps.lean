module

public import PcsUse.Zk.Step.RunIdealDefs
public import PcsUse.Zk.Step.RunIdealQueries
public import PcsUse.Zk.Step.RunIdealChoice

/-!
# The run against the ideal opening: the steps

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanPcs/Pcs/Zk/Step/RunIdealSteps.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`.

The steps from which `run_le_ideal` is proved (`RunIdeal.lean`), one for each move of the run and
one for the masks. Each is a statement about one step of the environment (`gameEnv plainBase`)
from any state with the properties it names, so they do not depend on one another. This file
states what the steps S1 to S3 leave (`PlantPost`, `AnnouncePost`, `SamplePost`); each theorem is
proved in its own file (`RunIdealChoice.lean`, `RunIdealPlant.lean`, `RunIdealAnnounce.lean`,
`RunIdealSample.lean`, `RunIdealHit.lean`, `RunIdealOpeningStep.lean`, `RunIdealQueries.lean`).

| step | theorem | what it says |
| --- | --- | --- |
| S0 | `choice_step_proved` | the environment's choice leaves states of bounded size with `SimInv` |
| S1 | `plant_step_proved` | the planted point is at most as likely as a uniform point |
| S2 | `announce_step_proved` | the point is computed again alike, and the opening starts |
| S3 | `sample_step_proved` | the batching challenge is not zero, and what a fresh start needs |
| S4 | `hit_le_proved` | no edge holds the first round message, the masks drawn |
| S5 | `opening_step_proved` | from a fresh start the challenges of level `0` are the ideal ones |
| S5q | `zkQueries_length_proved` | the ideal law of the positions gives at most `2^9 - 3` |

`SimInv` is kept by every computation (S3's part in S0, S1, S2 and `sample_step_proved`); its
general form is `simInv_kept_proved` (`RunIdealInv.lean`).
-/

@[expose] public section

-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout] [ZkLayoutFacts]

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier LeanPcs.RpmVcv
open LeanPcs.WhirProver (prodRound)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## S1: a planted tree -/

/-- **What `plant` leaves**, from the state `st`, for the answer and the state `w` and the point
`u`: both points of the answer are `u`, only the planted levels of the game's own state change,
the simulator holds the point of the planted root, the states have grown by at most `plantCost`
and have the invariant of the simulator. -/
def PlantPost (choice : EnvChoice) (N : Nat) (st : GState choice.n)
    (w : (List E × List E) × GState choice.n) (u : Fin (choice.n + 2) → E) : Prop :=
  w.1.1 = List.ofFn u ∧ w.1.2 = List.ofFn u ∧ w.2.1 = { st.1 with levels := w.2.1.levels } ∧
    PointAt choice.n choice.logInvRate w.2.2.1
      (plantedRoot choice.n choice.logInvRate w.2.1.levels) (List.ofFn u) ∧
    Sized3 (N + plantCost) w.2.2.1 w.2.2.2 ∧ SimInv w.2.2.1 w.2.2.2

/-! ## S2: the announcement -/

/-- **What `announce` leaves**, from the state `st` that holds the point `z` of the planted
root: the states have grown by at most the environment's calls and `openCost` and have the
invariant of the simulator; if the point does not hide the data the opening's run is untouched;
otherwise the claimed value is the data's, the point hides the data, the out-of-domain point is
`z` again, and the opening's run starts from a seed that the simulator holds. -/
def AnnouncePost (choice : EnvChoice) (N Q₂ : Nat) (st : GState choice.n) (z : List E)
    (o : E) (w : Option (Vector E choice.n × E × List E) × GState choice.n) : Prop :=
  Sized3 (N + Q₂ + openCost) w.2.2.1 w.2.2.2 ∧ SimInv w.2.2.1 w.2.2.2 ∧
    match w.1 with
    | none => w.2.1.driver = st.1.driver
    | some (p, v, z') =>
      v = ZkLayout.value choice.data p ∧ ZkLayout.hides p = true ∧ z' = z ∧
        ∃ seed, w.2.1.driver = openDriver choice.n choice.logInvRate st.1.levels
            ⟨plantedRoot choice.n choice.logInvRate st.1.levels, o⟩ p v z seed ∧
          SeedAt w.2.2.1 seed

/-! ## S3: the batching challenge -/

/-- **What the opening's first `sample` leaves**, from the state `st`: the challenge is that of
a state `state` of the sponge and is not zero, the opening's run is `sampledDriver`, the states
have one entry more and the invariant of the simulator, and the opening starts fresh
(`FreshStartAt`) at every scalar that no edge has in the first three lanes of its input. -/
def SamplePost (choice : EnvChoice) (N : Nat) (st : GState choice.n)
    (w : E × GState choice.n) : Prop :=
  ∃ state : KeccakState, w.1 = challengeOf state ∧ w.1 ≠ 0 ∧
    w.2.1 = { st.1 with driver := sampledDriver st.1.driver w.1 state } ∧
    Sized3 (N + 1) w.2.2.1 w.2.2.2 ∧ SimInv w.2.2.1 w.2.2.2 ∧
    ∀ g, (∀ e ∈ w.2.2.1.edges, headOf e.1 ≠ g) → FreshStartAt w.2.2.1 w.2.2.2 state g

end LeanPcs.Zk.Masked

end
