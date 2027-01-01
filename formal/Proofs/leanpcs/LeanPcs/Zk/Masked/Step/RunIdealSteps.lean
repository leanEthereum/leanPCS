module

public import LeanPcs.Zk.Masked.Step.RunIdealDefs
public import LeanPcs.Zk.Masked.Step.RunIdealQueries
public import LeanPcs.Zk.Masked.Step.RunIdealChoice

/-!
# The run against the ideal opening: the steps

The steps from which `run_le_ideal` is proved (`RunIdeal.lean`), one for each move of the run and
one for the masks. Each is a statement about one step of the environment (`gameEnv plainBase`)
from any state with the properties it names, so they do not depend on one another. This file
states what the steps S1 and S2 leave (`PlantPost`, `AnnouncePost`); each theorem is proved in its
own file (`RunIdealChoice.lean`, `RunIdealPlant.lean`, `RunIdealAnnounce.lean`, `RunIdealHit.lean`,
`RunIdealOpeningStep.lean`, `RunIdealQueries.lean`).

| step | theorem | what it says |
| --- | --- | --- |
| S0 | `choice_step_proved` | the environment's choice leaves states of bounded size with `SimInv` |
| S1 | `plant_step_proved` | the planted tree keeps `SimInv` |
| S2 | `announce_step_proved` | the opening starts from a seed the simulator holds |
| S3 | `hit_le_proved` | no edge holds the first round message, the masks drawn |
| S4 | `opening_step_proved` | from a fresh start the challenges of level `0` are the ideal ones |
| S4q | `zkQueries_length_proved` | the ideal law of the positions gives at most `2^9 - 3` |

`SimInv` is kept by every computation (S0, S1, S2); its general form is `simInv_kept_proved`
(`RunIdealInv.lean`).
-/

@[expose] public section

namespace LeanPcs.Zk.Masked

variable {L : ZkLayout}

open LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol
  LeanVM.Protocol
  LeanPcs.Protocol.Compile LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanPcs.Protocol.Rpm
open OracleComp OracleSpec
open scoped ENNReal

/-! ## S1: a planted tree -/

/-- **What `plant` leaves**, from the state `st`, for the answer and the state `w`: only the
planted levels of the game's own state change, the states have grown by at most `plantCost` and
have the invariant of the simulator. -/
def PlantPost (choice : EnvChoice L) (N : Nat) (st : GState choice.n)
    (w : Unit × GState choice.n) : Prop :=
  w.2.1 = { st.1 with levels := w.2.1.levels } ∧
    Sized3 (N + plantCost) w.2.2.1 w.2.2.2 ∧ SimInv w.2.2.1 w.2.2.2

/-! ## S2: the announcement -/

/-- **What `announce` leaves**, from the state `st`: the states have grown by at most the
environment's calls and `openCost` and have the invariant of the simulator; if the point does not
hide the data the opening's run is untouched; otherwise the claimed value is the data's, the point
hides the data, and the opening's run starts from a seed that the simulator holds. -/
def AnnouncePost (choice : EnvChoice L) (N Q₂ : Nat) (st : GState choice.n)
    (w : Option (Vector E choice.n × E) × GState choice.n) : Prop :=
  Sized3 (N + Q₂ + openCost) w.2.2.1 w.2.2.2 ∧ SimInv w.2.2.1 w.2.2.2 ∧
    match w.1 with
    | none => w.2.1.driver = st.1.driver
    | some (p, v) =>
      v = L.value choice.data p ∧ L.hides p = true ∧
        ∃ seed, w.2.1.driver = openDriver L choice.n choice.logInvRate st.1.levels p v seed ∧
          SeedAt w.2.2.1 seed

end LeanPcs.Zk.Masked

end
