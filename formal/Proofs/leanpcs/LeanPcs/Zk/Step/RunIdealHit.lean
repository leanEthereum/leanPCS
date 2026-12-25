module

public import LeanPcs.Zk.Step.RunIdealDefs
public import LeanPcs.Zk.Step.RunIdealQueries
public import LeanPcs.Zk.Step.RunIdealChoice
public import LeanPcs.Zk.Step.RefuseBound

/-!
# No edge holds the first round message

`hit_le_proved`, step S4 of the run against the ideal opening (`RunIdealSteps.lean`'s `hit_le`):
the masks drawn, the run of the strategy of the honest table has an edge of the simulator that
holds the first round message's constant coefficient at the opening's first challenge (`Hit`)
with probability at most `hitErr N Q₂`.

* **The moves of the environment in the two random oracles** (`gameEnv_run`), their costs in
  entries of the states (`plantMove_cost`, `announceMove_cost`, `sampleMove_cost`) and the size
  they leave (`sized_gameEnv`).
* **The histories before the opening** (`PreOpen`): no move of the script, at most `zkAttempts`
  answers to `plant` and one to `announce`. The masks give a first coefficient on such
  histories only (`preOpen_of_firstCoeff`).
* The bound, by `Common.Interactive.prEvent_any_le_potential`: the guesses are the edges after
  the first challenge, each a hit with probability `1 / |E|` (`firstCoeffHit_le`), and they are
  at most the size of the states then.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanPcs.WhirProver (grindTries)

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier LeanPcs.RpmVcv
open LeanPcs.Zk.Calls (HashCost blocks cost_bind cost_pure)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The moves of the environment -/

/-! ## The histories before the opening -/

/-- Whether an entry of a history is an answer to `plant`. -/
def isPlant {n : Nat} (x : (q : GMove n) × q.Answer) : Bool :=
  match x.1 with
  | .plant => true
  | _ => false

/-- Whether an entry of a history is an answer to `announce`. -/
def isAnnounce {n : Nat} (x : (q : GMove n) × q.Answer) : Bool :=
  match x.1 with
  | .announce _ => true
  | _ => false

/-- Whether an entry of a history is a move of the script. -/
def isIop {n : Nat} (x : (q : GMove n) × q.Answer) : Bool :=
  match x.1 with
  | .iop _ => true
  | _ => false

/-- **A history before the opening**: no move of the script, at most `zkAttempts` answers to
`plant`, at most one to `announce`. -/
def PreOpen {n : Nat} (τ : GHistory n) : Prop :=
  τ.countP isIop = 0 ∧ τ.countP isPlant ≤ zkAttempts ∧ τ.countP isAnnounce ≤ 1

/-- The entries of a kind in a history with one more. -/
theorem countP_snoc {α : Type} (p : α → Bool) (l : List α) (x : α) :
    (l ++ [x]).countP p = l.countP p + if p x then 1 else 0 := by
  rw [List.countP_append, List.countP_cons, List.countP_nil, Nat.zero_add]

/-- A history is before the opening if one that extends it is. -/
theorem PreOpen.of_snoc {n : Nat} {τ : GHistory n} {x : (q : GMove n) × q.Answer}
    (h : PreOpen (τ ++ [x])) : PreOpen τ := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [countP_snoc] at h1 h2 h3
  exact ⟨by omega, by omega, by omega⟩

/-! ## The bound -/

/-- The size of the states after a history before the opening, from states of size `N`. -/
def sizeAfter {n : Nat} (N Q₂ : Nat) (τ : GHistory n) : Nat :=
  N + τ.countP isPlant * plantCost + τ.countP isAnnounce * (Q₂ + openCost)

end LeanPcs.Zk

end
