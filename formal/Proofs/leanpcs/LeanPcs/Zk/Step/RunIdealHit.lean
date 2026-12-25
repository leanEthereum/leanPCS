module

public import LeanPcs.Zk.Step.RunIdealDefs
public import LeanPcs.Zk.Step.RunIdealQueries
public import LeanPcs.Zk.Step.RunIdealChoice
public import LeanPcs.Zk.Step.RefuseBound

/-!
# The histories before the opening

What the step "no edge holds the first round message" (`hit_le_proved`, `LeanPcs.Zk.Masked.Step.RunIdealHit`)
reads that is not of the layout.

* `isPlant`, `isAnnounce`, `isIop`, `PreOpen`: a history before the opening: no move of the script, at most
  `zkAttempts` answers to `plant` and at most one to `announce` (`PreOpen.of_snoc`).
* `sizeAfter`: the size of the states after such a history, from states of size `N`.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanPcs.WhirProver (grindTries)

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash LeanPcs.Field
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier LeanPcs.RpmVcv
open LeanPcs.Zk.Calls (HashCost blocks cost_bind cost_pure)
open OracleComp OracleSpec
open scoped ENNReal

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
