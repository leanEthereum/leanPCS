-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I: the prefix congruence of the honest opening). About leanerVM `mumbai`'s
-- (6175f1a0, MIT OR Apache-2.0) verifier programs (`Prog`) and prover scripts (`Script`).

import WhirView.PrefixFeed

/-!
# Programs and scripts of one shape

Over a feed, a run's answers do not depend on what it asks; what it consumes depends only on the moves it makes. So
two runs whose programs and scripts make **the same moves** (the same kinds, the same proof-of-work bits, heights and
positions; any values read, any rows opened) consume the feed alike and draw the same challenges:

* `PS R P₁ P₂`: two programs of one shape, results related by `R`; `TS P₁ P₂` the same with any ends (a
  `require` may pass in one and fail in the other: both end the run);
* `SS eqv R S₁ S₂`: two scripts of one shape (committed words with rows of the same lengths); with `eqv` they also
  send the same scalars and commit the same words, whatever rows they are given; `SSo` on the run's optional scripts;
* `Q0Ok P S`: along every branch of the program run with the script, at an opening of commitment `0`, the
  continuations for any two lists of rows are of one shape and send the same scalars (the opened rows of level 0 never
  reach a call of `π` before the proof is output).
-/

namespace WhirView

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Prover

set_option autoImplicit false

/-- **Programs of one shape**, results related by `R`. -/
def PS {α β : Type} (R : α → β → Prop) : Prog α → Prog β → Prop
  | .ret a, .ret b => R a b
  | .fail, .fail => True
  | .read k, .read k' => ∀ x y, PS R (k x) (k' y)
  | .sample k, .sample k' => ∀ c, PS R (k c) (k' c)
  | .grind b k, .grind b' k' => b = b' ∧ PS R k k'
  | .commit h _ k, .commit h' _ k' => h = h' ∧ PS R k k'
  | .query i ps k, .query i' ps' k' => i = i' ∧ ps = ps' ∧ ∀ r r', PS R (k r) (k' r')
  | _, _ => False

/-- **Programs of one shape, any ends** (`ret` and `fail` both end a run). -/
def TS {α β : Type} : Prog α → Prog β → Prop
  | .ret _, .ret _ => True
  | .ret _, .fail => True
  | .fail, .ret _ => True
  | .fail, .fail => True
  | .read k, .read k' => ∀ x y, TS (k x) (k' y)
  | .sample k, .sample k' => ∀ c, TS (k c) (k' c)
  | .grind b k, .grind b' k' => b = b' ∧ TS k k'
  | .commit h _ k, .commit h' _ k' => h = h' ∧ TS k k'
  | .query i ps k, .query i' ps' k' => i = i' ∧ ps = ps' ∧ ∀ r r', TS (k r) (k' r')
  | _, _ => False

/-- **Scripts of one shape**, results related by `R`: committed words with rows of the same lengths; with `eqv`, the
same scalars sent and the same words committed (whatever rows they receive). -/
def SS {α β : Type} (eqv : Bool) (R : α → β → Prop) : Script α → Script β → Prop
  | .ret a, .ret b => R a b
  | .send x k, .send y k' => (eqv = true → x = y) ∧ SS eqv R k k'
  | .sample k, .sample k' => ∀ c, SS eqv R (k c) (k' c)
  | .grind k, .grind k' => SS eqv R k k'
  | .commit w k, .commit w' k' => (∀ i, (w i).length = (w' i).length) ∧ (eqv = true → w = w') ∧ SS eqv R k k'
  | .query k, .query k' => ∀ r r', SS eqv R (k r) (k' r')
  | _, _ => False

/-- `SS` on the run's optional scripts, any results. -/
def SSo {α β : Type} (eqv : Bool) : Option (Script α) → Option (Script β) → Prop
  | none, none => True
  | some a, some b => SS eqv (fun _ _ ↦ True) a b
  | _, _ => False

/-- **Level 0's rows reach no call**: along every branch of the program run with the script, at an opening of
commitment `0` the continuations for any two lists of rows are of one shape (`TS`) and their scripts send the same
scalars and words (`SSo true`). -/
def Q0Ok {γ β : Type} : Prog γ → Option (Script β) → Prop
  | .ret _, _ => True
  | .fail, _ => True
  | .read k, S => Q0Ok (k (Script.msgOf S)) (Script.afterSend S)
  | .sample k, S => ∀ c, Q0Ok (k c) (Script.afterSample c S)
  | .grind _ k, S => Q0Ok k (Script.afterGrind S)
  | .commit _ _ k, S => Q0Ok k (Script.afterCommit S)
  | .query i _ k, S =>
    (i = 0 → ∀ r₁ r₂, TS (k r₁) (k r₂) ∧ SSo true (Script.afterQuery r₁ S) (Script.afterQuery r₂ S)) ∧
      (i ≠ 0 → ∀ r, Q0Ok (k r) (Script.afterQuery r S))

end WhirView
