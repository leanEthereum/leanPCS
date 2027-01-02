module

public import Pi1.Proof.Parts.Phases
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# π1's tail

The transcript of π1 after `t, η` (`crates/leanvm/rec_1/src/verifier.rs` after `bus`). The bus is pairs `(X_s, Y_s)`,
`s < 2^7`, with the claim `Σ_s X_s Y_s = 0`. Six bus rounds run on the low six bits of `s`, each with a fold of the
χ claim. Then the prover sends `a_j = X̃(r_b, j)`, and `ρ` batches the χ claim, `a_0`, `a_1`, the bus claim and the
bytecode term into the target of the joint sumcheck over the rows and the slots. The joint sum is the χ terms on `C1`
and the combined form's weight on each word of the three stacks.

`Tail` is what the tail reads: the three stacks, the χ challenges `u, v`, the pairs' true values, the bytecode term's
true value and the value that the prover sent for it, and the combined form (`Bus.combine`) as a constant and a weight
on each word of each stack. `Tail.Valid` says that the combined form at the true words is the batch of the pairs'
extensions and the bytecode term, that each stack fits the joint sumcheck's variables, and that an overflow table has
a page of eight packs. The verifier reads the weight of a stack at the point as the multilinear extension of the form's
weights there (`Bus.weights`).

* **`TailSound`** says that if the χ claim, the bus claim or the bytecode term is false, the tail accepts with
  probability at most `soundnessError / |E|`. The error charges `3` for each bus round (`2` for `r`, `1` for `λ`),
  `4` for `ρ`, `3` for each cubic round and for `ξ`, and `2` for each slot round.
-/

@[expose] public section

namespace Pi1.Statement

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1.Keccak Finset
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open scoped ENNReal

/-- **What π1's tail reads.** -/
structure Tail where
  packs : Packs
  /-- The slot variables of the joint sumcheck (`Layout::slots`). -/
  slots : ℕ
  /-- The variables of the stacks `C1`, `C2`, `F`. -/
  vars : ℕ → ℕ
  /-- Word `x` of stack `g`. -/
  words : ℕ → ℕ → K
  u : E
  v : E
  /-- The true value of pair `s`'s left form. -/
  X : ℕ → E
  /-- The true value of pair `s`'s right form. -/
  Y : ℕ → E
  /-- The bytecode term's true value `Σ_i eq(p_bc, i) bc_i`. -/
  bytecode : E
  /-- The value that the prover sent for the bytecode term. -/
  bytecodeValue : E
  /-- The combined form after the bus rounds' point `r_b`, the sent `a` and `ρ`: its constant and its weight on word
  `x` of stack `g`. -/
  form : List E → List E → E → E × (ℕ → ℕ → E)

namespace Tail

variable (t : Tail)

/-- Stack `g` as values of `E`, extended by zero. -/
def stack (g x : ℕ) : E := if x < 2 ^ t.vars g then ofK (t.words g x) else 0

/-- `C1` as the trace of the χ part. -/
def trace : Trace := fun x ↦ if x < 2 ^ t.vars 0 then t.words 0 x else 0

/-- A pair table's extension on the low six bits of the pair index at `r_b`, with the high bit `j`. -/
def pairValue (w : ℕ → E) (rb : List E) (j : ℕ) : E := rowValue (fun s ↦ w (s + 2 ^ 6 * j)) rb

/-- **The data are those of π1.** The combined form at the true words is the batch of the pairs' extensions and the
bytecode term, each stack fits the joint sumcheck's variables, and the packs are those of the layout rule. -/
structure Valid : Prop where
  /-- An overflow table has a page of eight packs: at `log = 0` both tables have `13` row variables and one is not
  covered. -/
  packs : t.packs.overflow → 3 ≤ t.packs.log
  slots : 3 ≤ t.slots
  vars : ∀ g < 3, t.vars g ≤ t.packs.rowVars + t.slots
  form : ∀ (rb a : List E) (ρ : E), rb.length = 6 →
    (t.form rb a ρ).1 + ∑ g ∈ range 3, ∑ x ∈ range (2 ^ t.vars g), (t.form rb a ρ).2 g x * t.stack g x =
      ρ * pairValue t.X rb 0 + ρ ^ 2 * pairValue t.X rb 1 +
        ρ ^ 3 * (a.getD 0 0 * pairValue t.Y rb 0 + a.getD 1 0 * pairValue t.Y rb 1) + ρ ^ 4 * t.bytecode

/-- The challenges are six pairs `r, λ`, then `ρ`, the row variables with the `ξ` of each table after its last one,
and the slot variables. -/
def challenges : ℕ := 13 + t.packs.rowVars + t.packs.tables.length + t.slots

/-- The challenge of slot round `i`. -/
def slotAt (i : ℕ) : ℕ := 13 + t.packs.rowVars + t.packs.tables.length + i

/-- The point of the joint sumcheck, the row variables then the slot variables. -/
def point (draws : List E) : List E :=
  (List.range t.packs.rowVars).map (fun i ↦ draws.getD (5 + t.packs.rowAt i) 0) ++
    (List.range t.slots).map fun i ↦ draws.getD (t.slotAt i) 0

/-- **The tail's verifier.** `sent i` is the prover's message before challenge `i`, and `values g` the value of stack
`g` at the point's first `vars g` coordinates. It accepts when the last target and the stacks' weighted values sum to
zero. -/
def verify (sent : ℕ → List E) (draws : List E) (values : ℕ → E) : Bool :=
  let d := t.packs.rowVars
  let x (i : ℕ) : E := draws.getD i 0
  let (nu, delta) := (List.range 6).foldl (fun (nu, delta) n ↦
    let message := (sent (2 * n)).getD 2 0
    (nu + psi message (folds.getD n 0) + x (2 * n + 1) * message, round delta (sent (2 * n)) 2 (x (2 * n))))
    (roundConstants t.packs t.u t.v, 0)
  let a := sent 12
  let rho := x 12
  let form := t.form ((List.range 6).map fun n ↦ x (2 * n)) a rho
  let target := nu + rho * a.getD 0 0 + rho ^ 2 * a.getD 1 0 + rho ^ 3 * delta + rho ^ 4 * t.bytecodeValue + form.1
  let f := factors ((List.range 6).map fun n ↦ x (2 * n + 1))
  let (afterRows, slots) := (List.range d).foldl
    (rowStep t.packs (d + t.slots) t.u t.v f (fun c ↦ sent (5 + c)) (draws.drop 5)) (target, [])
  let r := t.point draws
  let afterSlots := (List.range t.slots).foldl (fun target i ↦ round target (sent (t.slotAt i)) 2 (x (t.slotAt i)))
    afterRows
  let keccak := sum (2 ^ t.slots) fun σ ↦ slots.getD σ 0 * eqAt (r.drop d) σ
  let weight (g : ℕ) : E := rowValue (fun i ↦ if i < 2 ^ t.vars g then form.2 g i else 0) r
  let total := ∑ g ∈ range 3, ((if g = 0 then keccak else 0) + weight g) *
    (values g * ∏ l ∈ Ico (t.vars g) r.length, (1 + r.getD l 0))
  afterSlots + total == 0

/-- **The tail accepts** the prover's messages at the challenges `draws`. Message `i` answers the challenges before
it, and the stacks' values are their true values at the point. -/
def accepts (prover : List E → List E) (draws : List E) : Prop :=
  t.verify (fun i ↦ prover (draws.take i)) draws (fun g ↦ rowValue (t.stack g) ((t.point draws).take (t.vars g))) =
    true

/-- **The soundness error's numerator** charges `3` for each bus round, `4` for `ρ`, `3` for each cubic round and for
the cover of each table, `2` for each slot round. -/
def soundnessError : ℕ := 3 * folds.length + 4 + 3 * t.packs.rowVars + 3 * t.packs.tables.length + 2 * t.slots

end Tail

/-- **π1's tail is sound.** If the χ claim, the bus claim or the bytecode term is false, then, whatever the prover's
messages, the tail accepts with probability at most `soundnessError / |E|`. -/
def TailSound : Prop :=
  ∀ (t : Tail) (prover : List E → List E), t.Valid →
    (transition t.packs t.trace t.u t.v ≠ 0 ∨ ∑ s ∈ range (2 ^ 7), t.X s * t.Y s ≠ 0 ∨
        t.bytecodeValue ≠ t.bytecode) →
      Pr{let draws ← Pi1.Rounds.draws E t.challenges}[t.accepts prover draws] ≤
        t.soundnessError / (Fintype.card E : ℝ≥0∞)

end Pi1.Statement

end
