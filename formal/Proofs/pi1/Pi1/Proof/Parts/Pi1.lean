module

public import Pi1.Proof.Parts.Witness

/-!
# π1 as an interactive proof

The draws of π1 after the bytecode claim are `α, ζ, γ, u, v` (after `C1`), `t, η` (after `C2`), then the tail's. The
prover sends the words of `C2` after the first five draws and the tail's messages after each draw. The verifier's
checks are the tail's (`Tail.accepts`), on the bus that `Spec.Pi1.bus` builds on `E` at the draws and the form that
`Bus.combine` builds, with the stacks' true values at the point.

* **`Pi1Sound`** says that if no witness of the circuit has the ports' words as its public values, π1 accepts with
  probability at most `pi1Error / |E|`. The error charges the copy argument with the shuffle
  `3 + 2 N − 1`, the gate table `58`, the transition test `P − 1 + 39999`, the identities at `t` `d + n − 1` with
  `d = 2^(h_max + 2)` and `n` identities, and the tail.
-/

@[expose] public section

namespace Pi1.Statement

open LeanVM.Parameters Spec.Pi1 Spec.Pi1.Keccak Finset
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit (Circuit)
open scoped ENNReal

/-- A computation of the verifier on `E` that reads and draws nothing, run to its value, `none` on an error. -/
def runPure {α : Type} (x : Spec.Transcript.ChannelM Id α) : Option α :=
  match ((x.run pure).run.run default).1 with
  | .ok a => some a
  | .error _ => none

/-- **The setup of a circuit of bounded size fits π1's argument.** If each copy block has at most `max G (m + 1)`
variables, the record table has fewer than `2^36` rows, the gate table fewer than `2^60`, and the positions and the
shuffle tags lie below `2^36`, `Setup.new` gives a setup that `SetupFits`. -/
def SetupFitsOf : Prop :=
  ∀ (c : Circuit) (bytecode : List UInt64) (shape root : Spec.Bytes) (s : Setup), WellFormed c →
    Setup.new c bytecode shape root = some s →
    (∀ block ∈ s.layout.blocks, block.vars ≤ max s.layout.gateVars (s.layout.records.vars + 1)) →
    s.layout.records.vars < 35 → s.layout.gateVars < 60 → (∀ a ∈ ranges s.layout, a.2 ≤ 2 ^ 36) → SetupFits s

/-- **The tail of π1** at the draws, with the words `W` of the stacks and the public values `ports`. -/
def tailOf (s : Setup) (ports : List E) (W : ℕ → ℕ → K) (draws : List E) : Tail :=
  let x (i : ℕ) : E := draws.getD i 0
  let S (g y : ℕ) : E := ofK (W g y)
  let b := (runPure (bus s.layout ports ⟨x 0, x 1, x 2, x 5, x 6⟩)).getD ⟨#[], #[], #[]⟩
  let point := (ports.drop inputPorts).dropLast
  let bc := s.layout.bytecode
  { packs := s.layout.packs, slots := s.layout.slots, vars := fun g ↦ s.layout.stacks.getD g 0, words := W,
    u := x 3, v := x 4, X := pairForm b S 0, Y := pairForm b S 1,
    bytecode := ∑ i ∈ range (2 ^ bc.vars), eqAt point i * S bc.stack (bc.offset + i),
    bytecodeValue := ports.getLastD 0
    form := fun rb a ρ ↦
      let (form, b') := (runPure (Bus.combine b rb a ρ bc point)).getD (default, b)
      (form.constant, formWeight b' form) }

/-- **π1 accepts** at the draws. `C2` answers the first five draws, `prover` gives the message before each draw of the
tail, and the stacks' values at the point are their true values. -/
def pi1Accepts (s : Setup) (ports : List E) (W1 : ℕ → K) (C2 : List E → ℕ → K) (prover : List E → List E)
    (draws : List E) : Prop :=
  let W (g : ℕ) : ℕ → K := if g = c1 then W1 else if g = c2 then C2 (draws.take 5) else fun x ↦ s.fixed.getD x 0
  (tailOf s ports W draws).accepts (fun l ↦ prover (draws.take 7 ++ l)) (draws.drop 7)

/-- The tail's challenges of the setup. -/
def tailChallenges (s : Setup) : ℕ :=
  13 + s.layout.packs.rowVars + s.layout.packs.tables.length + s.layout.slots

/-- **π1 is sound.** If no witness of the circuit has the ports' words as its public values, then, whatever the words of
`C1`, `C2` and the prover's messages, π1 accepts with probability at most `pi1Error / |E|`. -/
def Pi1Sound : Prop :=
  ∀ (c : Circuit) (bytecode : List UInt64) (shape root : Spec.Bytes) (s : Setup), WellFormed c →
    Setup.new c bytecode shape root = some s → SetupFits s →
    ∀ (ports : List E) (W1 : ℕ → K) (C2 : List E → ℕ → K) (prover : List E → List E),
      ports.length = s.layout.ports.length → (¬ ∃ w, c.Satisfied w (portWords ports)) →
      Pr{let draws ← Pi1.Rounds.draws E (7 + tailChallenges s)}[pi1Accepts s ports W1 C2 prover draws] ≤
        pi1Error s / (Fintype.card E : ℝ≥0∞)

end Pi1.Statement

end
