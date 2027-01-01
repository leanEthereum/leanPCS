-- Transcribed from `crates/leanvm/rec_1/src/verifier.rs`.
module

public import Spec.Pi1.Keccak
public import Spec.Pi1.Bus
public import Spec.Transcript

/-!
# π1's verifier

The transcript is the trace commitment's root and the draw of `u, v`, then six folds of one message and `λ_n` each,
one cubic round a row variable, the cover `B̂_0, B̂_2, B̂_4` and `ξ` of each table after its row variables, one
quadratic round a slot variable, and the trace commitment's value at the point. The verifier leaves one claim on the
trace commitment.

Here the transcript is explicit. `sent i` is the prover's message before challenge `i`, `draws` the challenges in
order (`u`, `v`, the six `λ`, the row variables with the `ξ` of each table after its last one, the slot variables) and
`value` the trace commitment's value at the point.
-/

@[expose] public section

namespace Spec.Pi1.Keccak

open LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The challenges of the transcript are `u, v`, six `λ`, the row variables, a `ξ` a table and the slot variables. -/
def Packs.challenges (packs : Packs) : Nat := packs.rowVars + 11 + packs.tables.length

/-- The challenge of row round `i`, after the `ξ` of each table of at most `i` row variables. -/
def Packs.rowAt (packs : Packs) (i : Nat) : Nat := 8 + i + (packs.tables.filter (·.rowVars ≤ i)).length

/-- **One sumcheck round** of `degree`. The message gives `c_0` and the coefficients from `c_2` on, `degree` words,
`c_1` makes `p(0) + p(1)` the target, and the next target is `p` at the drawn point. -/
def round (target : E) (message : List E) (degree : Nat) (x : E) : E :=
  let sent := (List.range degree).map fun i ↦ message.getD i 0
  let linear := target + (sent.drop 1).foldl (· + ·) 0
  (sent.getD 0 0 :: linear :: sent.drop 1).foldr (fun c acc ↦ acc * x + c) 0

/-- The point of the trace commitment's claim is the row variables, then the slot variables. -/
def point (packs : Packs) (draws : List E) : List E :=
  (List.range packs.rowVars).map (fun i ↦ draws.getD (packs.rowAt i) 0) ++
    (List.range slotVars).map fun i ↦ draws.getD (8 + packs.rowVars + packs.tables.length + i) 0

/-- One row round with the cover of the table whose last row variable it is: the target, and the weights `slots` of
the trace commitment on its `vars` variables left, made at the first cover and folded by each later round. -/
def rowStep (packs : Packs) (vars : Nat) (u v : E) (f : List E) (sent : Nat → List E) (draws : List E)
    (state : E × List E) (i : Nat) : E × List E :=
  let x (c : Nat) : E := draws.getD c 0
  let c := packs.rowAt i
  let target := round state.1 (sent c) 3 (x c)
  let slots := (List.range (state.2.length / 2)).map fun k ↦
    state.2.getD (2 * k) 0 + x c * (state.2.getD (2 * k) 0 + state.2.getD (2 * k + 1) 0)
  match packs.tables.find? (·.rowVars == i + 1) with
  | none => (target, slots)
  | some table =>
    let r := (point packs draws).take (i + 1)
    let slots := if slots.isEmpty then
      (List.replicate (2 ^ (vars - (i + 1))) 0).set (packs.bWords >>> (i + 1))
        (rawTerminal packs u v f r)
      else slots
    let weights := terminal table u v f r
    let a := table.start >>> (i + 1)
    let covered := cover (fun σ ↦ slots.getD (a + σ) 0 + weights.linear σ) weights.product (sent (c + 1)) (x (c + 1))
    (target + covered.2, (List.range slots.length).map fun σ ↦
      if a ≤ σ ∧ σ < a + 5 then covered.1 (σ - a) else slots.getD σ 0)

/-- **The packed χ argument's verifier**, the Keccak part of π1 alone as an interactive proof. It accepts when the
target after the last round is the slot weights at the point times the trace commitment's value there. -/
def verifyPacked (packs : Packs) (sent : Nat → List E) (draws : List E) (value : E) : Bool :=
  let d := packs.rowVars
  let x (i : Nat) : E := draws.getD i 0
  let u := x 0
  let v := x 1
  let afterFolds := (List.range 6).foldl (fun target n ↦
    let message := (sent (2 + n)).getD 0 0
    target + psi message (folds.getD n 0) + x (2 + n) * message) (roundConstants packs u v)
  let f := factors ((List.range 6).map fun n ↦ x (2 + n))
  let (afterRows, slots) := (List.range d).foldl (rowStep packs (d + slotVars) u v f sent draws) (afterFolds, [])
  let slotAt (i : Nat) : Nat := 8 + d + packs.tables.length + i
  let afterSlots := (List.range slotVars).foldl (fun target i ↦ round target (sent (slotAt i)) 2 (x (slotAt i)))
    afterRows
  let weight := sum (2 ^ slotVars) fun σ ↦ slots.getD σ 0 * eqAt ((point packs draws).drop d) σ
  afterSlots + weight * value == 0

end Spec.Pi1.Keccak

/-! ## π1's verifier on a scalar

`crates/leanvm/rec_1/src/verifier.rs` (`verify`, `round`, `seed`, `Claim`, `FOLDS`), on the scalar `S` of
`Spec.Scalar.Channel S M`. On `E` with the chain it is the verifier, on the recorder it is the
graph that π2 compiles.

The transcript is the root of `C1`, the point and the value of the bytecode, and the draw of `α, ζ, γ, u, v`. Then the
root of `C2` and the draw of `t, η`. Then six rounds of the bus, each with a fold of the χ claim. Then `a_0, a_1` and
`ρ`, one cubic round for each row variable with the cover `B̂_0, B̂_2, B̂_4` and `ξ` of each table after its row
variables, one quadratic round for each slot variable, and the values of the three stacks at the point. The verifier
leaves one claim on each of `C1`, `C2` and `F`.
-/

namespace Spec.Pi1

open LeanVM.Parameters Spec.Scalar.Channel
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.Scalar (Channel zero one square sumList sumMap eqKernel dot polyEval nextScalars)
open Spec.Transcript (rootHeadOfBytes scalarOfBytes)

/-- What the verifier leaves, the claim that the commitment `root` has the value `value` at `point` (`Claim`). -/
structure Claim (S : Type) where
  root : S × S
  point : List S
  value : S

/-- `root_halves`, a 40-byte root as two scalars. These are its bytes `0..16` (`c1` then `c0`) and its bytes
`16..40` as a scalar. -/
def rootHalves (root : Bytes) : E × E := (rootHeadOfBytes (root.take 16), scalarOfBytes ((root.drop 16).take 24))

section With

variable {m : Type → Type} [Monad m] (π : LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState)

/-- The seed of the chain, over `π` (`seed`). This is the state of the name, the `IV_π1` of the setup and the public
input. -/
def seedWith (iv publicInput : Bytes) : m Bytes := Spec.Transcript.seedWith π (ascii "leanVM-middle-v1") iv publicInput

end With

/-- The seed of the chain over Keccak-f[1600] (`seed`). -/
def seed (iv publicInput : Bytes) : Bytes := Id.run (seedWith keccakPerm iv publicInput)

section Generic

variable {S : Type} {M : Type → Type} [Monad M] [Channel S M] [Inhabited S]

/-- One sumcheck round of `degree` (`round`). The stream gives `c_0` and the coefficients from `c_2` on, `c_1` makes
`p(0) + p(1)` the target, and the result is `p` at the drawn point, which joins `point`. -/
def round (target : S) (degree : Nat) (point : List S) : M (S × List S) := do
  let sent ← nextScalars degree
  let x ← sample
  let point := point ++ [x]
  let linear ← add target (← sumList (sent.drop 1))
  let coefficients := [sent[0]!, linear] ++ sent.drop 1
  pure (← polyEval coefficients x, point)

/-- The verifier of π1 of the circuit of `layout`, with the words `input` of the public input
(`P_0 … P_3`), on a chain from `seed` (`verify`). It leaves one claim on each of `C1`, `C2` and `F`, in this order. -/
def verify (layout : Layout) (input : List S) : M (List (Claim S)) := do
  let first ← nextRoot
  let bytecodePoint ← nextScalars layout.bytecode.vars
  let bytecodeValue ← nextScalar
  let drawn ← sampleWide 5
  let (alpha, zeta, gamma, u, v) := (drawn[0]!, drawn[1]!, drawn[2]!, drawn[3]!, drawn[4]!)
  let second ← nextRoot
  let drawn ← sampleWide 2
  let (t, eta) := (drawn[0]!, drawn[1]!)
  let ports := input ++ bytecodePoint ++ [bytecodeValue]
  let bus ← bus layout ports ⟨alpha, zeta, gamma, t, eta⟩

  -- The bus rounds on the low bits of the pair index, each with a fold of the packed χ claim `ν`.
  let (nu, delta) := (← Generic.roundConstants layout.packs u v, ← zero)
  let (nu, delta, rb, lambdas) ← Keccak.folds.foldlM (fun (nu, delta, rb, lambdas) n ↦ do
    let sent ← nextScalars 3
    let (c0, c2, message) := (sent[0]!, sent[1]!, sent[2]!)
    let drawn ← sampleWide 2
    let (r, lambda) := (drawn[0]!, drawn[1]!)
    let delta ← polyEval [c0, ← add delta c2, c2] r
    let nu ← add nu (← add (← Generic.psi message n) (← mul lambda message))
    pure (nu, delta, rb ++ [r], lambdas ++ [lambda])) (nu, delta, [], [])
  let a ← nextScalars 2
  let rho ← sample
  let (form, bus) ← bus.combine rb a rho layout.bytecode bytecodePoint
  let rho2 ← square rho
  let target ← add nu (← mul rho a[0]!)
  let target ← add target (← mul rho2 a[1]!)
  let target ← add target (← mul (← mul rho2 rho) delta)
  let target ← add target (← mul (← square rho2) bytecodeValue)
  let target ← add target form.constant

  -- The joint sumcheck folds the rows, checks the cover of each table after its rows and folds the slots. From the
  -- first cover on, `slots` holds the weights of `C1` on the variables left.
  let packs := layout.packs
  let factors ← Generic.factors lambdas
  -- The first cover is that of the table of the fewest row variables, after round `cut`.
  let cut := (packs.tables.map (·.rowVars)).foldl min layout.rows
  let (target, r, slots) ← (List.range layout.rows).foldlM (fun (target, r, slots) i ↦ do
    let (target, r) ← round target 3 r
    let slots ← if cut ≤ i then (List.range (2 ^ (layout.rows + layout.slots - (i + 1)))).mapM fun k ↦ do
        add slots[2 * k]! (← mul r[i]! (← add slots[2 * k]! slots[2 * k + 1]!))
      else pure slots
    match packs.tables.find? (·.rowVars == i + 1) with
    | none => pure (target, r, slots)
    | some table => do
      let even ← nextScalars 3
      let xi ← sample
      let slots ← if i + 1 = cut then do
          let zeros := List.replicate (2 ^ (layout.rows + layout.slots - (i + 1))) (← zero)
          pure (zeros.set (packs.bWords >>> (i + 1)) (← Generic.rawTerminal packs u v factors r))
        else pure slots
      let weights ← Generic.terminal table u v factors r
      let a := table.start >>> (i + 1)
      let columns ← (List.range 5).mapM fun k ↦ add slots[a + k]! weights.linear[k]!
      let (columns, covered) ← Generic.cover columns weights.product even xi
      let slots ← (List.range 5).foldlM (fun slots k ↦ pure (slots.set (a + k) columns[k]!)) slots
      pure (← add target covered, r, slots)) (target, [], [])
  let (target, r) ← (List.range layout.slots).foldlM (fun (target, r) _ ↦ round target 2 r) (target, r)
  let values ← nextScalars 3
  let stackWeights ← bus.weights form r
  let stackWeights := stackWeights.set c1
    (← add stackWeights[c1]! (← dot slots (← eqKernel (r.drop layout.rows)).toList))
  let total ← sumMap (List.range 3) fun g ↦ do
    mul stackWeights[g]! (← extend values[g]! (r.drop layout.stacks[g]!))
  requireZero (← add target total)
  let roots := [first, second, (← const (rootHalves layout.fixed).1, ← const (rootHalves layout.fixed).2)]
  pure ((List.range 3).map fun g ↦ ⟨roots[g]!, r.take layout.stacks[g]!, values[g]!⟩)

end Generic

end Spec.Pi1

end
