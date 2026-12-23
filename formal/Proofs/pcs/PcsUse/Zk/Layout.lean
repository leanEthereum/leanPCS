module

public import Security.LeanPcs
public import Spec.Schemes.LeanPcsProver

/-!
# Masked layouts

leanPCS's zero-knowledge statement (`Security/LeanPcs.lean`, `LeanPcs.ZeroKnowledge`) is about one
layout, `LeanPcs.Zk.table`: data of `2^n` words in a table of `2^(n+2)` words whose other words are
uniform. Its proof (vendored leanVM `3f48028f`, `LeanVM/Pcs/Zk`) reads that layout only through
the facts `AlgFacts` and a few lemmas on the rows. This module states the same game for any
**masked layout** (`ZkLayout`): the data of `dataLen n` words and a table of `2^(n+2)` uniform
words, the masks, are embedded, `K`-linearly, into the committed table of `2^(n+2)` words; a data point
`p ∈ E^n` is a point `ZkLayout.point p` of the table, at which the table's value is the data's
value `ZkLayout.value data p`, whatever the masks. One plain leanPCS opening of the table at that
point is then simulated from that value (`zeroKnowledge_holds`, `Main.lean`), given the
facts of `Facts.lean`.

* `ZkLayout`: the layout, its admitted shapes (`Valid`), the points that hide the data, the
  challenges for which the proof's algebra holds (`good`) and the probabilities that they fail.
* `maskedCommit`, `maskedProve`: the honest commitment and opening in the layout, as
  `LeanPcs.Prover.Zk.commit`, `LeanPcs.Prover.Zk.prove` (`Spec/Schemes/LeanPcsProver.lean`) with
  `ZkLayout.table`, `ZkLayout.point`, `ZkLayout.hides`: the prover commits again while the
  out-of-domain point has a coordinate in `K`, and gives no opening when the point does not hide
  the data or a fold challenge of level `0` is in `K`.
* `ZeroKnowledgeChoice`, `realWorld`, `idealWorld`, `ZeroKnowledge`: `LeanPcs`'s in the layout,
  the data `dataLen n` words, the bound a parameter.

At `LeanPcs.Zk.table` these are the statement's (`Instance.lean`).
-/

@[expose] public section

namespace LeanPcs.Zk.Masked

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-- **The challenges the view of level `0` depends on**: the batching challenge, the fold
challenges of level `0`, in order, and the opened positions of level `0`. -/
structure Level0Coins where
  epsilon : E
  alphas : List E
  queries : List Nat

/-- The value of the multilinear extension of a table of words at a point. -/
def evalWords {m : Nat} (words : Vector K (2 ^ m)) (point : List E) : E :=
  multilinearEval (words.toList.map ofK) point

/-- The sum of two tables of words, word by word. -/
def addWords {m : Nat} (a b : Vector K m) : Vector K m := Vector.zipWith (· + ·) a b

/-- **A masked layout.** For data of `dataLen n` words, at a rate exponent the layout admits (`Valid`,
which implies leanPCS's `ZkValid`), the committed table of `2^(n+2)` words is `table data masks`,
`K`-linear in the data and the masks together (`table_add`), the masks a table of `2^(n+2)` uniform
words of which the layout may use only some. A claim on the data at a point `p` is the claim on
the table at `point p`; `value data p` is the value the claim reveals (`Facts.layoutEval`). An
opening is made only at a point that hides the data (`hides`). `good` are the challenges for which
the layout's algebra completes the data's difference into an invisible table (`Facts.lean`), and
`goodError`, `leafError` bound the probability that fresh challenges are not good
(`ZkLayoutRare`). `oodOk` are the out-of-domain points at which masks alone set the first round
message; good challenges have one, so the probability of the others is part of `goodError`. -/
class ZkLayout where
  /-- The admitted data sizes and rate exponents. -/
  Valid : Nat → Nat → Prop
  /-- Whether a shape is admitted is decidable. -/
  decValid : ∀ n logInvRate, Decidable (Valid n logInvRate)
  /-- An admitted shape admits leanPCS's zero-knowledge layout's table size. -/
  valid_zk : ∀ {n logInvRate : Nat}, Valid n logInvRate → ZkValid n logInvRate
  /-- The number of data words at `n`. -/
  dataLen : Nat → Nat
  /-- The committed table of the data and the masks. -/
  table : {n : Nat} → Vector K (dataLen n) → Vector K (2 ^ (n + 2)) → Vector K (2 ^ (n + 2))
  /-- The table is additive in the data and the masks together. -/
  table_add : ∀ {n : Nat} (data data' : Vector K (dataLen n))
    (masks masks' : Vector K (2 ^ (n + 2))),
    table (addWords data data') (addWords masks masks') =
      addWords (table data masks) (table data' masks')
  /-- The table's point of a data point. -/
  point : {n : Nat} → Vector E n → Vector E (n + 2)
  /-- Whether a data point hides the data: the honest prover opens only at such points. -/
  hides : {n : Nat} → Vector E n → Bool
  /-- The value of the data at a data point, which the claim reveals. -/
  value : {n : Nat} → Vector K (dataLen n) → Vector E n → E
  /-- Words of a row (`17` of them in leanPCS's layout) that masks alone move freely (`Facts`). -/
  rowBlock : List K → List K
  /-- The out-of-domain points at which masks alone set the first round message
  (`ZkLayoutFacts.firstMessage`); good challenges have such a point (`ZkLayoutFacts.oodOk_of_good`). -/
  oodOk : List E → Prop
  /-- The challenges of an opening at which the layout's algebra holds. -/
  good : (n logInvRate : Nat) → Vector E n → List E → Level0Coins → Prop
  /-- A bound on the probability that fresh challenges are not good. -/
  goodError : Rat
  /-- A bound on the probability that adding a leaf to the opened positions makes them not good. -/
  leafError : Rat
  goodError_nonneg : 0 ≤ goodError
  leafError_nonneg : 0 ≤ leafError

instance ZkLayout.instDecidableValid [ZkLayout] (n logInvRate : Nat) :
    Decidable (ZkLayout.Valid n logInvRate) :=
  ZkLayout.decValid n logInvRate

/-- An admitted shape admits leanPCS's zero-knowledge layout's table size. -/
theorem ZkLayout.Valid.zk [ZkLayout] {n logInvRate : Nat} (h : ZkLayout.Valid n logInvRate) :
    ZkValid n logInvRate :=
  ZkLayout.valid_zk h

/-! ## The honest prover in the layout -/

section Run

variable [ZkLayout] {M : Type → Type} [Monad M] (π : KeccakState → M KeccakState)

/-- **The honest commitment to data in the layout**, over `π`, at the rate exponent `logInvRate`,
with the prover's coins `masks`, each a table of uniform words: `LeanPcs.Prover.Zk.commit` with
`ZkLayout.table`. It commits to the table of the data and the first masks, and takes the next masks
while the commitment's out-of-domain point has a coordinate in `K`. -/
def maskedCommit {n : Nat} (logInvRate : Nat) (data : Vector K (ZkLayout.dataLen n)) :
    List (Vector K (2 ^ (n + 2))) → M (Option (LeanPcs.Prover.Committed ⟨n + 2, logInvRate⟩))
  | [] => pure none
  | masks :: rest => do
    if n + 2 < LeanPcs.Zk.minVariables then return none
    let some committed ← LeanPcs.Prover.commit π ⟨n + 2, logInvRate⟩
      (ZkLayout.table data masks) | pure none
    let oodPoint ← oodPointWith π ⟨n + 2, logInvRate⟩ committed.commitment.root
    if oodPoint.all fun x ↦ !inK x then return some committed
    maskedCommit logInvRate data rest

/-- **The honest opening of data in the layout**, over `π`, at the point `p` of the data: the
opening of the table at `ZkLayout.point p` (`LeanPcs.Prover.prove`), as
`LeanPcs.Prover.Zk.prove`. It is none if `p` does not hide the data, if `prove` gives none, or if a
fold challenge of level `0` of the opening lies in `K`. -/
def maskedProve {n logInvRate : Nat} (committed : LeanPcs.Prover.Committed ⟨n + 2, logInvRate⟩)
    (p : Vector E n) :
    M (Option Proof) := do
  if !ZkLayout.hides p then return none
  let point := ZkLayout.point p
  let some proof ← LeanPcs.Prover.prove π committed point | pure none
  let some folds ← verifyFoldsWith π ⟨n + 2, logInvRate⟩ committed.commitment
    (committed.claimAt point) proof | pure none
  return if (folds.take Whir.initialFold).all fun x ↦ !inK x then some proof else none

end Run

/-! ## The game -/

section Game

variable [ZkLayout]

/-- **A distinguisher's choice** in the layout: `LeanPcs.ZeroKnowledgeChoice` with data of
`ZkLayout.dataLen n` words. -/
structure ZeroKnowledgeChoice where
  n : Nat
  logInvRate : Nat
  data : Vector K (ZkLayout.dataLen n)
  choosePoint : Commitment → Rpm.Comp (Vector E n × (Option Proof → Rpm.Comp Bool))

/-- A distinguisher in the random-permutation model: a computation of the model that outputs its
choice. -/
abbrev ZeroKnowledgeDistinguisher : Type := Rpm.Comp ZeroKnowledgeChoice

/-- **The distinguisher makes at most `Q` calls of `π` and `π⁻¹` on every path**, over its three
phases together, as `LeanPcs.ZeroKnowledgeDistinguisher.CallsAtMost`. -/
def ZeroKnowledgeDistinguisher.CallsAtMost (distinguisher : ZeroKnowledgeDistinguisher)
    (Q : Nat) : Prop :=
  distinguisher.QueryCostWithin Rpm.permutationCallCost Q fun choice rest ↦
    ∀ commitment, (choice.choosePoint commitment).QueryCostWithin Rpm.permutationCallCost rest
      fun (_, decide) left ↦ ∀ proof, (decide proof).QueryCostAtMost Rpm.permutationCallCost left

/-- **The real world** in the layout: `LeanPcs.realWorld` with `ZkLayout.Valid` and the layout's
prover. -/
def realWorld (distinguisher : ZeroKnowledgeDistinguisher) : Rpm.Comp Bool := do
  let choice ← distinguisher
  if ZkLayout.Valid choice.n choice.logInvRate then
    let masks ← Rpm.liftCoins (draws zkAttempts (uniformTable (choice.n + 2)))
    match ← maskedCommit Rpm.queryPermutation choice.logInvRate choice.data masks with
    | none => pure false
    | some committed =>
      let (p, decide) ← choice.choosePoint committed.commitment
      decide (← maskedProve Rpm.queryPermutation committed p)
  else
    pure false

/-- **The ideal world** in the layout: `LeanPcs.idealWorld` with `ZkLayout.Valid`, the simulator
given the claim's value `ZkLayout.value`. -/
def idealWorld (simulator : Simulator) (distinguisher : ZeroKnowledgeDistinguisher) :
    Rpm.Coins Bool :=
  let run : StateT simulator.State Rpm.Coins Bool := do
    let choice ← distinguisher.interp simulator.handle
    if ZkLayout.Valid choice.n choice.logInvRate then
      let commitment ← fun state ↦ simulator.commit state choice.n choice.logInvRate
      let (p, decide) ← (choice.choosePoint commitment).interp simulator.handle
      let value := ZkLayout.value choice.data p
      let proof ← fun state ↦
        simulator.prove state choice.n choice.logInvRate commitment p value
      (decide proof).interp simulator.handle
    else
      pure false
  run.run' simulator.start

/-- **Zero knowledge in the layout**, for the simulator `simulator`, within `bound`: for a
distinguisher of at most `Q` calls of `π` and `π⁻¹` on every path, the probabilities that it
outputs `true` in the real world, against the lazily sampled permutation, and in the ideal world
differ by at most `bound Q`. -/
def ZeroKnowledge (simulator : Simulator) (bound : Nat → Rat) : Prop :=
  ∀ (distinguisher : ZeroKnowledgeDistinguisher) (Q : Nat),
    distinguisher.CallsAtMost Q →
    Rpm.Pr (Rpm.run (realWorld distinguisher)) (· = true) -
        Rpm.Pr (idealWorld simulator distinguisher) (· = true) ≤ bound Q ∧
      Rpm.Pr (idealWorld simulator distinguisher) (· = true) -
        Rpm.Pr (Rpm.run (realWorld distinguisher)) (· = true) ≤ bound Q

end Game

end LeanPcs.Zk.Masked

end
