-- Transcribed from `crates/leanvm/rec_1/src/prover.rs`, `prover/{linear,quadratic}.rs` and
-- `crates/leanvm/packed_chi/src/prover/cubic.rs`.
module

public import Spec.Pi1.Verifier
public import Spec.Pi1.Prover.Second
public import Spec.Pi1.Prover.Weights
public import Spec.LeanPcs.Prover
public import Spec.Frame.Oracle
public import Spec.Record

/-!
# π1's prover

`crates/leanvm/rec_1/src/prover.rs` (`prove`, `second_stack`, `sumcheck`, `fold_rounds`) at the level of its
values, with the witness of the circuit an input. The prover commits `C1` (`c1Words`), writes its root and the
bytecode's point and value and draws `α, ζ, γ, u, v`, commits `C2` (`secondStack`), writes its root and draws `t, η`.
Then the bus rounds, each with a fold of the χ claim (`foldRounds`), the bus pairs' `a`, the row rounds of the joint
sumcheck with the cover of each table after its rows, the slot rounds and the stacks' values at the point (`sumcheck`).
The claims are the verifier's reading of the stream (`claimsOf`), each opened once by leanPCS's prover (`openingWith`).

A round's message is the true round polynomial's `c_0, c_2` and, in a row round, `c_3`. Its tables are folded at each
challenge, the low variable first (`fold`). The joint sum is the χ terms of each table on its rows of `C1`, the products
of two tables `L_x B(x)` and of three `H'_x B(x + 1) B(x + 2)`, the raw weights against the raw lanes, and the combined
form's weights against the three stacks (`formTables`). The Rust's streaming, tiles, bit sums and file mapping are not
here.

Deviations from the Rust, with the same bytes: the public input is an argument, which the Rust reads from the first
four ports, and the claims are those that the verifier reads on the stream, which the Rust makes from its point and
values.
-/

@[expose] public section

namespace Spec.Pi1.Prover

open Spec LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1.Keccak
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.Transcript (KeccakChannel ChannelM)
open Spec.VerifierCircuit (Circuit)

/-! ## The writer -/

/-- The channel after `bytes` are written and read (`ChainWriter::send`). -/
def writeBytes (c : KeccakChannel) (bytes : Bytes) : KeccakChannel :=
  { c with stream := c.stream ++ bytes.toArray, cursor := c.cursor + bytes.length }

/-- The channel after the scalars `values` are written. -/
def send (c : KeccakChannel) (values : List E) : KeccakChannel := writeBytes c (values.flatMap Spec.Chain.scalarBytes)

/-! ## Sums of products of tables -/

/-- A table folded at `r`, pair `i` to `t_(2i) + r (t_(2i) + t_(2i+1))`, zero past its end. -/
def fold (t : Array E) (r : E) : Array E :=
  Array.ofFn (n := (t.size + 1) / 2) fun i ↦
    let a := t.getD (2 * i.val) 0
    a + r * (a + t.getD (2 * i.val + 1) 0)

/-- `c_0, c_2` of the round polynomial of `Σ_i a_i b_i` (`Quadratic::message`). -/
def pairMessage (a b : Array E) : E × E :=
  (List.range ((max a.size b.size + 1) / 2)).foldl (fun (c0, c2) i ↦
    let (a0, a1) := (a.getD (2 * i) 0, a.getD (2 * i + 1) 0)
    let (b0, b1) := (b.getD (2 * i) 0, b.getD (2 * i + 1) 0)
    (c0 + a0 * b0, c2 + (a0 + a1) * (b0 + b1))) (0, 0)

/-- `c_0, c_2, c_3` of the round polynomial of `Σ_i a_i b_i c_i`. -/
def tripleMessage (a b c : Array E) : E × E × E :=
  (List.range ((max a.size (max b.size c.size) + 1) / 2)).foldl (fun (c0, c2, c3) i ↦
    let (a0, a1) := (a.getD (2 * i) 0, a.getD (2 * i) 0 + a.getD (2 * i + 1) 0)
    let (b0, b1) := (b.getD (2 * i) 0, b.getD (2 * i) 0 + b.getD (2 * i + 1) 0)
    let (e0, e1) := (c.getD (2 * i) 0, c.getD (2 * i) 0 + c.getD (2 * i + 1) 0)
    (c0 + a0 * b0 * e0, c2 + (a1 * b1 * e0 + a1 * b0 * e1 + a0 * b1 * e1), c3 + a1 * b1 * e1)) (0, 0, 0)

/-- The joint sum's tables: products of two tables and of three. -/
structure Joint where
  pairs : List (Array E × Array E)
  triples : List (Array E × Array E × Array E)

/-- **The round's message** `c_0, c_2, c_3` of the joint sum. -/
def Joint.message (J : Joint) : E × E × E :=
  let (p0, p2) := J.pairs.foldl (fun (c0, c2) (a, b) ↦ let m := pairMessage a b; (c0 + m.1, c2 + m.2)) (0, 0)
  J.triples.foldl (fun (c0, c2, c3) (a, b, c) ↦ let m := tripleMessage a b c; (c0 + m.1, c2 + m.2.1, c3 + m.2.2))
    (p0, p2, 0)

/-- The joint sum's tables folded at `r` (`bind`). -/
def Joint.bind (J : Joint) (r : E) : Joint :=
  ⟨J.pairs.map fun (a, b) ↦ (fold a r, fold b r), J.triples.map fun (a, b, c) ↦ (fold a r, fold b r, fold c r)⟩

/-! ## The bus on the stacks -/

/-- A computation of the verifier on `E` that reads and draws nothing, run to its value. -/
def runPure {α : Type} (x : ChannelM Id α) : Option α :=
  match ((x.run pure).run.run default).1 with
  | .ok a => some a
  | .error _ => none

/-- The weights of a point on its column's words, `eq` at the coordinates or `1`. -/
def pointWeights (point : Point E) : Nat → E :=
  match point with
  | .eq p => let kernel := eqKernel p; fun i ↦ kernel.getD (i % kernel.size) 0
  | .sum => fun _ ↦ 1

/-- The value of read `j` of the bus at the stacks `S`, its column's words against its point's weights. -/
def readValue (b : Bus E) (S : Nat → Array K) (j : Nat) : E :=
  let read := b.reads[j]!
  let c := read.column
  let weight := pointWeights (b.points.getD read.point .sum)
  (List.range (2 ^ c.vars)).foldl (fun acc i ↦ acc + scale ((S c.stack).getD (c.offset + i) 0) (weight i)) 0

/-- A form's value at the stacks, with the reads' values `reads` computed once. -/
def formValue (b : Bus E) (S : Nat → Array K) (reads : Array E) (form : Aff E) : E :=
  form.constant + (form.terms.map fun (j, k) ↦ k * if h : j < reads.size then reads[j] else readValue b S j).sum

/-- **The combined form's weights** on each word of each stack of `2^vars g` words. Each read of a column puts its
coefficient times its point's weight on the column's words. -/
def formTables (b : Bus E) (form : Aff E) (vars : Nat → Nat) : Array (Array E) :=
  let weights := b.points.map pointWeights
  form.terms.foldl (fun t (j, k) ↦
    let c := b.reads[j]!.column
    let weight := weights.getD b.reads[j]!.point fun _ ↦ 1
    t.modify c.stack fun table ↦ (List.range (2 ^ c.vars)).foldl (fun table i ↦
      table.modify (c.offset + i) (· + k * weight i)) table)
    (Array.ofFn (n := 3) fun g ↦ Array.replicate (2 ^ vars g) 0)

/-! ## The prover -/

section With

variable {m : Type → Type} [Monad m] (fs π : KeccakState → m KeccakState)

/-- **The bus rounds** (`fold_rounds`): six rounds of the bus pairs' sum, each with a fold of the twists `t_k`. Each
message is `c_0, c_2` and the fold's message, and each draws `r, λ`. -/
def foldRounds (pairs : Array E × Array E) (t : Array E) (c : KeccakChannel) :
    m (Array E × List E × List E × KeccakChannel) := do
  let (_, (x, _), rb, lambdas, c) ← folds.foldlM (fun (t, (x, y), rb, lambdas, c) _ ↦ do
    let (c0, c2) := pairMessage x y
    let (drawn, c) ← (send c [c0, c2, upper t]).sampleWideWith fs 2
    let (r, lambda) := (drawn.getD 0 0, drawn.getD 1 0)
    pure (halve t lambda, (fold x r, fold y r), rb ++ [r], lambdas ++ [lambda], c)) (t, pairs, [], [], c)
  pure (x, rb, lambdas, c)

/-- **The slot rounds**: one quadratic round of the joint sum a slot variable. -/
def slotRounds (slots : Nat) (J : Joint) (c : KeccakChannel) : m (List E × KeccakChannel) := do
  let (_, r, c) ← (List.range slots).foldlM (fun (J, r, c) _ ↦ do
    let (c0, c2, _) := Joint.message J
    let (x, c) ← (send c [c0, c2]).sampleWith fs
    pure (Joint.bind J x, r ++ [x], c)) (J, [], c)
  pure (r, c)

/-- **The tail of the stream** (`sumcheck`) after `t, η`, from the stacks `S` and the public values `ports`: the bus
rounds, `a` and `ρ`, the row rounds with the cover and `ξ` of each table after its rows, the slot rounds and the
stacks' values at the point. A table's χ terms leave the joint sum at its cover, where the cover's weights join `C1`'s
weights, and the raw lanes' at the first cover. -/
def sumcheck (layout : Layout) (S : Nat → Array K) (ports : List E) (draws : List E) (c : KeccakChannel) :
    m KeccakChannel := do
  let x (i : Nat) : E := draws.getD i 0
  let (u, v) := (x 3, x 4)
  let packs := layout.packs
  let tables := packs.tables
  let vars (g : Nat) : Nat := layout.stacks.getD g 0
  let b := (runPure (bus layout ports ⟨x 0, x 1, x 2, x 5, x 6⟩)).getD ⟨#[], #[], #[]⟩
  let reads := Array.ofFn (n := b.reads.size) fun j ↦ readValue b S j
  let pair (side : Nat) := Array.ofFn (n := 2 ^ 7) fun s ↦ match b.pairs[s.val]? with
    | some (f, g) => formValue b S reads (if side = 0 then f else g)
    | none => 0
  let weights := Weights.new v
  let linear := tables.map (linearTables packs u weights)
  let (xFolded, rb, lambdas, c) ← foldRounds fs (pair 0, pair 1) (terms packs u weights (S c1) linear) c
  let a := [xFolded.getD 0 0, xFolded.getD 1 0]
  let (rho, c) ← (send c a).sampleWith fs
  let point := (ports.drop inputPorts).dropLast
  let (form, b') := (runPure (Bus.combine b rb a rho layout.bytecode point)).getD (default, b)
  let f := factors lambdas
  let words (g : Nat) : Array E := Array.ofFn (n := 2 ^ vars g) fun i ↦ ofK ((S g).getD i 0)
  let formWeights := formTables b' form vars
  let column (t : Table) (σ : Nat) : Array E :=
    Array.ofFn (n := 2 ^ t.rowVars) fun i ↦ ofK ((S c1).getD (t.start + σ * 2 ^ t.rowVars + i) 0)
  let first := (tables.map (·.rowVars)).foldl min layout.rows
  let chi (t : Table) (lin : Array (Array E)) : Joint :=
    let products := productTables packs u weights t f
    ⟨(List.range 5).map (fun k ↦ ((lin.getD k #[]).map (f.getD 0 0 * ·), column t k)),
      (List.range 5).map fun k ↦ (products.getD k #[], column t ((k + 1) % 5), column t ((k + 2) % 5))⟩
  let raw := (rawTable packs u weights f first,
    Array.ofFn (n := 2 ^ first) fun i ↦ ofK ((S c1).getD (packs.bWords + i) 0))
  let J : Joint := ⟨(List.range 3).map (fun g ↦ (formWeights.getD g #[], words g)) ++ [raw], []⟩
  let (J, _, rowPoint, c) ← (List.range layout.rows).foldlM (fun (J, chis, r, c) _ ↦ do
    let live := (tables.zip chis).filter fun (t, _) ↦ r.length < t.rowVars
    let (c0, c2, c3) := live.foldl (fun (c0, c2, c3) (_, K) ↦
      let (k0, k2, k3) := Joint.message K
      (c0 + k0, c2 + k2, c3 + k3)) (Joint.message J)
    let (y, c) ← (send c [c0, c2, c3]).sampleWith fs
    let r := r ++ [y]
    let (J, chis) := (J.bind y, (tables.zip chis).map fun (t, K) ↦ if r.length ≤ t.rowVars then K.bind y else K)
    match (tables.zip chis).find? fun (t, _) ↦ t.rowVars == r.length with
    | none => pure (J, chis, r, c)
    | some (t, K) =>
      let values := (List.range 5).map fun k ↦ ((K.pairs.getD k default).2).getD 0 0
      let even := [values.getD 0 0, values.getD 2 0, values.getD 4 0]
      let (xi, c) ← (send c even).sampleWith fs
      let w := terminal t u v f r
      let (cover, _) := Keccak.cover w.linear w.product even xi
      let at_ := t.start >>> r.length
      -- The raw lanes' weight joins `C1`'s weights at the first cover.
      let (pairs, rawWeight) := if r.length = first then (J.pairs.take 3, ((J.pairs.getD 3 default).1).getD 0 0)
        else (J.pairs, 0)
      let pairs := pairs.mapIdx fun g (weight, W) ↦ if g = c1 then
          ((List.range 5).foldl (fun weight σ ↦ weight.modify (at_ + σ) (· + cover σ))
            (if r.length = first then weight.modify (packs.bWords >>> r.length) (· + rawWeight) else weight), W)
        else (weight, W)
      pure (⟨pairs, []⟩, chis, r, c)) (J, (tables.zip linear).map (fun (t, lin) ↦ chi t lin), [], c)
  let (slotPoint, c) ← slotRounds fs layout.slots J c
  let r := rowPoint ++ slotPoint
  let values := (List.range 3).map fun g ↦ wordsAt (fun i ↦ (S g).getD i 0) (r.take (vars g))
  pure (send c values)

/-- The shape of the commitment of stack `g`. -/
def stackShape (layout : Layout) (g : Nat) : Spec.LeanPcs.Shape := ⟨layout.stacks.getD g 0⟩

/-- A stack's words as leanPCS's vector. -/
def stackVector (shape : Spec.LeanPcs.Shape) (W : Array K) : Vector K (2 ^ shape.n) := Vector.ofFn fun x ↦ W.getD x 0

/-- **The stream** of the witness (`prove` up to `on_stream`) with the commitments of `C1` and `C2`, its chain over
`fs`, its commitments over `π`. -/
def streamWith (setup : Setup) (circuit : Circuit) (witness : Array UInt64) (iv publicInput : Bytes) :
    m (Option (Bytes × Spec.LeanPcs.Prover.Committed (stackShape setup.layout c1) ×
      Spec.LeanPcs.Prover.Committed (stackShape setup.layout c2))) := do
  let L := setup.layout
  let W1 := c1Words setup circuit witness
  let ports := Prover.ports circuit witness
  let some first ← Spec.LeanPcs.Prover.commit π (stackShape L c1) (stackVector _ W1) | pure none
  let seed ← seedWith fs iv publicInput
  let (front, c) ← (writeBytes (KeccakChannel.start seed []) (Spec.LeanPcs.digestBytes first.commitment.root ++
    (ports.drop inputPorts).flatMap Spec.Chain.scalarBytes)).sampleWideWith fs 5
  let W2 := secondStack setup W1 (front.getD 0 0) (front.getD 1 0) (front.getD 2 0)
  let some second ← Spec.LeanPcs.Prover.commit π (stackShape L c2) (stackVector _ W2) | pure none
  let (tw, c) ← (writeBytes c (Spec.LeanPcs.digestBytes second.commitment.root)).sampleWideWith fs 2
  let S (g : Nat) : Array K := if g = c1 then W1 else if g = c2 then W2 else setup.fixed
  let c ← sumcheck fs L S ports (front ++ tw) c
  pure (some (c.stream.toList, first, second))

/-- **The verifier's claims** on a stream (`claims` before `pcs`). -/
def claimsOf (layout : Layout) (iv publicInput stream : Bytes) : m (Option (List (Claim E))) := do
  let seed ← seedWith fs iv publicInput
  let run := (verify layout (Spec.Record.publicWords publicInput) : ChannelM m (List (Claim E))).run fs
  let (result, c) ← run.run.run (KeccakChannel.start seed stream)
  pure <| match result with
    | .ok claims => if c.cursor = c.stream.size ∧ c.zeros.all (· == 0) then some claims else none
    | .error _ => none

/-- **An opening of a claim** (`open_once`), the claim's bytes and leanPCS's proof at the point. -/
def openingWith {shape : Spec.LeanPcs.Shape} (com : Spec.LeanPcs.Prover.Committed shape) (point : List E) :
    m (Option (Bytes × Bytes)) := do
  let p : Vector E shape.n := Vector.ofFn fun i ↦ point.getD i 0
  let some proof ← Spec.LeanPcs.Prover.prove π com p | pure none
  pure (some (Spec.LeanPcs.claimBytes shape com.commitment (com.claimAt p), proof))

/-- **π1's prover** (`prove`) of the circuit with the setup, on the witness, with the chain's initial value and the
public input. It gives the stream and one opening of each claim, on `C1`, `C2` and `F`. -/
def prove (setup : Setup) (circuit : Circuit) (witness : Array UInt64) (iv publicInput : Bytes) :
    m (Option (Bytes × Vector (Bytes × Bytes) 3)) := do
  let some (stream, first, second) ← streamWith fs π setup circuit witness iv publicInput | pure none
  let some fixed ← Spec.LeanPcs.Prover.commit π (stackShape setup.layout f) (stackVector _ setup.fixed) | pure none
  match ← claimsOf fs setup.layout iv publicInput stream with
  | some [k1, k2, k3] =>
    let some o1 ← openingWith π first k1.point | pure none
    let some o2 ← openingWith π second k2.point | pure none
    let some o3 ← openingWith π fixed k3.point | pure none
    pure (some (stream, #v[o1, o2, o3]))
  | _ => pure none

end With

end Spec.Pi1.Prover

end
