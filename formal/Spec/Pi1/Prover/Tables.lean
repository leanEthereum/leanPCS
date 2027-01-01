-- Transcribed from `crates/leanvm/rec_1/src/prover/tables.rs` and `crates/leanvm/packed_chi/src/prover/witness.rs`.
module

public import Spec.Pi1.Setup
public import Spec.Membership.Domain

/-!
# π1's prover, the tables of `C1`

`crates/leanvm/rec_1/src/prover/tables.rs` (`Tables::new`, `Tables::write`) and `witness.rs` (`write`) at the level of
their values. The witness of the circuit is an input. `trace` gives `B(0) … B(4)` and the raw lanes of the calls,
`c1Words` adds each column of `C1` in basis `B`, and `ports` gives the public values.

A column of `2^v` words in basis `B` takes its values at `o + ω_i` (`valuesOn`, the Rust's `to_cosets` at one offset).
A table's multilinear extension at a point is its words against `eqKernel` (`wordsAt`).
-/

@[expose] public section

namespace Spec.Pi1.Prover

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1.Keccak
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit (Circuit Gate)
open Spec.Pi1 (bCoefficients subsetSums)

/-! ## Columns and points -/

/-- `ofK k * x`, limb by limb. -/
def scale (k : K) (x : E) : E := ⟨k * x.c0, k * x.c1, k * x.c2⟩

/-- `eq_kernel(r)`, entry `i` is `eqAt r i`, the low coordinate first. -/
def eqKernel (r : List E) : Array E :=
  r.foldl (fun t x ↦ t.map (· * (1 + x)) ++ t.map (· * x)) #[1]

/-- The words `w` against a kernel, `Σ_i kernel_i w_i`. -/
def kernelDot (kernel : Array E) (w : Nat → K) : E :=
  (List.range kernel.size).foldl (fun acc i ↦ acc + scale (w i) (kernel.getD i 0)) 0

/-- The multilinear extension at `r` of the words `w`, `Σ_i eq(r, i) w_i` over `i < 2^|r|`. -/
def wordsAt (w : Nat → K) (r : List E) : E := kernelDot (eqKernel r) w

/-- The words `w` of a column of `2^v` words in basis `B` at the points `o + ω_i`, `i < 2^v` (`to_cosets`). -/
def valuesOn (v : Nat) (o : K) (w : Array K) : Array K := Spec.Membership.values v o (subsetSums v w)

/-- The words in basis `B` of a column with the values `values` on `V_v` (`to_basis`). -/
def basisWords (v : Nat) (values : Nat → K) : Array K := bCoefficients v (Array.ofFn (n := 2 ^ v) fun i ↦ values i)

/-- The words in basis `B` of a column with the values `values` on `β_v + V_v`. -/
def cosetWords (v : Nat) (values : Nat → K) : Array K :=
  subsetSums v (Spec.Membership.coefficients v (tag (2 ^ v)) (Array.ofFn (n := 2 ^ v) fun i ↦ values i))

/-- `words` with `column`'s words from its offset on. -/
def write (words : Array K) (column : Column) (values : Array K) : Array K :=
  values.zipIdx.foldl (fun words (x, i) ↦ words.set! (column.offset + i) x) words

/-- Limb `j` of an element of `E`. -/
def limbOf (x : E) (j : Nat) : K := [x.c0, x.c1, x.c2].getD j 0

/-- `words` with the limb columns `limbs` of the values `values`, each limb's words by `basis`. -/
def writeLimbs (words : Array K) (limbs : Limbs) (basis : (Nat → K) → Array K) (values : Nat → E) : Array K :=
  limbs.zipIdx.foldl (fun words (column, j) ↦ write words column (basis fun i ↦ limbOf (values i) j)) words

/-! ## The trace -/

/-- The input state of call `c` of the witness, the zero state past the calls. -/
def inputState (circuit : Circuit) (witness : Array UInt64) (c : Nat) : KeccakState :=
  match circuit.permutations[c]? with
  | some p => p.input.map (witness.getD · 0)
  | none => Vector.replicate 25 0

/-- `θρπ` of the state of a call at the start of each round, and the call's output. -/
def rounds (input : KeccakState) : Array KeccakState × KeccakState :=
  keccakRC.foldl (fun (linears, a) rc ↦ (linears.push (LeanVM.Semantics.Keccak.linear a), LeanVM.Semantics.Keccak.round
      a rc)) (#[], input)

/-- **The trace** of the calls `inputs` (`witness::write`), the columns `B(0) … B(4)` of each table then the raw lanes.
`B(x)` of table `t` at its word `t.row p j y z` embeds bit `z` of lane `x + 5y` of `θρπ` of round `j` of the sixteen
calls of its pack `p`, and its word `t.nestedWord e q` holds the same of its nested pack `e`. The raw lanes at row `l · calls + c` hold lane `l` of call `c`'s input for `l < 25`, of its
output past it, and zero for a call past the tables. -/
def trace (packs : Packs) (inputs : Nat → KeccakState) : Array K :=
  let calls := Array.ofFn (n := packs.tableCalls) fun c ↦ rounds (inputs c.val)
  let bit (x p q : Nat) : K :=
    let j := q / 64 % 8 + 8 * (q / 64 / 8 / 5)
    if j < 24 then
      embed fun i ↦ (LeanVM.Semantics.Keccak.lane ((calls.getD (16 * p + i) default).1.getD j default)
        (x + 5 * (q / 64 / 8 % 5))).toNat.testBit (q % 64)
    else 0
  let word (t : Table) (x w : Nat) : K :=
    let p := w % 2 ^ t.pageLog + w / 2 ^ (t.pageLog + 13) * 2 ^ t.pageLog
    let q := w / 2 ^ t.pageLog % 2 ^ 13
    if q < 7680 ∨ t.nestedPacks = 0 then bit x (t.first + p) q
    else bit x (t.first + t.count + p % t.nestedPacks) (p / t.nestedPacks * 512 + q % 512)
  let raw (row : Nat) : K :=
    let (l, c) := (row / packs.calls, row % packs.calls)
    if c < packs.tableCalls then
      K.ofLane (if l < 25 then LeanVM.Semantics.Keccak.lane (inputs c) l else LeanVM.Semantics.Keccak.lane (calls.getD
          c default).2 (l - 25))
    else 0
  Array.ofFn (n := packs.bWords + 64 * packs.calls) fun i ↦
    match packs.tables.find? fun t ↦ t.start ≤ i.val ∧ i.val < t.start + 5 * 2 ^ t.rowVars with
    | some t => word t ((i.val - t.start) / 2 ^ t.rowVars) ((i.val - t.start) % 2 ^ t.rowVars)
    | none => raw (i.val - packs.bWords)

/-! ## `C1` and the ports -/

section Witness

variable (setup : Setup) (circuit : Circuit) (witness : Array UInt64)

/-- The word of a cell. -/
def cell (i : Nat) : K := K.ofLane (witness.getD i 0)

/-- Operand `x` of a gate. -/
def operand (g : Gate) (x : Nat) : Spec.VerifierCircuit.Ext := [g.a, g.b, g.c, g.d].getD x g.a

/-- **The words of `C1`** (`Tables::new`, `Tables::write`): the trace, then each column in basis `B`, the lanes from
the raw lanes, the gate operands' limbs, the pack table's limbs, the record table's fields' limbs and the ordinals of
its second half. -/
def c1Words : Array K :=
  let L := setup.layout
  let keccak := trace L.packs (inputState circuit witness)
  let column (words : Array K) (col : Column) (values : Nat → K) : Array K :=
    write words col (basisWords col.vars values)
  let words := keccak ++ Array.replicate (2 ^ L.stacks.getD c1 0 - keccak.size) 0
  let words := (L.lanes.zip L.raw).foldl (fun W (lane, raw) ↦ column W lane fun i ↦ keccak.getD (raw.offset + i) 0)
    words
  let words := L.operands.zipIdx.foldl (fun W (limbs, x) ↦ limbs.zipIdx.foldl (fun W (col, j) ↦ column W col fun i ↦
    (circuit.gates[i]?.map fun g ↦ cell witness ((operand g x).toList.getD j 0)).getD 0) W) words
  let words := L.pack.zipIdx.foldl (fun W (col, j) ↦ column W col fun r ↦
    (setup.packed[r]?.map fun e ↦ cell witness (e.toList.getD j 0)).getD 0) words
  let words := L.records.fields.zipIdx.foldl (fun W (limbs, k) ↦ limbs.zipIdx.foldl (fun W (col, j) ↦
    column W col fun x ↦ ((setup.records.getD x none).map fun r ↦
      cell witness ((if k = 0 then r.1 else r.2).toList.getD j 0)).getD 0) W) words
  column words L.records.ord fun y ↦ (setup.ordinals witness).getD y 0

/-- **The public values** of the witness (`Tables::new`'s `ports`): the four input words, then each element of the
bytecode's point and its value. -/
def ports : List E :=
  (List.range inputPorts).map (fun j ↦ ofK (cell witness circuit.ports[j]!)) ++
    (List.range ((circuit.ports.size - inputPorts) / 3)).map fun e ↦
      ⟨cell witness circuit.ports[inputPorts + 3 * e]!, cell witness circuit.ports[inputPorts + 3 * e + 1]!,
        cell witness circuit.ports[inputPorts + 3 * e + 2]!⟩

end Witness

end Spec.Pi1.Prover

end
