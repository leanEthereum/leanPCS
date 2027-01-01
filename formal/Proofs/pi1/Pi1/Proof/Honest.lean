module

public import Pi1.Proof.Pi1
public import Pi1.Proof.CompleteTrace

/-!
# π1's honest tables

`crates/leanvm/rec_1/src/prover/{tables,copy,relations}.rs` at the level that completeness needs. It gives the words
of `C1` from a witness of the circuit (`Tables::new`, `Tables::write`) and the words of `C2` after `α, ζ, γ`
(`copy::write`, `relations::write`). A column of `2^v` values is written in basis `B` (`basisWords`, `to_basis`), a
column of values on the coset `β_v + V_v` too (`cosetWords`). The Rust computes the same polynomials by its additive
transform and batch inversion. Here each value is read off the model's columns. A block's `b` is `V_X / (α + σ_X)` on
`V_v` and its `q` is `b (α + σ_X) + V_X` on `β_v + V_v`, where `w_v` is `1`, and `Q_W` is the gate table's relations on
`β_G + V_G`.

* `c1Words` holds the packed states and the raw lanes of the calls (`honestTrace`), then the lanes, the gate operands'
  limbs, the pack table's limbs, the record table's fields and `ord` in basis `B`.
* `c2Words` holds `b_X`, `q_X` of each copy block, `b_T`, `q_T` of the shuffle and `Q_W`.
* `portsOf` is the public values of the witness, the four input words, then the elements of the bytecode's point and
  value.
-/

@[expose] public section

namespace Pi1.Proof.Honest

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1 Pi1.Statement
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit (Circuit Ext)

/-- Limb `j` of an element of `E`. -/
def limbOf (x : E) (j : ℕ) : K := [x.c0, x.c1, x.c2].getD j 0

/-- The words in basis `B` of a column with the values `values` on `V_vars` (`to_basis`). -/
def basisWords (vars : ℕ) (values : ℕ → K) : List K :=
  (Spec.Pi1.bCoefficients vars (Array.ofFn fun i : Fin (2 ^ vars) ↦ values i)).toList

/-- The words in basis `B` of a column with the values `values` on `β_vars + V_vars` (`coefficients_cols` at
`point(2^vars)`, then `subset_sums`). -/
def cosetWords (vars : ℕ) (values : ℕ → K) : List K :=
  (Spec.Pi1.subsetSums vars
    (Spec.Membership.coefficients vars (tag (2 ^ vars)) (Array.ofFn fun i : Fin (2 ^ vars) ↦ values i))).toList

/-- `W` with `words` from the offset of `column` on. -/
def put (column : Column) (words : List K) (W : ℕ → K) : ℕ → K := fun x ↦
  if column.offset ≤ x ∧ x < column.offset + words.length then words.getD (x - column.offset) 0 else W x

/-- `W` with the limb columns `limbs` of the values `values` of `E`, each limb's words by `words`. -/
def putLimbs (limbs : Limbs) (words : (ℕ → K) → List K) (values : ℕ → E) (W : ℕ → K) : ℕ → K :=
  limbs.zipIdx.foldl (fun W (column, j) ↦ put column (words fun i ↦ limbOf (values i) j) W) W

/-! ## `C1` -/

variable (s : Setup) (c : Circuit) (w : Array UInt64)

/-- The word of a cell. -/
def cell (i : ℕ) : K := K.ofLane (w.getD i 0)

/-- The input state of call `call`, the zero state past the calls. -/
def inputsOf (call : ℕ) : KeccakState :=
  match c.permutations[call]? with
  | some p => p.input.map (w.getD · 0)
  | none => Vector.replicate 25 0

/-- Operand `x` of a gate. -/
def operand (g : Spec.VerifierCircuit.Gate) (x : ℕ) : Ext := [g.a, g.b, g.c, g.d].getD x g.a

/-- Limb `j` of operand `x` of gate `i`, zero past the gates. -/
def operandWord (x j i : ℕ) : K := (c.gates[i]?.map fun g ↦ cell w ((operand g x).toList.getD j 0)).getD 0

/-- Limb `j` of packed element `r`. -/
def packWord (j r : ℕ) : K := (s.packed[r]?.map fun e ↦ cell w (e.toList.getD j 0)).getD 0

/-- Limb `j` of field `k` of record row `x`, zero on a padding row. -/
def fieldWord (k j x : ℕ) : K :=
  ((s.records.getD x none).map fun r ↦ cell w ((if k = 0 then r.1 else r.2).toList.getD j 0)).getD 0

/-- **The words of `C1`** (`Tables::new`, `Tables::write`). -/
def c1Words : ℕ → K :=
  let L := s.layout
  let keccak := honestTrace L.packs (inputsOf c w)
  let column (W : ℕ → K) (col : Column) (values : ℕ → K) : ℕ → K := put col (basisWords col.vars values) W
  let W := (L.lanes.zip L.raw).foldl (fun W (lane, raw) ↦ column W lane fun i ↦ keccak (raw.offset + i)) keccak
  let W := L.operands.zipIdx.foldl (fun W (limbs, x) ↦
    limbs.zipIdx.foldl (fun W (col, j) ↦ column W col (operandWord c w x j)) W) W
  let W := L.pack.zipIdx.foldl (fun W (col, j) ↦ column W col (packWord s w j)) W
  let W := L.records.fields.zipIdx.foldl (fun W (limbs, k) ↦
    limbs.zipIdx.foldl (fun W (col, j) ↦ column W col (fieldWord s w k j)) W) W
  column W L.records.ord fun y ↦ (s.ordinals w).getD y 0

/-- **The public values** of the witness, the four input words, then each element of the bytecode's point and value
(`Tables::new`'s `ports`). -/
def portsOf : List E :=
  (List.range inputPorts).map (fun j ↦ ofK (cell w c.ports[j]!)) ++
    (List.range ((c.ports.size - inputPorts) / 3)).map fun e ↦
      ⟨cell w c.ports[inputPorts + 3 * e]!, cell w c.ports[inputPorts + 3 * e + 1]!,
        cell w c.ports[inputPorts + 3 * e + 2]!⟩

/-! ## `C2` -/

variable (S : ℕ → ℕ → E) (α ζ γ : E)

/-- `b_X` at `ω_i`, `V_X / (α + σ_X)`. -/
def bValue (block : Block) (i : ℕ) : E :=
  limbsAt S block.value (ofK (tag i)) * (α + polyAt S block.sigma (ofK (tag i)))⁻¹

/-- `q_X` at `β_v + ω_i`, `b_X (α + σ_X) + V_X`, with `b_X` read from `Sb`. -/
def qValue (Sb : ℕ → ℕ → E) (block : Block) (i : ℕ) : E :=
  let z := ofK (tag (2 ^ block.vars + i))
  limbsAt Sb block.b z * (α + polyAt S block.sigma z) + limbsAt S block.value z

/-- The fields `N_T` of the record table's second half at `z` (`I_T`'s value). -/
def fieldsT (z : E) : E :=
  let m := s.layout.records.vars
  fieldsAt S s.layout ⟨α, ζ, 0, 0, 0⟩ ((List.range m).map (digitAt (z + ofK (tag (2 ^ m)))) ++ [1])

/-- `b_T` at `ω_y`, `N_T / (α + ord)`. -/
def bShuffle (y : ℕ) : E :=
  fieldsT s S α ζ (ofK (tag y)) * (α + polyAt S s.layout.records.ord (ofK (tag y)))⁻¹

/-- `q_T` at `β_m + ω_y`, `b_T (α + ord) + N_T`, with `b_T` read from `Sb`. -/
def qShuffle (Sb : ℕ → ℕ → E) (y : ℕ) : E :=
  let z := ofK (tag (2 ^ s.layout.records.vars + y))
  limbsAt Sb s.layout.records.b z * (α + polyAt S s.layout.records.ord z) + fieldsT s S α ζ z

/-- **The words of `C2`** (`second_stack`) are `b` and `q` of each copy block and of the shuffle (`copy::write`), and
`Q_W`, the gate table's relations on `β_G + V_G` (`relations::write`). `S` holds `C1` and `F`. -/
def c2Words : ℕ → K :=
  let L := s.layout
  let W := L.blocks.foldl (fun W X ↦ putLimbs X.b (basisWords X.vars) (bValue S α X) W) fun _ ↦ 0
  let W := putLimbs L.records.b (basisWords L.records.vars) (bShuffle s S α ζ) W
  let Sb (g : ℕ) : ℕ → E := if g = c2 then fun x ↦ ofK (W x) else S g
  let W := L.blocks.foldl (fun W X ↦ putLimbs X.q (cosetWords X.vars) (qValue S α Sb X) W) W
  let W := putLimbs L.records.q (cosetWords L.records.vars) (qShuffle s S α ζ Sb) W
  putLimbs L.quotient (cosetWords L.gateVars)
    (fun i ↦ gateIdentity S L ⟨α, ζ, γ, ofK (tag (2 ^ L.gateVars + i)), 0⟩) W

end Pi1.Proof.Honest

end
