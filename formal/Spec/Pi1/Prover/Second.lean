-- Transcribed from `crates/leanvm/rec_1/src/prover/{copy,relations}.rs` and `second_stack` of `prover.rs`.
module

public import Spec.Pi1.Bus
public import Spec.Pi1.Prover.Tables

/-!
# π1's prover, the second stack

`crates/leanvm/rec_1/src/prover/copy.rs` (`write`) and `relations.rs` (`write`) at the level of their values. `C2`
holds `b` and `q` of each copy block and of the shuffle, and `Q_W`, each in basis `B`. A block's `b` is
`V_X / (α + σ_X)` on `V_v` and its `q` is `b_X (α + σ_X) + V_X` on `β_v + V_v`, where `w_v` is `1`. `Q_W` is `I_0` on
`β_G + V_G` with zero words in `C2`, where `w_G` is `1`. The Rust computes the same values with its transforms and
batch inversion. Here each column of a stack is read at the points by `valuesOn`, and a column of fewer variables than
`G` by one of its cosets at a time (`sweep`).
-/

@[expose] public section

namespace Spec.Pi1.Prover

open LeanVM.Parameters Spec.Pi1.Keccak
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The words of a column of the stacks `S`, `2^vars` of them. -/
def columnWords (S : Nat → Array K) (col : Column) : Array K :=
  Array.ofFn (n := 2 ^ col.vars) fun i ↦ (S col.stack).getD (col.offset + i) 0

/-- A column's values at `o + ω_i`. -/
def columnOn (S : Nat → Array K) (col : Column) (o : K) : Array K := valuesOn col.vars o (columnWords S col)

/-- A column's values at `ω_(2^g + i)`, `i < 2^g`, one coset of `V_v` at a time. -/
def sweep (S : Nat → Array K) (g : Nat) (col : Column) : Array K :=
  (List.range (2 ^ (g - col.vars))).foldl (fun acc k ↦ acc ++ columnOn S col (tag (2 ^ g + k * 2 ^ col.vars))) #[]

/-- An element at `i` of its limbs' values, `Σ_j y^j c_j(i)`. -/
def limbsOn (values : List (Array K)) (i : Nat) : E :=
  (values.zipIdx.map fun (a, j) ↦ yPowers.getD j 0 * ofK (a.getD i 0)).sum

/-- The fields `1 + ζ lev + ζ² f_0 + ζ³ f_1` of the record table at the point `p`. -/
def fieldsAt (S : Nat → Array K) (layout : Layout) (zeta : E) (p : List E) : E :=
  let records := layout.records
  let column (c : Column) : E := wordsAt (fun i ↦ (S c.stack).getD (c.offset + i) 0) p
  let limbs (k : Nat) : E := ((records.fields.getD k []).zipIdx.map fun (c, j) ↦ yPowers.getD j 0 * column c).sum
  1 + zeta * column records.lev + zeta ^ 2 * limbs 0 + zeta ^ 3 * limbs 1

/-- The fields of the record table's second half at `z + β_m`. -/
def fieldsT (S : Nat → Array K) (layout : Layout) (zeta z : E) : E :=
  let m := layout.records.vars
  fieldsAt S layout zeta (Spec.Membership.chain (z + ofK (tag (2 ^ m))) m ++ [1])

/-- `y_0(t), …, y_(r−1)(t)` with the rows `rows` of `functionals r`. -/
def coordinatesAt (rows : List (List K)) (t : E) : List E :=
  rows.map fun row ↦ (row.zipIdx.map fun (a, m) ↦ ofK a * t ^ 2 ^ m).sum

/-! ## `copy::write` -/

section Copy

variable (S : Nat → Array K) (alpha zeta : E)

/-- `b_X` on `V_v`, `V_X / (α + σ_X)` (`quotients`). -/
def blockB (X : Block) : Array E :=
  let value := X.value.map fun c ↦ columnOn S c 0
  let sigma := columnOn S X.sigma 0
  Array.ofFn (n := 2 ^ X.vars) fun i ↦ limbsOn value i * (alpha + ofK (sigma.getD i 0))⁻¹

/-- `q_X` on `β_v + V_v`, `b_X (α + σ_X) + V_X`, with `b_X` read from the stacks `Sb`. -/
def blockQ (Sb : Nat → Array K) (X : Block) : Array E :=
  let o := tag (2 ^ X.vars)
  let b := X.b.map fun c ↦ columnOn Sb c o
  let sigma := columnOn S X.sigma o
  let value := X.value.map fun c ↦ columnOn S c o
  Array.ofFn (n := 2 ^ X.vars) fun i ↦ limbsOn b i * (alpha + ofK (sigma.getD i 0)) + limbsOn value i

/-- `b_T` on `V_m`, `N_T / (α + ord)`. -/
def shuffleB (layout : Layout) : Array E :=
  let ord := columnOn S layout.records.ord 0
  Array.ofFn (n := 2 ^ layout.records.vars) fun y ↦
    fieldsT S layout zeta (ofK (tag y)) * (alpha + ofK (ord.getD y 0))⁻¹

/-- `q_T` on `β_m + V_m`, `b_T (α + ord) + N_T`, with `b_T` read from the stacks `Sb`. -/
def shuffleQ (Sb : Nat → Array K) (layout : Layout) : Array E :=
  let m := layout.records.vars
  let o := tag (2 ^ m)
  let b := layout.records.b.map fun c ↦ columnOn Sb c o
  let ord := columnOn S layout.records.ord o
  Array.ofFn (n := 2 ^ m) fun y ↦
    limbsOn b y * (alpha + ofK (ord.getD y 0)) + fieldsT S layout zeta (ofK (tag (2 ^ m + y)))

end Copy

/-! ## `relations::write` -/

/-- **`Q_W`** on `β_G + V_G`, `I_0` with zero words in `C2`: the gate, the masks, the lanes against the raw lanes with
`w_G / w_h`, and `w_G Q_W`. -/
def gateQuotient (S : Nat → Array K) (layout : Layout) (gamma : E) : Array E :=
  let g := layout.gateVars
  let h := layout.packs.log + 4
  let on (c : Column) : Array K := sweep S g c
  let op (x : Nat) : List (Array K) := (layout.operands.getD x []).map on
  let limbs (x : Nat) (i : Nat) : E := limbsOn (op x) i
  let masks := (layout.masks.zip layout.operands).map fun (mask, operand) ↦
    (on mask, on (operand.getD 1 default), on (operand.getD 2 default))
  let lanes := (layout.lanes.zip layout.raw).map fun (lane, raw) ↦ (on lane, columnWords S raw)
  let quotient := layout.quotient.map on
  let rows := functionals h
  Array.ofFn (n := 2 ^ g) fun i ↦
    let t := ofK (tag (2 ^ g + i))
    let w := Spec.Membership.chain t (g + 1)
    let ratio := ((w.drop h).take (g - h)).foldl (fun acc x ↦ acc * (1 + x)) 1
    let kernel := eqKernel (coordinatesAt rows t)
    let raw (words : Array K) : E := kernelDot kernel fun k ↦ words.getD k 0
    limbs 0 i * limbs 1 i + limbs 2 i + limbs 3 i +
      (masks.zipIdx.map fun ((mask, b, c), x) ↦ ofK (mask.getD i 0) *
        (gamma ^ (1 + 2 * x) * ofK (b.getD i 0) + gamma ^ (2 + 2 * x) * ofK (c.getD i 0))).sum +
      (lanes.zipIdx.map fun ((lane, words), l) ↦ gamma ^ (9 + l) * ratio * (ofK (lane.getD i 0) + raw words)).sum +
      w.getD g 0 * limbsOn quotient i

/-! ## The second stack -/

/-- **The words of `C2`** (`second_stack`) after `α, ζ, γ`, from the words `W1` of `C1`: `b` of each copy block and of
the shuffle, then their `q`, then `Q_W`. -/
def secondStack (setup : Setup) (W1 : Array K) (alpha zeta gamma : E) : Array K :=
  let L := setup.layout
  let zeros : Array K := Array.replicate (2 ^ L.stacks.getD c2 0) 0
  let stacks (C2 : Array K) (g : Nat) : Array K := if g = c1 then W1 else if g = c2 then C2 else setup.fixed
  let S := stacks zeros
  let put (words : Array K) (limbs : Limbs) (basis : Nat → (Nat → K) → Array K) (vars : Nat) (values : Array E) :=
    writeLimbs words limbs (basis vars) fun i ↦ values.getD i 0
  let W := L.blocks.foldl (fun W X ↦ put W X.b basisWords X.vars (blockB S alpha X)) zeros
  let W := put W L.records.b basisWords L.records.vars (shuffleB S alpha zeta L)
  let Sb := stacks W
  let W := L.blocks.foldl (fun W X ↦ put W X.q cosetWords X.vars (blockQ S alpha Sb X)) W
  let W := put W L.records.q cosetWords L.records.vars (shuffleQ S alpha zeta Sb L)
  put W L.quotient cosetWords L.gateVars (gateQuotient S L gamma)

end Spec.Pi1.Prover

end
