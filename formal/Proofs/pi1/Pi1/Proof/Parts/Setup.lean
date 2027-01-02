module

public import Pi1.Statement.Setup
public import Spec.Pi1.Verifier
public import Spec.Pi1.Setup
public import Spec.VerifierCircuit.Builder
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Set.Function
public import Common.FieldLaws

/-!
# π1's setup as the proofs take it

A column's words read at a point (`columnAt`), its polynomial in basis `B` (`polyAt`) and an element of limb columns
(`limbsAt`). The layout's columns fit their reads (`LayoutFits`), `σ` permutes the positions and `F` holds its tags
(`CopyLayout`), the setup fits π1's argument (`SetupFits`), and the numerator of π1's soundness error (`pi1Error`).
-/

@[expose] public section

namespace Pi1.Statement

open LeanVM.Parameters Spec.Pi1 Spec.Pi1.Keccak Finset
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit (Circuit)

/-- A table's multilinear extension at `r`, low coordinate first. -/
def rowValue (w : ℕ → E) (r : List E) : E := ∑ row ∈ range (2 ^ r.length), eqAt r row * w row

/-- `w_j(z)`, with `w_0(z) = z` and `w_(j+1) = w_j² + w_j` (`digits`). -/
def digitAt (z : E) : ℕ → E
  | 0 => z
  | j + 1 => digitAt z j ^ 2 + digitAt z j

section Words

variable (S : ℕ → ℕ → E)

/-- A column's words read at the point `p`. -/
def columnAt (c : Column) (p : List E) : E := rowValue (fun i ↦ S c.stack (c.offset + i)) p

/-- **A column's polynomial** at `z`, its words read at `w_0(z), …, w_(v−1)(z)`. -/
def polyAt (c : Column) (z : E) : E := columnAt S c ((List.range c.vars).map (digitAt z))

/-- An element `Σ_j y^j c_j(z)` of its limb columns. -/
def limbsAt (limbs : Limbs) (z : E) : E := (limbs.zipIdx.map fun (c, j) ↦ yPowers.getD j 0 * polyAt S c z).sum

end Words

/-- The columns that the bus reads at `t`. -/
def columnsAtT (layout : Layout) : List Column :=
  layout.operands.flatten ++ layout.masks ++ layout.lanes ++ layout.quotient ++
    layout.blocks.flatMap (fun block ↦ block.b ++ [block.sigma] ++ block.value ++ block.q) ++
    layout.records.b ++ [layout.records.ord] ++ layout.records.q

/-- **The layout's columns fit their reads.** The digits of `t` that the bus takes, `w_0 … w_most` with
`most = max G (m + 1)`, cover each column read at `t` and each block. A block's values and the record table's columns
have the variables of their points, and the pulls' offsets are distinct. -/
structure LayoutFits (layout : Layout) : Prop where
  digits : ∀ c ∈ columnsAtT layout, c.vars ≤ max layout.gateVars (layout.records.vars + 1) + 1
  blocks : ∀ block ∈ layout.blocks,
    block.vars ≤ max layout.gateVars (layout.records.vars + 1) ∧ ∀ c ∈ block.value, c.vars = block.vars
  records : ∀ c ∈ layout.records.lev :: layout.records.fields.flatten, c.vars = layout.records.vars + 1
  offsets : (layout.records.offset :: layout.blocks.map (·.offset)).Nodup

section Copy

variable (layout : Layout) (S : ℕ → ℕ → E)

/-- The words `[o, o + 2^v)` of each block, of the ports and of the shuffle tags. -/
def ranges : List (ℕ × ℕ) :=
  layout.blocks.map (fun block ↦ (block.offset, block.offset + 2 ^ block.vars)) ++
    [(layout.«public», layout.«public» + layout.ports.length),
      (layout.records.offset, layout.records.offset + 2 ^ layout.records.vars)]

/-- The positions, the rows of each block and the ports. -/
def positions : Finset ℕ :=
  (layout.blocks.map fun block ↦ Ico block.offset (block.offset + 2 ^ block.vars)).foldr (· ∪ ·)
    (Ico layout.«public» (layout.«public» + layout.ports.length))

/-- **`σ` is a permutation of the positions and `F` holds its tags.** The blocks and the record table are aligned to
their sizes, the blocks, the ports and the shuffle tags are disjoint and below `2^36`, the record table's rows have
distinct tags, and the columns fit their reads.
The columns of the residues are not in `C2`, and each `b` has the variables of its block. -/
structure CopyLayout (σ : ℕ → ℕ) : Prop where
  fits : LayoutFits layout
  aligned : 2 ^ layout.records.vars ∣ layout.records.offset ∧ ∀ block ∈ layout.blocks, 2 ^ block.vars ∣ block.offset
  records : layout.records.vars < 36
  disjoint : (ranges layout).Pairwise (fun a b ↦ a.2 ≤ b.1 ∨ b.2 ≤ a.1) ∧ ∀ a ∈ ranges layout, a.2 ≤ 2 ^ 36
  fixed : ∀ c ∈ layout.records.ord :: layout.records.lev :: layout.records.fields.flatten ++
    layout.blocks.flatMap (fun block ↦ block.sigma :: block.value), c.stack ≠ c2
  sizes : (∀ block ∈ layout.blocks, ∀ c ∈ block.b, c.vars = block.vars) ∧
    ∀ c ∈ layout.records.b, c.vars = layout.records.vars
  perm : Set.BijOn σ (positions layout) (positions layout)
  sigma : ∀ block ∈ layout.blocks, ∀ i < 2 ^ block.vars,
    polyAt S block.sigma (ofK (tag i)) = ofK (tag (σ (block.offset + i)))
  ports : ∀ j < layout.ports.length, layout.ports.getD j 0 = tag (σ (layout.«public» + j))

end Copy

/-- Every column of the layout. -/
def allColumns (layout : Layout) : List Column :=
  columnsAtT layout ++ layout.raw ++ layout.records.lev :: layout.records.fields.flatten ++
    layout.records.ord :: layout.bytecode :: layout.pack

/-- **The setup fits π1's argument.** Its columns fit their reads and lie in their stacks, the record table's rows have
distinct tags, the heights are far below the size of `E`, the gate table is high enough for the lanes' degree, the
bus has at most `2^7` pairs, and `F` holds the tags of a permutation `σ` of the positions. These are facts of
`Setup.new` for a circuit of bounded size. -/
structure SetupFits (s : Setup) : Prop where
  fits : LayoutFits s.layout
  records : s.layout.records.vars < 36
  gates : s.layout.gateVars < 60
  inStacks : s.layout.stacks.length = 3 ∧ ∀ c ∈ allColumns s.layout,
    c.stack < 3 ∧ c.offset + 2 ^ c.vars ≤ 2 ^ s.layout.stacks.getD c.stack 0
  lanes : (s.layout.packs.log + 2) * 2 ^ (s.layout.packs.log + 3) < 2 ^ s.layout.gateVars
  shape : s.layout.masks.length ≤ 4 ∧ s.layout.lanes.length = 50 ∧ s.layout.raw.length = 50 ∧
    s.layout.blocks.length ≤ 121
  copy : ∃ σ : ℕ → ℕ, ∀ S : ℕ → ℕ → E, (∀ x, S f x = ofK (s.fixed.getD x 0)) → CopyLayout s.layout S σ

/-- **The soundness error's numerator.** -/
def pi1Error (s : Setup) : ℕ :=
  let L := s.layout
  let N := (positions L).card + 2 ^ (L.records.vars + 1)
  (3 + 2 * N - 1) + 58 + (L.packs.count - 1 + 39999) +
    (2 ^ (max L.gateVars (L.records.vars + 1) + 2) + (L.blocks.length + 3) - 1) +
    (3 * Spec.Pi1.Keccak.folds.length + 4 + 3 * L.packs.rowVars + 3 * L.packs.tables.length +
      2 * L.slots)

end Pi1.Statement

end
