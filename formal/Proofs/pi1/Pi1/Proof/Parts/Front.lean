module

public import Pi1.Proof.Parts.Bus

/-!
# π1's identities at `t`

The bus of π1 is the identities of `docs/pi1.md` §5 and §6 at `t`, batched by `η` (`crates/leanvm/rec_1/src/bus.rs`).
Here they are written out on the words `S g x` of the three stacks. A column in basis `B` is a polynomial whose value
at `z` is its words read at `w_0(z), …, w_(v−1)(z)` (`polyAt`), with `w_0 = X` and `w_(j+1) = w_j² + w_j`
(`digitAt`). A column of values is read at the coordinates `y_l(t)` (`valuesAt`).

* `gateIdentity` is `I_0`, the gate `A B + C + D`, the masks, the lanes against the raw lanes, and `w_G Q_W`.
* `blockIdentity` is `I_X` of a copy block, `b_X (α + σ_X) + V_X + w_v q_X`.
* `shuffleIdentity` is `I_T`, `b_T (α + ord) + N_T + w_m q_T`, with the fields of the record table's second half.
* `globalIdentity` is `I_glob` times the product of its denominators, the pulls of each block and of the shuffle, the
  sums of the `b`, and the ports.
* **`BusEq`** says that on `E` the bus's pairs sum to `I_0 + Σ_X η^(1+X) I_X + η^(1+B) I_T + η^(2+B) I_glob`.
-/

@[expose] public section

namespace Pi1.Statement

open LeanVM.Parameters Spec.Pi1 Spec.Pi1.Keccak Finset
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The coordinates `y_0(t), …, y_(r−1)(t)` (`coordinates`). -/
def coordinatesAt (t : E) (r : ℕ) : List E :=
  (functionals r).map fun row ↦ (row.zipIdx.map fun (a, m) ↦ ofK a * t ^ 2 ^ m).sum

section Words

variable (S : ℕ → ℕ → E)

/-- A column of values at `t`, read at the coordinates `y_l(t)`. -/
def valuesAt (c : Column) (t : E) : E := columnAt S c (coordinatesAt t c.vars)

/-- The sum of a column's words. -/
def wordsSum (c : Column) : E := ∑ i ∈ range (2 ^ c.vars), S c.stack (c.offset + i)

/-- The sum of the words of each limb, as an element. -/
def limbsSum (limbs : Limbs) : E := (limbs.zipIdx.map fun (c, j) ↦ yPowers.getD j 0 * wordsSum S c).sum

variable (layout : Layout) (draws : Draws E)

/-- **`I_0`** at `t`, the gate, the masks, the lanes against the raw lanes, and `w_G Q_W`. -/
def gateIdentity : E :=
  let ⟨_, _, γ, t, _⟩ := draws
  let op (x : ℕ) := layout.operands.getD x []
  let h := layout.packs.log + 4
  let ratio := ∏ j ∈ Ico h layout.gateVars, (1 + digitAt t j)
  limbsAt S (op 0) t * limbsAt S (op 1) t + limbsAt S (op 2) t + limbsAt S (op 3) t +
    ((layout.masks.zip layout.operands).zipIdx.map fun ((mask, operand), x) ↦
      polyAt S mask t * (γ ^ (1 + 2 * x) * polyAt S (operand.getD 1 default) t +
        γ ^ (2 + 2 * x) * polyAt S (operand.getD 2 default) t)).sum +
    ((layout.lanes.zip layout.raw).zipIdx.map fun ((lane, raw), l) ↦
      γ ^ (9 + l) * ratio * (polyAt S lane t + valuesAt S raw t)).sum +
    digitAt t layout.gateVars * limbsAt S layout.quotient t

/-- **`I_X`** at `t` of the copy block `X`, `b_X (α + σ_X) + V_X + w_v q_X`. -/
def blockIdentity (block : Block) : E :=
  limbsAt S block.b draws.t * (draws.alpha + polyAt S block.sigma draws.t) + limbsAt S block.value draws.t +
    digitAt draws.t block.vars * limbsAt S block.q draws.t

/-- The fields `1 + ζ lev + ζ² f_0 + ζ³ f_1` of the record table read at the point `p`. -/
def fieldsAt (p : List E) : E :=
  let records := layout.records
  let limbs (k : ℕ) := ((records.fields.getD k []).zipIdx.map fun (c, j) ↦ yPowers.getD j 0 * columnAt S c p).sum
  1 + draws.zeta * columnAt S records.lev p + draws.zeta ^ 2 * limbs 0 + draws.zeta ^ 3 * limbs 1

/-- **`I_T`** at `t`, `b_T (α + ord) + N_T + w_m q_T`, the fields of the second half at `t + β_m`. -/
def shuffleIdentity : E :=
  let records := layout.records
  let t := draws.t
  let upper := (List.range records.vars).map (digitAt (t + ofK (tag (2 ^ records.vars)))) ++ [1]
  limbsAt S records.b t * (draws.alpha + polyAt S records.ord t) + fieldsAt S layout draws upper +
    digitAt t records.vars * limbsAt S records.q t

/-- The denominators of `I_glob`, the pulls `w_v(α + ω_o)` of each block, of the shuffle, then for each port `j`
the pair `α + ω_(public + j)`, `α + σ_j`. -/
def denominators : List E :=
  let α := draws.alpha
  layout.blocks.map (fun block ↦ digitAt (α + ofK (tag block.offset)) block.vars) ++
    [digitAt (α + ofK (tag layout.records.offset)) layout.records.vars] ++
    (List.range layout.ports.length).flatMap fun j ↦
      [α + ofK (tag (layout.«public» + j)), α + ofK (layout.ports.getD j 0)]

/-- The product of the denominators other than `i`. -/
def others (i : ℕ) : E :=
  ((denominators layout draws).zipIdx.map fun (d, k) ↦ if k = i then 1 else d).prod

/-- **`I_glob`** times the product of its denominators, with the public values `ports`. -/
def globalIdentity (ports : List E) : E :=
  let α := draws.alpha
  let blocks := layout.blocks
  let records := layout.records
  let all := (denominators layout draws).prod
  let lower := (List.range records.vars).map (digitAt (α + ofK (tag records.offset))) ++ [0]
  (blocks.zipIdx.map fun (block, x) ↦
      limbsAt S block.value (α + ofK (tag block.offset)) * others layout draws x).sum +
    fieldsAt S layout draws lower * others layout draws blocks.length +
    all * ((blocks.map fun block ↦ limbsSum S block.b).sum + limbsSum S records.b) +
    ((List.range (layout.ports.length)).zip ports |>.map fun (j, value) ↦
      value * (others layout draws (blocks.length + 1 + 2 * j) +
        others layout draws (blocks.length + 2 + 2 * j))).sum

end Words

/-- **The bus is the identities at `t`.** If the layout's columns fit their reads and the gate table has at most four
masks, as the Rust's arrays, then on `E` `bus` gives pairs whose
products sum to `I_0 + Σ_X η^(1+X) I_X + η^(1+B) I_T + η^(2+B) I_glob`, at any words of the stacks. -/
def BusEq : Prop :=
  ∀ {m : Type → Type} [Monad m] [LawfulMonad m] (layout : Layout) (ports : List E) (draws : Draws E)
    (S : ℕ → ℕ → E), LayoutFits layout → layout.masks.length ≤ 4 → ∃ b : Bus E,
      (bus layout ports draws : Spec.Transcript.ChannelM m (Bus E)) = pure b ∧
      ∑ s ∈ range b.pairs.size, pairForm b S 0 s * pairForm b S 1 s =
        gateIdentity S layout draws +
          (layout.blocks.zipIdx.map fun (block, x) ↦ draws.eta ^ (1 + x) * blockIdentity S draws block).sum +
          draws.eta ^ (1 + layout.blocks.length) * shuffleIdentity S layout draws +
          draws.eta ^ (2 + layout.blocks.length) * globalIdentity S layout draws ports

end Pi1.Statement

end
