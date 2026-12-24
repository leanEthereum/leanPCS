-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from
-- b928045d:formal/legacy/UniKeccakSound/UniKeccakSound/Ids/Model.lean (`polysK`, `treePK`, `rootPK`, `wPK`, `blockPK`,
-- `constraintsPK`) and b928045d:formal/legacy/UniSound/UniSound/Ids/Model.lean (`colPoly`, `formP`, `tupleP`, `pullP`,
-- `pushP`, `zActP`, `liftP`, `mixP`), on `Spec.Pi1`'s tables and columns and the code link's pure verifier
-- (`Pi1.Sound.Code`): the identities π1-rec4's relations at `t` encode, as polynomials in `t`.
module

public import Pi1.Ids.Assemble

@[expose] public section

/-!
# π1-rec4's identities as polynomials in `t`

The relations the verifier makes at `t` (`relsAt`, the code link's `mainRelsE`, `heapRelationsE`) bind the values at
`t` to claims on the stacks' columns, so that, when every relation holds, these identities hold at `t`:

* **the tree** (`treeP`): `w_1 (H(w_{l+1}) + H(w) H(w_0 + 1, w_1, …)) + w_h (T_0(w) + w_h T_1)`;
* **the root** (`rootP`): `init · H(1, 0, …) + fin`;
* **the constraint quotient** (`wP`): `Z_bad · (Σ_i γ^i M_i W_i + Q(w) w_{r_W})`, the constraints `(M_i, W_i)` in
  `constraintRelationE`'s order (`constraintsP`: each table's `JUMP` pair, counters, `SHA3`'s lanes tied to their
  `q_flock` slot at `y(t)`; the public lines);
* **each heap block's leaf identity** (`blockP`): `H(o_b + w) P_pull + scale · Q_b(w) + P_push`, an unused block's
  `H(o_b + w) + 1`.

A column's claim at a point of polynomials is `colPoly`: limb by limb, the block's words at the multilinear point
(`mlP`). **`polys D s c1 ch fd c2`** lists them (`[1]` when the row counts are out of range), with `ch = [c, β, γ]`
(`α = (c, c², c⁴, c⁸)`); it reads Flock's transcript only through `zb D fd`, so not its last round (**`polys_front`**,
the `hP` of `Pi1.Ids.piop`).
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound Spec Spec.Pi1 Spec.KeccakVm Pi1.Sound.Code Polynomial

/-! ## Columns as polynomials -/

/-- `weightAtE`'s limb scale: `1, y, y²` (`limbBasisE`). -/
def limbScale (limb : ℕ) : E := if limb = 0 then 1 else limbBasisE.getD limb 0

/-- **A column's claim on a stack at a point of polynomials**: limb by limb, its scale times the block's words at
the multilinear point `pt`. -/
noncomputable def colPoly (L : StackLayout) (Cs : Stk) (column : Column) (pt : ℕ → Polynomial E) : Polynomial E :=
  ((L.limbs column).map fun b ↦ C (limbScale b.1) * mlP (fun x ↦ stE Cs L.vars (b.2.2 + x)) b.2.1 pt).sum

/-- A form as a polynomial in its columns' polynomials (monomials of degree at most two, as `lineariseE` reads
them). -/
noncomputable def formP (f : Form) (cols : ℕ → Polynomial E) : Polynomial E :=
  (f.terms.map fun mc ↦ match mc.1 with
    | [] => C mc.2
    | [i] => C mc.2 * cols i
    | [i, j] => C mc.2 * cols i * cols j
    | _ => 0).sum

/-- A tuple's fingerprint without `β`: `Σ_s eq(α, s) τ_s` (the bus's weights, as `lineariseE` zips them). -/
noncomputable def tupleP (tuple : List Form) (weights : List E) (cols : ℕ → Polynomial E) : Polynomial E :=
  ((tuple.zip weights).map fun fw ↦ C fw.2 * formP fw.1 cols).sum

/-- A table's pull product `Π_j (β + fp_j)` (`tablePartE`'s `pull`). -/
noncomputable def pullP (tab : Table) (weights : List E) (beta : E) (cols : ℕ → Polynomial E) : Polynomial E :=
  ((tab.flushes.pull.zip tab.flushes.push).map fun fl ↦ C beta + tupleP fl.1 weights cols).prod

/-- A table's push product `Π_j (β + fp'_j)` (`tablePartE`'s `push`). -/
noncomputable def pushP (tab : Table) (weights : List E) (beta : E) (cols : ℕ → Polynomial E) : Polynomial E :=
  ((tab.flushes.pull.zip tab.flushes.push).map fun fl ↦ C beta + tupleP fl.2 weights cols).prod

/-- **`Z_act` as a polynomial** (`activeVanishingFromBitsE`). -/
noncomputable def zActP (bits : List E) (r : ℕ) : Polynomial E :=
  (List.range r).foldl (fun prod b ↦ prod * (1 + C (bits.getD b 0) * (digitP b + C (cosetOffset r b + 1))))
    (1 + C (bits.getD r 0) * (digitP r + 1))

/-- `w_m / w_r = Π_{j=r}^{m−1} (w_j + 1)` (`vanishingRatioE`). -/
noncomputable def liftP (r m : ℕ) : Polynomial E :=
  ((List.range' r (m - r)).map fun j ↦ digitP j + 1).prod

/-- A heap block's mixed point: `w_l + ω_{pos >> l}` below `r`, `ω_{pos >> l}` above. -/
noncomputable def mixP (b : Block) (l : ℕ) : Polynomial E :=
  if l < b.r then digitP l + C (pointE (b.position >>> l)) else C (pointE (b.position >>> l))

/-- The public lines (`constraintRelationE`): limb `k`'s cells `0, 1`. -/
def linesOf (pw : List E) : List (E × E) :=
  [(pw.getD 0 0, pw.getD 2 0), (pw.getD 1 0, pw.getD 3 0), (0, 0)]

/-- The state boundary's push fingerprint (`heapRelationsE`' root). -/
def rootInit (weights : List E) (beta : E) : E :=
  beta + weights.getD 0 0 * sepState + weights.getD 1 0 + weights.getD 2 0

/-- The state boundary's pull fingerprint. -/
def rootFin (S : Shape) (weights : List E) (beta : E) : E :=
  beta + weights.getD 0 0 * sepState + weights.getD 1 0 * gpow (2 ^ S.logBytecode - 1) + weights.getD 2 0

/-- The bus's weights at `c`: `eq((c, c², c⁴, c⁸), ·)`. -/
def weightsOf (c : E) : List E := (UniStatement.eqKernel (squaresE c 4)).toList

section Polys

variable (S : Shape) (c1 c2 setup : Stk)

/-- A `C1` column at the digits. -/
noncomputable def c1P (column : Column) : Polynomial E := colPoly (layoutOf S .c1) c1 column digitP

/-- A `C2` column at a point of polynomials. -/
noncomputable def c2P (column : Column) (pt : ℕ → Polynomial E) : Polynomial E :=
  colPoly (layoutOf S .c2) c2 column pt

/-- A setup column at a point of polynomials. -/
noncomputable def suP (column : Column) (pt : ℕ → Polynomial E) : Polynomial E :=
  colPoly (layoutOf S .setup) setup column pt

/-- **A quotient's polynomial** from its chunks (`quotientTermsE`): `Σ_c Q_c(w) Π_{c' < c} w_{e_c'}`. -/
noncomputable def quotP (column : ℕ → Column) (sizes : List ℕ) : Polynomial E :=
  ((List.range sizes.length).map fun c ↦
    c2P S c2 (column c) digitP * ((List.range c).map fun c' ↦ digitP (sizes.getD c' 0)).prod).sum

/-- `q_flock`'s slot bits: its variables beyond `SHA3`'s height (`weightAtE`'s `slotBits`). -/
def slotBitsOf : ℕ :=
  (((layoutOf S .c1).limbs .qflock).head?.map (·.2.1)).getD 0 - S.heights.getD opSha3 0

/-- **`q_flock`'s word `slot` at `y(t)`** (`Column.qflockSlot slot` at `coordinatesAtE t`): its claim at
`(bits(slot), y(X))`. -/
noncomputable def slotP (slot : ℕ) : Polynomial E :=
  colPoly (layoutOf S .c1) c1 .qflock fun l ↦
    if l < slotBitsOf S then C (if slot.testBit l then 1 else 0)
    else yP (coordinateFunctionals (S.heights.getD opSha3 0)) (l - slotBitsOf S)

/-- **A table's constraints** `(M_i, W_i)` (`constraintTableStepE`'s, in its order): `JUMP`'s two, the counters'
`z Π c + 1`, the `SHA3` lanes' copies `c + slot(y) + offset`; `M_i` the lift to `r_W` variables. -/
noncomputable def tableConstraintsP (tab : Table) : List (Polynomial E × Polynomial E) :=
  let o := tab.opcode
  let lift := liftP (S.heights.getD o 0) S.constraintVars
  let col (n : String) : Polynomial E := c1P S c1 (.table o (colIndex tab.columns n))
  (if o = opJump then
    [(lift, col "b" + col "v_cond" * col "w"), (lift, col "v_cond" * (col "b" + 1))] else []) ++
  [(lift, c1P S c1 (.inverse o) * (tab.countColumns.map fun c ↦ c1P S c1 (.table o c)).prod + 1)] ++
  (if o = opSha3 then tab.columns.zipIdx.filterMap fun nc ↦
    (keccakSlot nc.1).map fun slot ↦
      (lift, c1P S c1 (.table o nc.2) + slotP S c1 slot + C (eK (keccakSlotOffset nc.1)))
   else [])

/-- The public lines' constraints: memory limb `k`'s cells `0, 1` on the line through them. -/
noncomputable def linesP (pw : List E) : List (Polynomial E × Polynomial E) :=
  (linesOf pw).zipIdx.map fun lk ↦
    (liftP 1 S.constraintVars, c1P S c1 (.memory lk.2) + C lk.1.1 + X * C (lk.1.1 + lk.1.2))

/-- **The constraints** `(M_i, W_i)` (`constraintRelationE`'s, in its order). -/
noncomputable def constraintsP (pw : List E) : List (Polynomial E × Polynomial E) :=
  tables.flatMap (tableConstraintsP S c1) ++ linesP S c1 pw

/-- **The constraint quotient's identity**, times the merge polynomial `zbP`. -/
noncomputable def wP (pw : List E) (gamma : E) (zbP : Polynomial E) : Polynomial E :=
  zbP * ((((constraintsP S c1 pw).zipIdx).map fun mw ↦ C (gamma ^ mw.2) * mw.1.1 * mw.1.2).sum +
    quotP S c2 Column.constraintQuotient (chunks (constraintCount S)) * digitP S.constraintVars)

/-- **The tree's identity.** -/
noncomputable def treeP : Polynomial E :=
  digitP 1 * (c2P S c2 .heap (fun l ↦ digitP (l + 1)) +
      c2P S c2 .heap digitP * c2P S c2 .heap (fun l ↦ if l = 0 then digitP 0 + 1 else digitP l)) +
    digitP S.heap.h * (c2P S c2 (.treeQuotient 0) digitP + digitP S.heap.h * c2P S c2 (.treeQuotient 1) digitP)

/-- **The root's identity**: `init · H(1, 0, …) + fin`. -/
noncomputable def rootP (weights : List E) (beta : E) : Polynomial E :=
  C (rootInit weights beta) * c2P S c2 .heap (fun l ↦ if l = 0 then 1 else 0) + C (rootFin S weights beta)

/-- The memory's pull fingerprint as a polynomial (`mainRelsE`'s `memoryPull`). -/
noncomputable def memPullP (weights : List E) (beta : E) : Polynomial E :=
  C beta + C (weights.getD 0 0 * sepMem) + C (weights.getD 1 0) * suP S setup .address digitP +
    C (weights.getD 2 0) * c1P S c1 (.memory 3) +
    ((List.range 3).map fun k ↦ C (weights.getD (3 + k) 0) * c1P S c1 (.memory k)).sum

/-- The bytecode's pull fingerprint as a polynomial (`mainRelsE`'s `bytecodePull`). -/
noncomputable def bcPullP (alphas weights : List E) (beta : E) : Polynomial E :=
  C beta + suP S setup .bytecodeTuple (fun l ↦ if l < 4 then C (alphas.getD l 0) else digitP (l - 4)) +
    C (weights.getD 2 0) * c1P S c1 .bytecodeFinal

/-- **A heap block's leaf identity** (`heapBlockStepE`): `index` its position in the heap's blocks, `bits` the row
counts' bits (`countBitsE`). -/
noncomputable def blockP (bits : List (List E)) (alphas : List E) (beta : E) (b : Block) (index : ℕ) :
    Polynomial E :=
  let weights := (UniStatement.eqKernel alphas).toList
  let R := c2P S c2 .heap (mixP b)
  let wr := digitP b.r
  let n := 2 ^ b.r
  match b.leaves with
  | .unused => R + 1
  | .memory =>
    R * memPullP S c1 setup weights beta +
      quotP S c2 (Column.leafQuotient index) (chunks (Spec.Pi1.degree (2 * (n - 1)) n + 1)) * wr +
      (memPullP S c1 setup weights beta + C (weights.getD 2 0) * (1 + c1P S c1 (.memory 3)))
  | .bytecode =>
    R * bcPullP S c1 setup alphas weights beta +
      quotP S c2 (Column.leafQuotient index) (chunks (Spec.Pi1.degree (2 * (n - 1)) n + 1)) * wr +
      (bcPullP S c1 setup alphas weights beta + C (weights.getD 2 0) * (1 + c1P S c1 .bytecodeFinal))
  | .table t =>
    let tab := tables.getD t default
    let cols (c : ℕ) : Polynomial E := c1P S c1 (.table tab.opcode c)
    let Z := zActP (bits.getD t []) (S.heights.getD t 0)
    R * (pullP tab weights beta cols * wr + Z ^ 2) +
      quotP S c2 (Column.leafQuotient index) (chunks (tableLeafCount tab b.r)) * (wr * Z) +
      (pushP tab weights beta cols * wr + Z ^ 2)

end Polys

open Classical in
/-- **The identities as polynomials in `t`** (`UniIdsK3.polys`): the tree, the root, the constraint quotient's (times
`Z_bad`), every heap block's leaf identity; `[1]` when the row counts are out of range. `ch = [c, β, γ]`. -/
noncomputable def polys (D : Dep) (s : St4) (c1 : Stk) (ch : List E) (fd : Done) (c2 : Stk) :
    List (Polynomial E) :=
  if CountsFit D.shape s.2 then
    [treeP D.shape c2, rootP D.shape c2 (weightsOf (ch.getD 0 0)) (ch.getD 1 0),
      wP D.shape c1 c2 (publicWords s.1) (ch.getD 2 0) (zb D fd)] ++
    D.shape.heap.blocks.zipIdx.map fun bi ↦
      blockP D.shape c1 c2 (setupStk D) (countBitsE D.shape.heights s.2) (squaresE (ch.getD 0 0) 4)
        (ch.getD 1 0) bi.1 bi.2
  else [1]

/-- **The identities read Flock's transcript but its last round** (`hP` of `Pi1.Ids.piop`). -/
theorem polys_front (D : Dep) (s : St4) (c1 : Stk) (ch : List E) (fd : Done) (x y : UMsg × List E) (c2 : Stk)
    (hd : fd.length = 28 + D.κ) : polys D s c1 ch (fd ++ [x]) c2 = polys D s c1 ch (fd ++ [y]) c2 := by
  unfold polys
  rw [zb_front D fd x y hd]

end Pi1.Ids

end

/-- info: 'Pi1.Ids.polys_front' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.polys_front
