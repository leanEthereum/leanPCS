module

public import Spec.Pi1.Prover.Heap

/-!
# π1-rec4's prover: the quotients and `C2`'s stack

`crates/leanvm/univariate/src/prover/quotients.rs` and `prove.rs` steps 4–6, on the bus's heap (`Heap.lean`):

* **a quotient** (`Quot`, `Quotient`) is the interpolant, in the novel basis, of its numerator over its vanishing
  polynomial at the first `Σ 2^(e_j)` points `ω_(base + i)` of an extension coset (`prefix_sizes`, `prefix_starts`;
  `ntt::interpolate_prefix_cols`, `interpolatePrefix`): the polynomial of degree below their count through those
  values, so for a numerator that vanishes on its domain the exact quotient. One more block of points checks the
  numerator there (`holds`);
* the numerators (`tree`, `table_leaf_numerator`, `memory_leaf`, `bytecode_leaf`, `ConstraintPart::numerator`,
  `public_part`), each a function of the columns' values at a point `x = ω_j` (`w_k(ω_j) = ω_(j >> k)`), the columns
  evaluated on cosets from their novel coefficients (`valuesOnK`, `on_coset_prefix`);
* `Q_W` the sum of its parts (`sum_parts`); each quotient's degree below the verifier's count, else `none`;
* **`C2`'s words** (`Stack::filled` on `c2_columns`): the heap's and every quotient chunk's limbs in basis `B`
  (`Quotient::chunk_novel`, then subset sums).
-/

@[expose] public section

namespace Spec.Pi1.Prover

open LeanVM.Parameters LeanVM.Semantics Spec.KeccakVm

/-! ## Polynomials on cosets -/

/-- `ω_j` (`quotient::domain::point`). -/
def pointK (j : Nat) : K := Membership.point j

/-- `w_k(x) = S^k(x)`, `S(x) = x² + x`. -/
def wK (k : Nat) (x : K) : K := (List.range k).foldl (fun y _ ↦ Membership.sMap y) x

/-- An `E` array as its three limbs' arrays. -/
def limbArrays (a : Array E) : List (Array K) := [a.map (·.c0), a.map (·.c1), a.map (·.c2)]

/-- Three limbs' arrays as one `E` array. -/
def ofLimbArrays (limbs : List (Array K)) : Array E :=
  let l := fun k ↦ limbs.getD k #[]
  Array.ofFn (n := (l 0).size) fun i ↦ ⟨(l 0).getD i.val 0, (l 1).getD i.val 0, (l 2).getD i.val 0⟩

/-- **Values to novel coefficients** of an `E` column on `offset + V_m`, limb by limb (`novel_limbs`). -/
def coefficientsE (m : Nat) (offset : K) (values : Array E) : Array E :=
  ofLimbArrays ((limbArrays values).map (Membership.coefficients m offset))

/-- **A polynomial's values on the coset `ω_first + V_p`** (`2^p | first`) from its `2^m` novel coefficients
(`on_coset_prefix`): `p ≥ m`, each coset of `V_m` in it by the transform; `p < m`, the coefficients folded onto the
coset first (`X_(a + 2^p b) = X_a Π_(bit l of b) w_(p+l)`, `w_(p+l)` constant there), then the transform. -/
def valuesOnK (m : Nat) (coeffs : Array K) (first p : Nat) : Array K :=
  if m ≤ p then
    (List.range (2 ^ (p - m))).foldl (fun acc j ↦
      acc ++ Membership.values m (pointK (first + j * 2 ^ m)) coeffs) #[]
  else
    let x0 := pointK first
    let digits := (List.range (m - p)).map fun l ↦ wK (p + l) x0
    let weights := digits.foldl (fun acc d ↦ acc ++ acc.map (· * d)) #[(1 : K)]
    let folded := Array.ofFn (n := 2 ^ p) fun a ↦
      Nat.fold (2 ^ (m - p)) (fun b _ acc ↦ acc + weights.getD b 0 * coeffs.getD (a.val + 2 ^ p * b) 0) 0
    Membership.values p x0 folded

/-- `valuesOnK` of an `E` polynomial, limb by limb. -/
def valuesOnE (m : Nat) (coeffs : Array E) (first p : Nat) : Array E :=
  ofLimbArrays ((limbArrays coeffs).map fun l ↦ valuesOnK m l first p)

/-- **`prefix_sizes(count, grain)`**: `count` rounded up to a multiple of `2^grain`, in binary, largest first. -/
def prefixSizes (count grain : Nat) : List Nat :=
  let units := (max count 1 + 2 ^ grain - 1) / 2 ^ grain
  (List.range 64).reverse.filterMap fun b ↦ if units.testBit b then some (b + grain) else none

/-- **`prefix_starts(sizes, base)`**: block `j` is the coset `ω_(starts[j]) + V_(sizes[j])`. -/
def prefixStarts (sizes : List Nat) (base : Nat) : List Nat :=
  (sizes.foldl (fun (acc, at_) e ↦ (acc.push at_, at_ + 2 ^ e)) ((#[] : Array Nat), base)).1.toList

/-- **`interpolate_prefix_cols`**: the novel coefficients of the polynomial `Q` of degree below `T = Σ 2^(e_j)` whose
values at `ω_(base + i)`, `i < T`, are `values`. With `R_0 = Q`, `R_j = Q_j + w_(e_j) R_(j+1)`: on block `j`,
`w_(e_j) = λ_j` and the inverse transform gives `U_j = Q_j + λ_j R_(j+1)`; on the later blocks `w_(e_j) = λ_j + 1`, so
`R_(j+1) = R_j + U_j` there; last `Q_j = U_j + λ_j R_(j+1)` from the end, and `Q = [Q_0, Q_1, …]`. -/
def interpolatePrefix (sizes : List Nat) (base : Nat) (values : Array E) : Array E :=
  let blocks := (prefixStarts sizes base).zip sizes
  let (us, _) := blocks.zipIdx.foldl (fun (us, cur) ((s, e), j) ↦
    let u := coefficientsE e (pointK s) (cur.extract (s - base) (s - base + 2 ^ e))
    let cur := (blocks.drop (j + 1)).foldl (fun cur (sk, ek) ↦
      let v := valuesOnE e u sk ek
      (List.range (2 ^ ek)).foldl (fun cur i ↦ cur.modify (sk - base + i) (· + v.getD i 0)) cur) cur
    (us.push u, cur)) ((#[] : Array (Array E)), values)
  (blocks.zip us.toList).reverse.foldl (fun r ((s, e), u) ↦
    let lambda := ofK (wK e (pointK s))
    (Array.ofFn (n := 2 ^ e) fun i ↦ u.getD i.val 0 + lambda * r.getD i.val 0) ++ r) #[]

/-- **A quotient** (`Quotient`): its novel coefficients, the count the verifier declares, and whether its numerator
held on the check's points. -/
structure Quot where
  novel : Array E
  count : Nat
  holds : Bool
  deriving Inhabited

/-- **Its degree is below its count** (`prove.rs`: `degree < count`, `Quotient::new`'s degree: the highest nonzero
coefficient if it holds, else the coefficients' number). -/
def Quot.fits (q : Quot) : Bool :=
  if q.holds then (List.range' q.count (q.novel.size - q.count)).all fun i ↦ q.novel.getD i 0 == 0
  else q.novel.size < q.count

/-- **A quotient from its numerator's values** (`prefix_quotient`): `piece first p` the numerator over the
vanishing polynomial at `ω_(first + i)`, `i < 2^p`, on blocks `sizes` from `base`, each in pieces of at most `2^cap`
points; then the check's block of `2^g` points after them. -/
def quotientOn (sizes : List Nat) (base g cap count : Nat) (piece : Nat → Nat → Array E) : Quot :=
  let blocks := (prefixStarts sizes base).zip sizes
  let values := blocks.foldl (fun acc (s, e) ↦
    let p := min e cap
    (List.range (2 ^ (e - p))).foldl (fun acc j ↦ acc ++ piece (s + j * 2 ^ p) p) acc) #[]
  let novel := interpolatePrefix sizes base values
  let first := base + novel.size
  let m := log2Ceil novel.size
  let padded := Array.ofFn (n := 2 ^ m) fun i ↦ novel.getD i.val 0
  ⟨novel, count, valuesOnE m padded first g == piece first g⟩

/-- **`prefix_quotient(r, count, …)`** on a domain `V_r`: blocks `prefix_sizes(count, r − 2)` from
`2^max(r, e_0 + 1)`, the check's block of `2^min(e_last, r, 6)` points. -/
def prefixQuotient (r count : Nat) (piece : Nat → Nat → Array E) : Quot :=
  let sizes := prefixSizes count (r - 2)
  quotientOn sizes (2 ^ max r (sizes.headD 0 + 1)) (min (min (sizes.getLast?.getD 0) r) 6) r count piece

/-- **`sum_parts(parts, count)`**: the parts' coefficients added, the longest's length; it holds if every part does. -/
def sumParts (parts : List Quot) (count : Nat) : Quot :=
  let len := parts.foldl (fun m q ↦ max m q.novel.size) 0
  ⟨Array.ofFn (n := len) fun i ↦ parts.foldl (fun acc q ↦ acc + q.novel.getD i.val 0) 0, count, parts.all (·.holds)⟩

/-- `1 / w_r(ω_j) = 1 / ω_(j >> r)`. -/
def wInv (r j : Nat) : E := ofK (pointK (j >>> r))⁻¹

/-! ## The numerators -/

/-- **The tree quotient** (`tree`): `w_1 (T(s(x)) + T(x) T(x + 1)) / w_h`, of `2^h + 1` coefficients, on blocks of
`2^h` and `2^min(13, h − 1)` points from `2^(h+1)`; at `x = ω_j`, `x + 1 = ω_(j ^ 1)`, `s(x) = w_1(x) = ω_(j >> 1)`. -/
def treeQuotient (h : Nat) (heapNovel : Array E) : Quot :=
  let sizes := [h, min 13 (h - 1)]
  let piece := fun first p ↦
    let at_ := valuesOnE h heapNovel first p
    let atS := valuesOnE h heapNovel (first >>> 1) (p - 1)
    Array.ofFn (n := 2 ^ p) fun i ↦
      let j := first + i.val
      (atS.getD (i.val >>> 1) 0 + at_.getD i.val 0 * at_.getD (i.val ^^^ 1) 0) * ofK (pointK (j >>> 1)) * wInv h j
  quotientOn sizes (2 ^ (h + 1)) (min 6 (min 13 (h - 1))) h (2 ^ h + 1) piece

/-- `Π (w_b(ω_j) + ω_a)` over the factors `(b, a)` (`Vanishing::at`). -/
def vanishingAt (factors : List (Nat × Nat)) (j : Nat) : K :=
  factors.foldl (fun acc (b, a) ↦ acc * (pointK (j >>> b) + pointK a)) 1

/-- **`active_factors(rows, r)`**: the active rows' cosets `ω_a + V_b`, `a = 2^(r−b) − 2` for each set bit `b` of the
count (largest first); the whole `V_r` when full. -/
def activeFactors (rows r : Nat) : List (Nat × Nat) :=
  if rows = 2 ^ r then [(r, 0)]
  else (List.range r).reverse.filterMap fun b ↦ if rows.testBit b then some (b, 2 ^ (r - b) - 2) else none

/-- **`padding_factors(rows, r)`**: the cosets of the count's unset bits below `r`, and the last row; none when
full. -/
def paddingFactors (rows r : Nat) : List (Nat × Nat) :=
  if rows = 2 ^ r then []
  else ((List.range r).reverse.filterMap fun b ↦ if rows.testBit b then none else some (b, 2 ^ (r - b) - 2)) ++
    [(0, 2 ^ r - 1)]

/-- The novel coefficients of a `K` column of `2^m` values on `V_m` (`Column::from_values`' `novel`). -/
def novelK (m : Nat) (values : Array K) : Array K := novelCoefficients m (Array.ofFn (n := 2 ^ m) fun i ↦
  values.getD i.val 0)

/-- **Table `t`'s leaf quotient** (`table_leaf_numerator`): `((R P + P') Z_pad + (R + 1) Z_act) / w_r`, `R` the
heap's block, `P`, `P'` the row's pull and push products, `Z_act`, `Z_pad` the active and padding rows' vanishing
polynomials; `columns c` table `t`'s column `c`'s novel coefficients. -/
def tableLeafQuotient (trace : Trace) (t : Nat) (columns : Array (Array K)) (rNovel : Array E) (weights : Array E)
    (beta : E) (count : Nat) : Quot :=
  let table := KeccakVm.tables.getD t default
  let r := trace.shape.heights.getD t 0
  let rows := trace.shape.tableRows.getD t 0
  let (act, pad) := (activeFactors rows r, paddingFactors rows r)
  prefixQuotient r count fun first p ↦
    let cols := columns.map fun c ↦ if c.isEmpty then #[] else valuesOnK r c first p
    let rv := valuesOnE r rNovel first p
    Array.ofFn (n := 2 ^ p) fun i ↦
      let j := first + i.val
      let col := fun c ↦ ofK ((cols.getD c #[]).getD i.val 0)
      let pull := table.flushes.pull.foldl (fun acc f ↦ acc * fingerprintAt f weights beta col) 1
      let push := table.flushes.push.foldl (fun acc f ↦ acc * fingerprintAt f weights beta col) 1
      let (za, zp) := (ofK (vanishingAt act j), ofK (vanishingAt pad j))
      (rv.getD i.val 0 * (pull * zp + za) + push * zp + za) * wInv r j

/-- **The memory's leaf quotient** (`memory_leaf`): `(R D_fin + D_init) / w_lm`, `D_fin` the cell's pulled fingerprint
(its final count), `D_init` its pushed one (count `1`); `memory` the four columns' novel coefficients, `address` the
addresses'. -/
def memoryLeafQuotient (lm : Nat) (memory : List (Array K)) (address : Array K) (rNovel : Array E)
    (weights : Array E) (beta : E) (count : Nat) : Quot :=
  prefixQuotient lm count fun first p ↦
    let mem := memory.map fun c ↦ valuesOnK lm c first p
    let addr := valuesOnK lm address first p
    let rv := valuesOnE lm rNovel first p
    Array.ofFn (n := 2 ^ p) fun i ↦
      let m := fun k ↦ ofK ((mem.getD k #[]).getD i.val 0)
      let a := ofK (addr.getD i.val 0)
      let limbs := [m 0, m 1, m 2]
      (rv.getD i.val 0 * memoryPrint weights beta a (m 3) limbs + memoryPrint weights beta a 1 limbs) *
        wInv lm (first + i.val)

/-- **The bytecode's leaf quotient** (`bytecode_leaf`): `(R D_fin + D_init) / w_lb`, the tuple's slots from the
setup's columns (`slots s` slot `s`'s novel coefficients), slot `2` the final counts' column or `1`. -/
def bytecodeLeafQuotient (lb : Nat) (slots : Nat → Array K) (final : Array K) (rNovel : Array E)
    (weights : Array E) (beta : E) (count : Nat) : Quot :=
  prefixQuotient lb count fun first p ↦
    let vals := (List.range 16).map fun s ↦ if s = 2 then #[] else valuesOnK lb (slots s) first p
    let fin := valuesOnK lb final first p
    let rv := valuesOnE lb rNovel first p
    Array.ofFn (n := 2 ^ p) fun i ↦
      let slot := fun (count : E) (s : Nat) ↦ if s = 2 then count else ofK ((vals.getD s #[]).getD i.val 0)
      (rv.getD i.val 0 * bytecodePrint weights beta (slot (ofK (fin.getD i.val 0))) +
        bytecodePrint weights beta (slot 1)) * wInv lb (first + i.val)

/-- `y_l(x) = Σ_m a_(l,m) x^(2^m)` for a `K` point (`coordinates_k`). -/
def coordinatesK (x : K) (functionals : Array (Array K)) : Array K :=
  let frobenius := (List.range functionals.size).foldl (fun acc _ ↦ acc.push ((acc.back?.getD x) *
    (acc.back?.getD x))) #[x] |>.extract 0 functionals.size
  functionals.map fun row ↦ (row.zip frobenius).foldl (fun acc (a, f) ↦ acc + a * f) 0

/-- **`shifted_cube_serial(values, δ, e)`**: `ṽ(bits(i) + δ)` for `i < 2^e`, `ṽ` the multilinear of the `2^r` values
(least significant variable first): the top `r − e` variables at `δ`, then the shifted cube of the rest. -/
def shiftedCube (values : Array E) (delta : Array K) (e : Nat) : Array E :=
  let r := log2Ceil values.size
  let folded := (List.range (r - e)).reverse.foldl (fun cur l ↦
    let d := ofK (delta.getD (e + l) 0)
    let half := cur.size / 2
    Array.ofFn (n := half) fun a ↦
      let (lo, hi) := (cur.getD a.val 0, cur.getD (a.val + half) 0)
      lo + d * (lo + hi)) values
  (List.range e).foldl (fun cur l ↦
    let d := ofK (delta.getD l 0)
    let half := 2 ^ l
    Array.ofFn (n := cur.size) fun k ↦
      let base := k.val - k.val % (2 * half) + k.val % half
      let (lo, hi) := (cur.getD base 0, cur.getD (base + half) 0)
      if k.val % (2 * half) < half then lo + d * (lo + hi) else hi + d * (lo + hi)) folded

/-- **One table's part of `Q_W`** (`ConstraintPart`): its powers of `γ` (`JUMP`'s two, the counters', `SHA3`'s lane
copies', in the verifier's order) and its count. -/
structure ConstraintPart where
  t : Nat
  r : Nat
  count : Nat
  jump : Option (E × E)
  gCounter : E
  /-- `SHA3`'s copies: the power, the lane's column, its `q_flock` slot, the constant it differs by. -/
  copies : List (E × Nat × Nat × UInt64)
  deriving Inhabited

/-- **`constraint_parts`**: the tables' parts of `Q_W`, and the public input's three powers. `Q_W` is
`Σ_i γ^i M_i W_i / w_(r_W)`: per table `JUMP`'s two constraints, the counters, the `SHA3` table's fifty lane copies;
then the public input's three limbs. -/
def constraintParts (shape : Shape) (gamma : E) : List ConstraintPart × List E :=
  let (parts, power) := KeccakVm.tables.foldl (fun (parts, power) table ↦
    let t := table.opcode
    let r := shape.heights.getD t 0
    let n := 2 ^ r
    let (jump, power) := if t = opJump then (some (power, power * gamma), power * gamma * gamma)
      else (none, power)
    let (gCounter, power) := (power, power * gamma)
    let (copies, power) := if t = opSha3 then
        table.columns.zipIdx.foldl (fun (copies, power) (name, c) ↦
          match keccakSlot name with
          | some slot => (copies ++ [(power, c, slot, keccakSlotOffset name)], power * gamma)
          | none => (copies, power)) (([] : List (E × Nat × Nat × UInt64)), power)
      else ([], power)
    let most := degree ((n - 1) * (1 + table.countColumns.length)) n
    let most := if jump.isSome then max most (degree n 2) else most
    let most := if copies.isEmpty then most else max most (degree (r * (n / 2)) n)
    (parts ++ [⟨t, r, most + 1, jump, gCounter, copies⟩], power)) (([] : List ConstraintPart), (1 : E))
  (parts, [power, power * gamma, power * gamma * gamma])

/-- **A table's part's quotient** (`ConstraintPart::numerator`): `(g_1 (b + v_cond w) + g_2 v_cond (b + 1) +
g (z Π c + 1) + Σ_j g_j (copy_j + v_j(y(x)))) / w_r`, `z` the counters' inverse, `v_j` `q_flock`'s slot `j` (plus its
constant) as the rows' multilinear, at `y(x)`. -/
def constraintPartQuotient (part : ConstraintPart) (columns : Array (Array K)) (inverse : Array K) (z : Array K) :
    Quot :=
  let table := KeccakVm.tables.getD part.t default
  let r := part.r
  let index := colIndex table.columns
  let rowsTable : Array E := Array.ofFn (n := 2 ^ r) fun i ↦
    part.copies.foldl (fun acc (g, _, slot, offset) ↦
      acc + g * ofK (z.getD ((i.val <<< qflockRowBits) ||| slot) 0 + K.ofLane offset)) 0
  let functionals := coordinateFunctionals r
  prefixQuotient r part.count fun first p ↦
    let col := fun c ↦ valuesOnK r (columns.getD c #[]) first p
    let inv := valuesOnK r inverse first p
    let counters := table.countColumns.map col
    let jumpCols := if part.jump.isSome then [index "v_cond", index "w", index "b"].map col else []
    let lanes := part.copies.map fun (_, c, _, _) ↦ col c
    let cube := if part.copies.isEmpty then #[] else shiftedCube rowsTable (coordinatesK (pointK first) functionals) p
    Array.ofFn (n := 2 ^ p) fun i ↦
      let at_ := fun (v : Array K) ↦ ofK (v.getD i.val 0)
      let jumpTerm := match part.jump with
        | some (g1, g2) =>
          let (cond, w, b) := (at_ (jumpCols.getD 0 #[]), at_ (jumpCols.getD 1 #[]), at_ (jumpCols.getD 2 #[]))
          g1 * (b + cond * w) + g2 * (cond * (b + 1))
        | none => 0
      let counter := part.gCounter * (counters.foldl (fun acc v ↦ acc * at_ v) (at_ inv) + 1)
      let copies := (part.copies.zip lanes).foldl (fun acc ((g, _), v) ↦ acc + g * at_ v) 0
      let copies := if part.copies.isEmpty then copies else copies + cube.getD i.val 0
      (jumpTerm + counter + copies) * wInv r (first + i.val)

/-- **`Q_W`'s public part** (`public_part`): `Σ_k g_k (mem_k + I_k) / w_1`, `I_k(x) = low_k + x (low_k + high_k)` the
public input's lines (cell `0`'s and cell `1`'s limb `k`), of count `2^lm − 2`. -/
def publicQuotient (lm : Nat) (memory : List (Array K)) (gs : List E) (lines : List (K × K)) : Quot :=
  prefixQuotient lm (2 ^ lm - 2) fun first p ↦
    let mem := memory.map fun c ↦ valuesOnK lm c first p
    Array.ofFn (n := 2 ^ p) fun i ↦
      let j := first + i.val
      let x := pointK j
      let sum := (gs.zip lines).zipIdx.foldl (fun acc ((g, (low, high)), k) ↦
        acc + g * ofK ((mem.getD k #[]).getD i.val 0 + low + x * (low + high))) 0
      sum * wInv 1 j

/-! ## `C2` -/

/-- **What `C2` is made of**: the constraint quotient's chunks, each leaf block's chunks (`c2_columns`' arguments),
and the stack's words (`2^vars`, its layout `StackLayout.new (c2Columns h constraintChunks leafChunks)`). -/
structure C2Data where
  constraintChunks : List Nat
  leafChunks : List (Nat × List Nat)
  words : Array K
  deriving Inhabited

/-- `C2`'s stack layout. -/
def C2Data.layout (shape : Shape) (c2 : C2Data) : StackLayout :=
  StackLayout.new (c2Columns shape.heap.h c2.constraintChunks c2.leafChunks)

/-- **`C2`'s commitment's shape**. -/
def c2Shape (shape : Shape) (c2 : C2Data) : LeanPcs.Shape := ⟨(c2.layout shape).vars, Frame.logInvRate⟩

/-- **`Quotient::chunk_novel(sizes, chunk)`**: chunk `chunk`'s coefficients (`X_(2^e + k) = w_e X_k`), cut at the
quotient's end. -/
def chunkNovel (novel : Array E) (sizes : List Nat) (chunk : Nat) : Array E :=
  let at_ := ((sizes.take chunk).map (2 ^ ·)).sum
  novel.extract at_ (at_ + 2 ^ sizes.getD chunk 0)

/-- **A limb's block of a stack** filled (`Stack::filled`, `Fill::Sums`): the novel coefficients' subset sums (zero
past their end) at the block `layout` gives the column's limb. -/
def placeLimb (layout : StackLayout) (column : Column) (limb : Nat) (novel : Array K) (words : Array K) :
    Array K :=
  match (layout.limbs column).find? (·.1 == limb) with
  | none => words
  | some (_, vars, offset) =>
    let b := subsetSums vars (Array.ofFn (n := 2 ^ vars) fun k ↦ novel.getD k.val 0)
    (List.range (2 ^ vars)).foldl (fun w k ↦ w.set! (offset + k) (b.getD k 0)) words

/-- An `E` column's three limbs placed. -/
def placeE (layout : StackLayout) (column : Column) (novel : Array E) (words : Array K) : Array K :=
  (limbArrays novel).zipIdx.foldl (fun w (l, limb) ↦ placeLimb layout column limb l w) words

/-- **`C2`** of a placed trace and the program (its bytecode tuples), `q_flock`'s words `z`, the bus's `α`
(`c, c², c⁴, c⁸`), `β` and the constraints' `γ` (`prove.rs` steps 4–6): the heap, its root checked, the tree
quotient, every block's leaf quotient, `Q_W`; `none` if a table's pull product vanishes on an active row, the bus
does not balance, or a quotient's degree is not below the verifier's count. -/
def c2Of (trace : Trace) (program : KeccakVm.Program) (z : Array K) (alphas : List E) (beta gamma : E) :
    Option C2Data := do
  let shape := trace.shape
  let weights := eqTableE alphas
  let layout := shape.heap
  let heap ← heapOf trace program weights beta
  guard (heap.getD 1 0 == expectedRoot weights beta shape.logBytecode)
  let h := layout.h
  let heapNovel := coefficientsE h 0 heap
  let heights := shape.heights
  let lm := shape.logMemory
  let lb := shape.logBytecode
  -- `C1`'s and the setup's polynomials (`c1_polys`, `setup_polys`): novel coefficients.
  let tableNovel : Array (Array (Array K)) := (Array.range nTables).map fun t ↦
    (trace.tables.getD t #[]).map (novelK (heights.getD t 0))
  let inverses : Array (Array K) := (Array.range nTables).map fun t ↦
    let r := heights.getD t 0
    let counters := (KeccakVm.tables.getD t default).countColumns
    novelK r (Array.ofFn (n := 2 ^ r) fun i ↦ (counters.foldl (fun acc c ↦ acc * trace.cell t c i.val) 1)⁻¹)
  let memory := (List.range 4).map fun k ↦ novelK lm (trace.memory.getD k #[])
  let address := novelK lm (Array.ofFn (n := 2 ^ lm) fun i ↦ KeccakVm.gk i.val)
  let tuples := program.tuples
  let slots : Array (Array K) := Array.ofFn (n := 16) fun s ↦
    novelK lb (Array.ofFn (n := 2 ^ lb) fun i ↦ tupleSlotOf tuples s.val i.val)
  let final := novelK lb trace.bytecodeFinal
  -- The quotients.
  let tree := treeQuotient h heapNovel
  let leaves := (layout.blocks.zipIdx.filter fun (b, _) ↦ b.leaves ≠ .unused).map fun (block, index) ↦
    let rNovel := coefficientsE block.r 0 (heap.extract block.position (block.position + 2 ^ block.r))
    let n := 2 ^ block.r
    let q := match block.leaves with
      | .memory => memoryLeafQuotient lm memory address rNovel weights beta (n - 1)
      | .bytecode => bytecodeLeafQuotient lb (slots.getD · #[]) final rNovel weights beta (n - 1)
      | .table t => tableLeafQuotient trace t (tableNovel.getD t #[]) rNovel weights beta
          (tableLeafCount (KeccakVm.tables.getD t default) block.r)
      | .unused => default
    (index, q)
  let (parts, publics) := constraintParts shape gamma
  let tableParts := parts.map fun part ↦
    constraintPartQuotient part (tableNovel.getD part.t #[]) (inverses.getD part.t #[]) z
  let words := (List.range 4).map fun k ↦ beWord ((trace.publicInput.drop (8 * k)).take 8)
  let lines := [(K.ofLane (words.getD 0 0), K.ofLane (words.getD 2 0)),
    (K.ofLane (words.getD 1 0), K.ofLane (words.getD 3 0)), (0, 0)]
  let publicPart := publicQuotient lm (memory.take 3) publics lines
  let constraint := sumParts (tableParts ++ [publicPart]) (constraintCount shape)
  guard (tree.fits && leaves.all (·.2.fits) && constraint.fits)
  -- `C2`'s stack.
  let constraintChunks := chunks constraint.count
  let leafChunks := leaves.map fun (index, q) ↦ (index, chunks q.count)
  let c2Layout := StackLayout.new (c2Columns h constraintChunks leafChunks)
  let words : Array K := Array.replicate (2 ^ c2Layout.vars) 0
  let words := placeE c2Layout .heap heapNovel words
  let words := [h, 0].zipIdx.foldl (fun w (_, c) ↦
    placeE c2Layout (.treeQuotient c) (chunkNovel tree.novel [h, 0] c) w) words
  let words := constraintChunks.zipIdx.foldl (fun w (_, c) ↦
    placeE c2Layout (.constraintQuotient c) (chunkNovel constraint.novel constraintChunks c) w) words
  let words := (leaves.zip leafChunks).foldl (fun w ((index, q), (_, sizes)) ↦
    sizes.zipIdx.foldl (fun w (_, c) ↦ placeE c2Layout (.leafQuotient index c) (chunkNovel q.novel sizes c) w) w)
    words
  pure ⟨constraintChunks, leafChunks, words⟩

end Spec.Pi1.Prover

end
