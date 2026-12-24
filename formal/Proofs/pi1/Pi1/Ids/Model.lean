-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. The model is legacy
-- `b928045d:formal/legacy/UniSound/UniSound/Ids/Model.lean`'s and `UniKeccakSound/UniKeccakSound/Ids/Model.lean`'s (`relsAtK`,
-- `diffsK`, `prodK`, `targetK`, `zbK`, `qfK`), on `Spec.Pi1`'s types and the code link's pure verifier
-- (`Pi1.Sound.Code`: `mainRelsE`, `heapRelationsE`, `combineE`, `weightAtE`, `targetE`).
module

public import Pi1.Ids.Poly
public import Pi1.Sound.Code.Program
public import Spec.Pi1.Prover
public import Pi1.Piop.Adapt

@[expose] public section

/-!
# π1-rec4's identity model: the verifier's relations on the candidates

What π1-rec3's states (`Pi1.Piop.UniIdsK3`) read, for π1-rec4 at a deployment (a shape and a program), on the
transcript read as π1-rec3's: the statement `s = (public input, round 0's row counts as read)`, round `0`'s
challenges `ch = [c, β, γ]`, Flock's transcript `fd` (π1-rec3's Flock rounds: `c'`, …, the slices and the ring map
`f_0 … f_5`), `C2`'s candidate, `t`, the values at `t`, `ρ`, `λ`.

* **The relations at `t`** (`relsAt`): the code link's (`mainRelsE`, `heapRelationsE`, Flock's ring-switch term
  with `targetE`), as `finalE` computes them;
* **the relations' differences** (`diffs`): per commitment, each relation on its candidate stack the way the batch
  reads it — a term's weight on the batch's cube (`termW`, `weightAtE` of the term alone) at the point `combineE`
  merges its point into (`mergedPoint`), against the stack zero-extended (`stE`) — plus its value;
* **the batch** (`prod`, `target`): `Σ_{k<3} λ^k W_k C_k` over the batch's variables (`weightAtE` of each
  commitment's combined claim, `combAt`), and `Σ_k λ^k v_k`;
* **the merge polynomial** (`zb`): `Z_bad = (y_0 + X)(y_0 + p_0)` at Flock's point's first coordinate;
* **`q_flock`** (`qf`): `C1`'s `2^(11 + κ)` words from its offset.

Out of range (row counts not as the verifier accepts them, `CountsFit`), for a Flock result not of its shape
(`FlockGood`) or for fewer values than the verifier reads (`ValsFit`), the model is degenerate: the differences hold a `1`, the batch is empty with target `1`.
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound Spec Spec.Pi1 Spec.KeccakVm Pi1.Sound.Code Polynomial Finset

/-! ## A relation's difference on a stack -/

/-- **A term's weight at the batch's cube point `u`** (`weightAtE` of the term alone, coefficient `1`). -/
def termW (L : StackLayout) (ringMap : List E) (V : ℕ) (column : Column) (pt : List E) (twist u : ℕ) : E :=
  weightAtE ⟨[pt], [(column, 0, twist, 1)], 0, 1⟩ L (bitsE u V) 0 ringMap

/-- **A stack, zero-extended** past its `2^vars` words (the batch's `C_k`). -/
def stE (C : Stk) (vars u : ℕ) : E := if u < 2 ^ vars then ofK (C u) else 0

/-- **A commitment's relations** (`combine`'s `mine`), in order. -/
def mine (rels : List (Relation E)) (c : Commitment) : List (Relation E) := rels.filter (·.commitment == c)

/-- `combineE`'s points: every term's point, each once, in order of first use. -/
def combinePoints (rels : List (Relation E)) : Array (List E) :=
  rels.foldl (fun points r ↦ r.terms.foldl (fun points tm ↦
    match points.findIdx? (samePointE · tm.point) with
    | some _ => points
    | none => points.push tm.point) points) #[]

/-- `combineE`'s longest point extending point `p` (the first among the longest). -/
def longestIdx (points : Array (List E)) (p : ℕ) : ℕ :=
  let candidates := (List.range points.size).filter fun q ↦
    points[q]!.length ≥ points[p]!.length && samePointE (points[q]!.take points[p]!.length) points[p]!
  let top := candidates.foldl (fun m q ↦ max m points[q]!.length) 0
  (candidates.find? fun q ↦ points[q]!.length == top).getD p

/-- **The point `combineE` reads a term at `p` with**: of the points having `p` as a prefix, the longest. -/
def mergedPoint (rels : List (Relation E)) (p : List E) : List E :=
  let points := combinePoints rels
  points[longestIdx points (((points.findIdx? (samePointE · p))).getD 0)]!

/-- **A relation's difference**: `Σ terms + value`, each term its coefficient times its weight's inner product with
the stack, at its merged point. -/
noncomputable def relDiff (L : StackLayout) (ringMap : List E) (V : ℕ) (C : Stk) (mp : List E → List E)
    (r : Relation E) : E :=
  (r.terms.map fun tm ↦ tm.coefficient *
    ∑ u ∈ range (2 ^ V), termW L ringMap V tm.column (mp tm.point) tm.twist u * stE C L.vars u).sum + r.value

/-- The commitment of the batch's `k`-th product. -/
def cm (k : ℕ) : Commitment := commitments.getD k .c1

/-- The empty claim (a commitment with no relation). -/
def zeroClaim : Combined E := ⟨[], [], 0, 0⟩

/-! ## The deployment's data -/

/-- **A deployment**: π1's shape and the Keccak VM's program (`Security.Pi1.Deployment`'s fields). -/
structure Dep where
  shape : Shape
  program : Spec.KeccakVm.Program

/-- Flock's instance bits `κ`: `SHA3`'s height. -/
def Dep.κ (D : Dep) : ℕ := kappa D.shape

/-- **The statement**: the public input and round `0`'s row counts as read. -/
abbrev St4 : Type := Bytes × List E

/-- **The row counts the verifier accepts** (`countZerosE`'s range checks): six, each an integer at most `2^h`. -/
def CountsFit (S : Shape) (ints : List E) : Prop :=
  ints.length = S.heights.length ∧
    ∀ j < ints.length, ∃ n : ℕ, n ≤ 2 ^ S.heights.getD j 0 ∧ n < 2 ^ 32 ∧ ints.getD j 0 = eK n.toUInt64

/-- Flock's last round (the slices and the ring map `f_0 … f_5`) in its transcript. -/
def flockLast (κ : ℕ) (fd : Done) : UMsg × List E := fd.getD (28 + κ) ((none, []), [])

/-- **The ring map** `f_0 … f_5`. -/
def ringMapAt (κ : ℕ) (fd : Done) : List E := (flockLast κ fd).2

/-- **`FlockGood`**: Flock's point has `kWords + κ` coordinates, its last round `64` slices and a ring map of `6`. -/
def FlockGood (κ : ℕ) (fd : Done) : Prop :=
  (UniKeccakSound.KF.kOutT κ (UniKeccakSound.KF.sampRec3 κ) fd).1.length = _root_.KeccakVm.kWords + κ ∧
    (flockLast κ fd).1.2.length = 64 ∧ (ringMapAt κ fd).length = 6

/-- **Flock's point** (`verify_walked`'s). -/
def flockPointAt (κ : ℕ) (fd : Done) : List E :=
  (UniKeccakSound.KF.kOutT κ (UniKeccakSound.KF.sampRec3 κ) fd).1

/-- The point `t`'s digits, as the verifier draws them. -/
def wOf (S : Shape) (t : E) : List E := digitsE t (max S.heap.h (S.constraintVars + 4) + 2)

/-- **`C2`'s leaf chunks** (`heapRelationsE`'s second part, which reads the shape only). -/
def leafChunksOf (S : Shape) : List (ℕ × List ℕ) :=
  (heapRelationsE S [] [] 0 [] ⟨[], #[], 0, 0, 0, 0, 0, 0⟩ #[]).2.toList

/-- **The stacks' layouts** (`stack_layouts`). -/
def layoutsOf (S : Shape) : List (Commitment × StackLayout) :=
  stackLayouts S (c2Columns S.heap.h (chunks (constraintCount S)) (leafChunksOf S))

/-- A commitment's layout. -/
def layoutOf (S : Shape) (c : Commitment) : StackLayout := (((layoutsOf S).find? (·.1 == c)).map (·.2)).getD default

/-- **The batch's variables**: the largest stack's. -/
def batchV (S : Shape) : ℕ := batchVarsOf (layoutsOf S)

/-- **The relations at `t`** (`finalE`'s, before the combination): the values at `t`'s and the constraint
quotient's, `C2`'s heap and quotients, Flock's ring-switch term. -/
def relsAt (D : Dep) (s : St4) (ch : List E) (fd : Done) (t : E) (vals : List E) : List (Relation E) :=
  let S := D.shape
  let heights := S.heights
  let countBits := countBitsE heights s.2
  let (c, beta, gamma) := (ch.getD 0 0, ch.getD 1 0, ch.getD 2 0)
  let alphas := squaresE c 4
  let weights := (UniStatement.eqKernel alphas).toList
  let w := wOf S t
  let active := (countBits.zip heights).map fun (bs, r) ↦ activeVanishingFromBitsE w bs r
  let m := mainRelsE S (publicWords s.1) alphas weights beta gamma t w vals
  let relations := (heapRelationsE S active weights beta w m m.relations).1
  (relations.push ⟨[⟨.qflock, flockPointAt D.κ fd, ringTwist, 1⟩],
    targetE (flockLast D.κ fd).1.2 (ringMapAt D.κ fd)⟩).toList

/-- A commitment's combined claim. -/
def combAt (D : Dep) (s : St4) (ch : List E) (fd : Done) (t : E) (vals : List E) (ρ : E) (c : Commitment) :
    Combined E :=
  (combineE (relsAt D s ch fd t vals) c ρ).getD zeroClaim

/-- The setup's words as a stack. -/
noncomputable def setupStk (D : Dep) : Stk := Pi1.Piop.stk ⟨_, setupWords D.program D.shape⟩

/-- The candidate stack of a commitment: `C1`'s, `C2`'s, the setup's. -/
noncomputable def stackFor (D : Dep) (c1 c2 : Stk) : Commitment → Stk
  | .c1 => c1
  | .c2 => c2
  | .setup => setupStk D

/-- **The values at `t` the verifier reads**: at least the tables' parts' (their sent values and fingerprints). -/
def ValsFit (vals : List E) : Prop := (tables.map tableReadsE).sum ≤ vals.length

open Classical in
/-- **The relations' differences**: per commitment (`C1`, `C2`, the setup) its relations' differences. -/
noncomputable def diffs (D : Dep) (s : St4) (c1 : Stk) (ch : List E) (fd : Done) (c2 : Stk) (t : E)
    (vals : List E) : List (List E) :=
  if CountsFit D.shape s.2 ∧ FlockGood D.κ fd ∧ ValsFit vals then
    commitments.map fun c ↦ (mine (relsAt D s ch fd t vals) c).map
      (relDiff (layoutOf D.shape c) (ringMapAt D.κ fd) (batchV D.shape) (stackFor D c1 c2 c)
        (mergedPoint (mine (relsAt D s ch fd t vals) c)))
  else [[1]]

open Classical in
/-- **The batch**: `Σ_{k<3} λ^k W_k C_k` over the batch's variables, `W_k` the combined claim's `weightAtE` at the
cube's points, `C_k` the stack zero-extended. -/
noncomputable def prod (D : Dep) (s : St4) (c1 : Stk) (ch : List E) (fd : Done) (c2 : Stk) (t : E)
    (vals : List E) (ρ l : E) : ProdSum :=
  if CountsFit D.shape s.2 ∧ FlockGood D.κ fd ∧ ValsFit vals then
    { vars := batchV D.shape
      n := 3
      coef := fun k ↦ l ^ k
      A := fun k u ↦ weightAtE (combAt D s ch fd t vals ρ (cm k)) (layoutOf D.shape (cm k))
            (bitsE u (batchV D.shape)) 0 (ringMapAt D.κ fd)
      B := fun k u ↦ stE (stackFor D c1 c2 (cm k)) (layoutOf D.shape (cm k)).vars u }
  else { vars := batchV D.shape, n := 0, coef := fun _ ↦ 0, A := fun _ _ ↦ 0, B := fun _ _ ↦ 0 }

open Classical in
/-- **The batch's target**: `Σ_{k<3} λ^k v_k`. -/
noncomputable def target (D : Dep) (s : St4) (_c1 : Stk) (ch : List E) (fd : Done) (_c2 : Stk) (t : E)
    (vals : List E) (ρ l : E) : E :=
  if CountsFit D.shape s.2 ∧ FlockGood D.κ fd ∧ ValsFit vals then
    ∑ k ∈ range 3, l ^ k * (combAt D s ch fd t vals ρ (cm k)).value
  else 1

/-! ## The merge polynomial, `q_flock` -/

/-- The coordinate functional `y_l(X) = Σ_m a_{l,m} X^(2^m)` (`coordinatesAt`). -/
noncomputable def yP (a : Array (Array K)) (l : ℕ) : Polynomial E :=
  ((List.range a.size).map fun m ↦ C (ofK ((a.getD l #[]).getD m 0)) * X ^ (2 ^ m)).sum

/-- **`Z_bad`**: `(y_0 + X)(y_0 + p_0)`, `p_0` Flock's point's first coordinate. -/
noncomputable def zBad (S : Shape) (p0 : E) : Polynomial E :=
  (yP (coordinateFunctionals (S.heights.getD opSha3 0)) 0 + X) *
    (yP (coordinateFunctionals (S.heights.getD opSha3 0)) 0 + C p0)

/-- **The merge polynomial** at Flock's point. -/
noncomputable def zb (D : Dep) (fd : Done) : Polynomial E := zBad D.shape ((flockPointAt D.κ fd).getD 0 0)

/-- `q_flock`'s offset in `C1`. -/
def qfOff (S : Shape) : ℕ := (((layoutOf S .c1).limbs .qflock).headD (0, 0, 0)).2.2

/-- **`C1`'s column `q_flock`**: `2^(11 + κ)` words from its offset. -/
def qf (S : Shape) (κ : ℕ) (c : Stk) : LeanVM.Protocol.Column (_root_.KeccakVm.kWords + κ) :=
  ⟨Vector.ofFn fun x ↦ c (qfOff S + x.val)⟩

end Pi1.Ids

end
