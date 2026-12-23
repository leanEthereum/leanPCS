-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. The program's shape is legacy
-- `UniKeccakSound/Rec4/Prog4.lean`'s (`main4ProgK`, `zeros4K`, `vFront4`) on `Spec.Pi1.reduce`.
module

public import Pi1.Sound.Code.Rounds
public import Pi1.Sound.Code.Pure
public import Pi1.Flock.Keccak.Link

/-!
# π1-rec4's verifier as a chain program

`Spec.Pi1.reduce shape publicWords` (`crates/leanvm/univariate/src/verifier.rs`, `reduce` at `KECCAK_REC4`) reads
the stream round by round (`rounds shape`, laid out by `layout shape`); everything else it does is a pure function of
what it read and drew. **`prog shape publicWords`** is that chain program (`UniSound.ChainProg`): the rounds, the
values each round requires zero, a tail of three values, and the reduction (`Link.lean`: `reduce` runs as
`runW (prog shape publicWords) (layout shape)`).

A transcript's round (`Done`) is its message (`C1`'s and `C2`'s root halves; the values in read order: round `0`'s
six row counts then `C1`'s out-of-domain answer, `C2`'s 64 slices then its out-of-domain answer) and its challenges
(round `0`'s `c, β, γ` and Flock's first eq coordinate `c'`; `C2`'s `t` and the ring map's `f_0 … f_3`; the values'
`ρ, λ, f_4, f_5`; one a Flock round; one, narrow, a batch round).

* **The zeros**: round `0`'s range checks of the row counts (`countZerosE`); `C2`'s round, Flock's structured
  terminal plus the lincheck's last claim on the slices (`flockZeroE`: legacy's `KF.kTerm` on Flock's front read as
  π1-rec3's, `vFront4`); the tail's, the batch's terminal (`finalE`'s second component).
* **The reduction** (`finalE`'s first component): the roots and out-of-domain answers, the batch's openings, the
  number of relations, the stacks' variables. Its parts: `mainRelsE` (the values at `t` and their relations, the
  constraint quotient's), `heapRelationsE` (`C2`'s heap and quotients).
-/

@[expose] public section

namespace Pi1.Sound.Code

open Spec Spec.Pi1 Spec.KeccakVm LeanVM.Parameters UniSound

/-! ## Reading a transcript -/

/-- Round `j` of a transcript (an empty round past its end). -/
def roundAt (done : Done) (j : Nat) : UMsg × List E := done.getD j ((none, []), [])

/-- `SHA3`'s height, Flock's instance bits `κ`. -/
def kappa (shape : Shape) : Nat := shape.heights.getD opSha3 0

/-- **Flock's front read as π1-rec3's** (legacy `vFront4`): its first round `c'` (round `0`'s fourth challenge),
then the transcript's rounds `1 … 27 + κ`. -/
def vFront4 (κ : Nat) (done : Done) : Done :=
  ((none, []), [(roundAt done 0).2.getD 3 0]) :: (done.drop 1).take (27 + κ)

/-! ## Round `0`: the row counts -/

/-- **The row counts' range checks** (`reduce`'s step 0, in its order): for a count `c` of height `r`,
`c >> (r + 1)` (its bits `r + 1 … 31`) and bit `r` times the bits below. -/
def countZerosE (heights : List Nat) (ints : List E) : List E :=
  (heights.zip ints).flatMap fun (r, c) ↦ [eBits c (r + 1) 32, eBits c r 1 * eBits c 0 r]

/-- **The row counts' bits** `0 … r`. -/
def countBitsE (heights : List Nat) (ints : List E) : List (List E) :=
  (heights.zip ints).map fun (r, c) ↦ (List.range (r + 1)).map fun b ↦ eBits c b 1

/-! ## Flock -/

/-- **Flock's zero** in `C2`'s round (legacy `zeros4K`): the structured terminal plus the lincheck's last claim on the
front and the slices. -/
def flockZeroE (κ : Nat) (done : Done) (slices : List E) : E :=
  UniKeccakSound.KF.kTerm κ (UniKeccakSound.KF.sampRec3 κ) (vFront4 κ done) slices

/-- **Flock's point** (`verify_walked`'s: the lincheck's challenges reversed, then the instance coordinates). -/
def flockPointE (κ : Nat) (done : Done) : List E :=
  (UniKeccakSound.KF.kOutT κ (UniKeccakSound.KF.sampRec3 κ) (vFront4 κ done ++ [((none, []), [])])).1

/-! ## The values at `t` -/

/-- **The values at `t`, their relations** (`reduce`'s steps 4 and 5): each table's part, then the memory's, the
bytecode's, the heap's value and the constraint quotient's, with the relations they take part in. Returns the tables'
parts, the relations, and the memory's and the bytecode's pull and push fingerprints, the heap's value and the
constraint quotient's. -/
structure MainRels where
  parts : List (TablePart E)
  relations : Array (Relation E)
  memoryPull : E
  memoryPush : E
  bytecodePull : E
  bytecodePush : E
  heapValue : E
  constraintValue : E

/-- A table's part on its values, added to the parts and the relations. -/
def mainTableStepE (heights : List Nat) (weights : List E) (beta : E) (w : List E)
    (acc : Array (TablePart E) × Array (Relation E)) (table : KeccakVm.Table) (vs : List E) :
    Array (TablePart E) × Array (Relation E) :=
  let ((part, rels), _) := tablePartE table (heights.getD table.opcode 0) weights beta w vs
  (acc.1.push part, acc.2 ++ rels.toArray)

/-- **`mainRelsE`** on the values read at `t`. -/
def mainRelsE (shape : Shape) (publicWords alphas weights : List E) (beta gamma t : E) (w vals : List E) :
    MainRels :=
  let heights := shape.heights
  let (parts, relations) := foldReads (mainTableStepE heights weights beta w) tableReadsE tables
    ((#[] : Array (TablePart E)), (#[] : Array (Relation E))) vals
  let vals := vals.drop (tables.map tableReadsE).sum
  let lm := shape.logMemory
  let memoryFinalCount := vals.getD 0 0
  let address := vals.getD 1 0
  let memoryPull := vals.getD 2 0
  let relations := relations.push ⟨[term (.memory 3) (w.take lm) 1], memoryFinalCount⟩
  let relations := relations.push ⟨[term .address (w.take lm) 1], address⟩
  let memoryTerms := (List.range 3).map fun k ↦ term (.memory k) (w.take lm) weights[3 + k]!
  let memoryValue := memoryPull + beta + weights[0]! * sepMem + weights[1]! * address +
    weights[2]! * memoryFinalCount
  let relations := relations.push ⟨memoryTerms, memoryValue⟩
  let memoryPush := memoryPull + weights[2]! * (1 + memoryFinalCount)
  let lb := shape.logBytecode
  let bytecodeFinalCount := vals.getD 3 0
  let bytecodePull := vals.getD 4 0
  let relations := relations.push ⟨[term .bytecodeFinal (w.take lb) 1], bytecodeFinalCount⟩
  let tupleValue := bytecodePull + beta + weights[2]! * bytecodeFinalCount
  let relations := relations.push ⟨[term .bytecodeTuple (alphas ++ w.take lb) 1], tupleValue⟩
  let bytecodePush := bytecodePull + weights[2]! * (1 + bytecodeFinalCount)
  let heapValue := vals.getD 5 0
  let constraintValue := vals.getD 6 0
  let relations := relations.push
    (constraintRelationE shape parts.toList publicWords gamma t w constraintValue)
  ⟨parts.toList, relations, memoryPull, memoryPush, bytecodePull, bytecodePush, heapValue, constraintValue⟩

/-! ## `C2`: the heap and the quotients -/

/-- **A heap block's relation** (`reduce`'s step 6): an unused block's leaves are one; a used block's
`R_b(o_b + t) P_pull + scale · Q_b(t) = P_push`, its leaf quotient's chunks recorded. -/
def heapBlockStepE (h : Nat) (active w : List E) (m : MainRels)
    (acc : Array (Relation E) × Array (Nat × List Nat)) (bi : Block × Nat) :
    Array (Relation E) × Array (Nat × List Nat) :=
  let (relations, leafChunks) := acc
  let (block, index) := bi
  let mixed := (List.range h).map fun l ↦
    let constant := pointE (block.position >>> l)
    if l < block.r then w[l]! + constant else constant
  let n := 2 ^ block.r
  let wr := w[block.r]!
  match block.leaves with
  | .unused => (relations.push ⟨[term .heap mixed 1], 1⟩, leafChunks)
  | leaves =>
    let (pull, push, count, scale) : E × E × Nat × E := match leaves with
      | .memory => (m.memoryPull, m.memoryPush, degree (2 * (n - 1)) n + 1, wr)
      | .bytecode => (m.bytecodePull, m.bytecodePush, degree (2 * (n - 1)) n + 1, wr)
      | .table tIdx =>
        let part := m.parts.toArray[tIdx]!
        let z := active[tIdx]!
        let sq := z * z
        (part.pull * wr + sq, part.push * wr + sq, tableLeafCount (tables.getD tIdx default) block.r, wr * z)
      | .unused => (1, 1, 0, 1)
    let sizes := chunks count
    let quotient := quotientTermsE (fun chunk ↦ .leafQuotient index chunk) sizes w scale
    (relations.push ⟨term .heap mixed pull :: quotient, push⟩, leafChunks.push (index, sizes))

/-- **`C2`'s relations** (`reduce`'s step 6): the heap's value, its tree, its root, each block's leaves (a used
block's leaf quotient's chunks recorded), the constraint quotient's chunks. Returns the relations after `relations`
and the leaf chunks. -/
def heapRelationsE (shape : Shape) (active : List E) (weights : List E) (beta : E) (w : List E) (m : MainRels)
    (relations : Array (Relation E)) : Array (Relation E) × Array (Nat × List Nat) :=
  let heap := shape.heap
  let h := heap.h
  let lb := shape.logBytecode
  let constraintChunks := chunks (constraintCount shape)
  let atT := w.take h
  let relations := relations.push ⟨[term .heap atT 1], m.heapValue⟩
  let atS := (w.drop 1).take h
  let atNext := atT.set 0 (atT[0]! + 1)
  let treeTerms := [term .heap atS w[1]!, term .heap atNext (w[1]! * m.heapValue),
    term (.treeQuotient 0) atT w[h]!, term (.treeQuotient 1) [] (w[h]! * w[h]!)]
  let relations := relations.push ⟨treeTerms, 0⟩
  let atOne := (List.range h).map fun l ↦ if l = 0 then (1 : E) else 0
  let init := beta + weights[0]! * sepState + weights[1]! + weights[2]!
  let fin := beta + weights[0]! * sepState + weights[1]! * gpow (2 ^ lb - 1) + weights[2]!
  let relations := relations.push ⟨[term .heap atOne init], fin⟩
  let (relations, leafChunks) := heap.blocks.zipIdx.foldl (heapBlockStepE h active w m)
    (relations, (#[] : Array (Nat × List Nat)))
  (relations.push ⟨quotientTermsE .constraintQuotient constraintChunks w 1, m.constraintValue⟩, leafChunks)

/-! ## The whole reduction -/

/-- **The reduction and the batch's terminal**, from a transcript's rounds and its tail (`reduce` after its reads). -/
def finalE (shape : Shape) (publicWords : List E) (done : Done) (tl : List E) : Reduced E × E :=
  let heights := shape.heights
  let κ := kappa shape
  let h := shape.heap.h
  let rW := shape.constraintVars
  -- Round 0.
  let r0 := roundAt done 0
  let ints := r0.1.2.take heights.length
  let countBits := countBitsE heights ints
  let root1 := r0.1.1.getD (0, 0)
  let ood1 := r0.1.2.getD heights.length 0
  let bus := r0.2
  let (c, beta, gamma) := (bus[0]!, bus[1]!, bus[2]!)
  let alphas := squaresE c 4
  let weights := (UniStatement.eqKernel alphas).toList
  -- Flock.
  let flockPoint := flockPointE κ done
  -- `C2`'s round.
  let r2 := roundAt done (c2Round shape)
  let root2 := r2.1.1.getD (0, 0)
  let slices := r2.1.2.take Spec.Pi1.kBits
  let ood2 := r2.1.2.getD Spec.Pi1.kBits 0
  let pointDraw := r2.2
  let t := pointDraw[0]!
  let w := digitsE t (max h (rW + 4) + 2)
  let active := (countBits.zip heights).map fun (bs, r) ↦ activeVanishingFromBitsE w bs r
  -- The values at `t`.
  let rv := roundAt done (c2Round shape + 1)
  let m := mainRelsE shape publicWords alphas weights beta gamma t w rv.1.2
  let (relations, leafChunks) := heapRelationsE shape active weights beta w m m.relations
  -- The late draw, Flock's claim, the combination, the batch.
  let late := rv.2
  let (rho, lambda) := (late[0]!, late[1]!)
  let ringMap := pointDraw.drop 1 ++ [late[2]!, late[3]!]
  let relations := relations.push ⟨[⟨.qflock, flockPoint, ringTwist, 1⟩], targetE slices ringMap⟩
  let combined := commitments.filterMap fun commitment ↦
    (combineE relations.toList commitment rho).map (commitment, ·)
  let layouts := stackLayouts shape (c2Columns h (chunks (constraintCount shape)) leafChunks.toList)
  let batchRounds := (done.drop (c2Round shape + 2)).map valsChalOf
  let (r, _, last) := sumcheckPairsE (batchTargetE combined lambda) 2 (batchVarsOf layouts) batchRounds
  let (openings, zero) := batchEndE combined layouts ringMap lambda r last tl
  (⟨(root1, root2), (ood1, ood2), openings, relations.size, layouts.map fun (c, l) ↦ (c, l.vars)⟩, zero)
where
  /-- A batch round's values and challenge. -/
  valsChalOf (x : UMsg × List E) : List E × E := (x.1.2, x.2.headD 0)

/-! ## The chain program -/

/-- **π1-rec4's verifier as a chain program** at a shape and the public input's words: the rounds `rounds shape`;
round `0`'s zeros the row counts' range checks, `C2`'s Flock's zero; a tail of three values (the stacks' at the
batch's point), the batch's terminal its zero; the reduction its result. -/
def prog (shape : Shape) (publicWords : List E) : ChainProg (Reduced E) where
  rounds := rounds shape
  zeros done msg :=
    if done.length = 0 then countZerosE shape.heights (msg.2.take shape.heights.length)
    else if done.length = c2Round shape then [flockZeroE (kappa shape) done (msg.2.take Spec.Pi1.kBits)]
    else []
  tail := tailCount
  tailZeros done tl := [(finalE shape publicWords done tl).2]
  out done tl := (finalE shape publicWords done tl).1

theorem prog_rounds (shape : Shape) (publicWords : List E) : (prog shape publicWords).rounds = rounds shape := rfl

theorem prog_tail (shape : Shape) (publicWords : List E) : (prog shape publicWords).tail = 3 := rfl

theorem ns_flockRounds (shape : Shape) : ∀ s ∈ flockRounds shape, s.ns = 0 := by
  intro s hs
  simp only [flockRounds, List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at hs
  rcases hs with ((h | ⟨-, h⟩) | h) | ⟨-, h⟩ <;> subst h <;> rfl

theorem ns_batchRounds (vars : Nat) : ∀ s ∈ batchRounds vars, s.ns = 0 := by
  intro s hs
  simp only [batchRounds, List.mem_append, List.mem_replicate] at hs
  rcases hs with ⟨-, h⟩ | h
  · subst h; rfl
  · split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; rfl
    · simp at h

/-- **The layout fits the rounds**: round `0`'s six integers and its out-of-domain answer, `C2`'s 64 slices before
its root, each round's draw its challenges. -/
theorem layout_fits (shape : Shape) : (layout shape).Fits (rounds shape) := by
  intro j hj
  have hc2 : c2Round shape = 1 + (flockRounds shape).length := rfl
  have hr : rounds shape = (([⟨true, shape.heights.length + 1, 3⟩] ++ flockRounds shape) ++
      [⟨true, Spec.Pi1.kBits + 1, 4⟩, ⟨false, valuesCount, 3⟩]) ++ batchRounds (batchVars shape) := rfl
  have hl : (rounds shape).length = 1 + (flockRounds shape).length + 2 + (batchRounds (batchVars shape)).length := by
    rw [hr]; simp; omega
  have hget := List.getElem?_eq_getElem hj
  simp only [layout]
  rcases Nat.lt_or_ge j 1 with h0 | h1
  · obtain rfl : j = 0 := by omega
    simp [rounds, Draw.count, hc2, show 0 ≠ 1 + (flockRounds shape).length by omega]
  rcases Nat.lt_or_ge j (c2Round shape) with h2 | h2
  · have hx : (rounds shape)[j]? = (flockRounds shape)[j - 1]? := by
      rw [hr, List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
        List.getElem?_append_right (by simp; omega)]
      simp
    rw [hget] at hx
    have := ns_flockRounds shape _ (List.mem_of_getElem? hx.symm)
    simp [show j ≠ 0 by omega, h2, show j ≠ c2Round shape by omega, Draw.count, this]
  rcases Nat.lt_or_ge j (c2Round shape + 1) with h3 | h3
  · obtain rfl : j = c2Round shape := by omega
    have hx : (rounds shape)[c2Round shape]? = some ⟨true, Spec.Pi1.kBits + 1, 4⟩ := by
      rw [hr, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
      simp [hc2, show 1 + (flockRounds shape).length - ((flockRounds shape).length + 1) = 0 by omega]
    rw [hget] at hx
    simp [Option.some.inj hx, show c2Round shape ≠ 0 by omega, Draw.count]
  rcases Nat.lt_or_ge j (c2Round shape + 2) with h4 | h4
  · obtain rfl : j = c2Round shape + 1 := by omega
    have hx : (rounds shape)[c2Round shape + 1]? = some ⟨false, valuesCount, 3⟩ := by
      rw [hr, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
      simp [hc2]
    rw [hget] at hx
    simp [Option.some.inj hx, Draw.count]
  · have hx : (rounds shape)[j]? = (batchRounds (batchVars shape))[j - (c2Round shape + 2)]? := by
      rw [hr, List.getElem?_append_right (by simp; omega)]
      simp [hc2]
      congr 1
      omega
    rw [hget] at hx
    have := ns_batchRounds _ _ (List.mem_of_getElem? hx.symm)
    simp [show j ≠ 0 by omega, show ¬ j < c2Round shape by omega, show j ≠ c2Round shape by omega,
      show j ≠ c2Round shape + 1 by omega, Draw.count, this]


end Pi1.Sound.Code

end
