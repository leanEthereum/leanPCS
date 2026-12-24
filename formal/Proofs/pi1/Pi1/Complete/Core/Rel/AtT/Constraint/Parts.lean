-- New here: the prover's parts of `Q_W` against the verifier's constraint fold, at `t` (completeness).
module

public import Pi1.Complete.Core.Rel.AtT.Constraint2
public import Pi1.Complete.Core.Rel.Quot.Part

/-!
# The prover's parts of `Q_W` and the verifier's reads

* **The powers** (`constraintParts_eq`): the prover's parts (`Spec.Pi1.Prover.constraintParts`) carry, table by table,
  the powers of `γ` the verifier's fold runs through (`partOf`: `JUMP`'s two, the counters', the lanes', from the
  fold's power `p`, the next power `tableNext γ table p`); the public part's three powers follow the tables'.
* **A part without lanes at `t`** (`tableNum_eq_partNum`): the verifier's read of a table other than `SHA3` is the
  value at `t` of `Rel.Quot`'s numerator (`partNum`) of the prover's part, when the sent values and the columns read are
  the columns' polynomials at `t`.
* **The lanes** (`incs_slotNum`): `SHA3`'s lane reads are the prover's copies, `g_j (lane_j(t) + q_j(y) + offset_j)`.
* **The public lines** (`incs_lineNum`): their read is `Rel.Quot`'s public numerator (`pubNum`) at `t`.
* **Table by table** (`forall₂_tableReads`): a fact of each table's read and the prover's part, at the same power,
  holds of the two lists.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Polynomial QuotientSecurity

namespace Pi1.Complete.Core.AtT

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Pi1.Sound.Code Pi1.Complete.Core.Values
open Pi1.Complete.Core.Quot (colP memPoly partNum jumpNum counterNum pubNum)
open Base.Novel (nov)

/-! ## The powers -/

/-- `SHA3`'s copies from the power `q` (`constraint_parts`' lanes): one a lane, its power, column, slot, offset. -/
def copiesFrom (gamma : E) : List (String × ℕ) → E → List (E × ℕ × ℕ × UInt64)
  | [], _ => []
  | (name, c) :: l, q => match keccakSlot name with
    | some slot => (q, c, slot, keccakSlotOffset name) :: copiesFrom gamma l (q * gamma)
    | none => copiesFrom gamma l q

/-- **The prover's part of a table** at the power `p` (`constraint_parts`' step). -/
def partOf (shape : Shape) (gamma : E) (table : KeccakVm.Table) (p : E) : ConstraintPart :=
  let t := table.opcode
  let r := shape.heights.getD t 0
  let n := 2 ^ r
  let (jump, p1) := if t = opJump then (some (p, p * gamma), p * gamma * gamma) else (none, p)
  let copies := if t = opSha3 then copiesFrom gamma table.columns.zipIdx (p1 * gamma) else []
  let most := degree ((n - 1) * (1 + table.countColumns.length)) n
  let most := if jump.isSome then max most (degree n 2) else most
  let most := if copies.isEmpty then most else max most (degree (r * (n / 2)) n)
  ⟨t, r, most + 1, jump, p1, copies⟩

/-- The prover's parts of the tables from the power `p`. -/
def partsFrom (shape : Shape) (gamma : E) : List KeccakVm.Table → E → List ConstraintPart
  | [], _ => []
  | table :: l, p => partOf shape gamma table p :: partsFrom shape gamma l (tableNext gamma table p)

theorem foldl_copies (gamma : E)
    (f : List (E × ℕ × ℕ × UInt64) × E → String × ℕ → List (E × ℕ × ℕ × UInt64) × E)
    (hf : ∀ cs q nc, f (cs, q) nc = match keccakSlot nc.1 with
      | some slot => (cs ++ [(q, nc.2, slot, keccakSlotOffset nc.1)], q * gamma)
      | none => (cs, q)) :
    ∀ (l : List (String × ℕ)) (cs : List (E × ℕ × ℕ × UInt64)) (q : E),
      l.foldl f (cs, q) = (cs ++ copiesFrom gamma l q, pows (slotNext gamma) l q)
  | [], cs, q => by simp [copiesFrom, pows]
  | (name, c) :: l, cs, q => by
    rw [List.foldl_cons, hf]
    cases hk : keccakSlot name with
    | none =>
      simp only [hk]
      rw [foldl_copies gamma f hf l cs q]
      simp only [copiesFrom, hk, pows, List.foldl_cons, slotNext]
    | some slot =>
      simp only [hk]
      rw [foldl_copies gamma f hf l _ (q * gamma)]
      simp only [copiesFrom, hk, pows, List.foldl_cons, slotNext, List.append_assoc, List.cons_append,
        List.nil_append]

theorem foldl_parts (shape : Shape) (gamma : E) (f : List ConstraintPart × E → KeccakVm.Table → List ConstraintPart × E)
    (hf : ∀ ps p table, f (ps, p) table = (ps ++ [partOf shape gamma table p], tableNext gamma table p)) :
    ∀ (l : List KeccakVm.Table) (ps : List ConstraintPart) (p : E),
      l.foldl f (ps, p) = (ps ++ partsFrom shape gamma l p, pows (fun x p ↦ tableNext gamma x p) l p)
  | [], ps, p => by simp [partsFrom, pows]
  | table :: l, ps, p => by
    rw [List.foldl_cons, hf, foldl_parts shape gamma f hf l]
    simp only [partsFrom, pows, List.foldl_cons, List.append_assoc, List.cons_append, List.nil_append]

/-- **The prover's parts are the fold's**: table by table at the fold's powers (`partOf`, `partsFrom`), the public
part's three powers after the tables'. -/
theorem constraintParts_eq (shape : Shape) (gamma : E) :
    constraintParts shape gamma = (partsFrom shape gamma tables 1,
      [pows (fun x p ↦ tableNext gamma x p) tables 1, pows (fun x p ↦ tableNext gamma x p) tables 1 * gamma,
        pows (fun x p ↦ tableNext gamma x p) tables 1 * gamma * gamma]) := by
  unfold constraintParts
  rw [foldl_parts shape gamma _ ?hf]
  · simp
  · intro ps p table
    have hjs : opJump ≠ opSha3 := by decide
    have hsj : opSha3 ≠ opJump := by decide
    unfold partOf tableNext
    by_cases hj : table.opcode = opJump
    · simp only [hj, hjs, ↓reduceIte]
    · by_cases hs : table.opcode = opSha3
      · simp only [hj, hs, hsj, ↓reduceIte]
        rw [foldl_copies gamma _ (fun cs q nc ↦ rfl)]
        simp
      · simp only [hj, hs, ↓reduceIte]

/-! ## A part without lanes at `t` -/

/-- Multiplicative folds of functions equal on the list are equal. -/
theorem foldl_mul_congr {α M : Type} [Mul M] (f g : α → M) (l : List α) :
    ∀ (a : M), (∀ c ∈ l, f c = g c) → l.foldl (fun acc c ↦ acc * f c) a = l.foldl (fun acc c ↦ acc * g c) a := by
  induction l with
  | nil => intro a _; rfl
  | cons c l ih =>
    intro a h
    simp only [List.foldl_cons]
    rw [h c (by simp), ih _ (fun x hx ↦ h x (by simp [hx]))]

theorem foldl_mul_assoc {α : Type} (f : α → E) :
    ∀ (l : List α) (a : E), l.foldl (fun acc c ↦ acc * f c) a = a * l.foldl (fun acc c ↦ acc * f c) 1
  | [], a => by simp
  | c :: l, a => by
    simp only [List.foldl_cons]
    rw [foldl_mul_assoc f l (a * f c), foldl_mul_assoc f l (1 * f c)]
    ring

/-- Evaluating a fold of polynomial products folds the evaluations. -/
theorem foldl_mulPoly_eval {α : Type} (P : α → E[X]) (t : E) :
    ∀ (l : List α) (A : E[X]),
      (l.foldl (fun acc c ↦ acc * P c) A).eval t = A.eval t * l.foldl (fun acc c ↦ acc * (P c).eval t) 1
  | [], A => by simp
  | c :: l, A => by
    simp only [List.foldl_cons]
    rw [foldl_mulPoly_eval P t l (A * P c), Polynomial.eval_mul, foldl_mul_assoc _ l (1 * (P c).eval t)]
    ring

/-- The columns a table's read takes from its sent values: `JUMP`'s `v_cond` and `b`, then the counters. -/
def readCols (table : KeccakVm.Table) : List ℕ :=
  (if table.opcode = opJump then [colIndex table.columns "v_cond", colIndex table.columns "b"] else []) ++
    table.countColumns

/-- **A part without lanes at `t`**: the verifier's read of a table other than `SHA3`, from the power `p`, is the
value at `t` of the prover's part's numerator (`partNum`), when its sent values and the columns it reads (`JUMP`'s
`w`, the counters' inverse) are the columns' polynomials at `t`. -/
theorem tableNum_eq_partNum (st : Stacks) (shape : Shape) (gamma t : E) (w : List E) (table : KeccakVm.Table)
    (vpart : TablePart E) (p : E) (cols : Array (Array K)) (inverse : Array K)
    (htab : KeccakVm.tables.getD table.opcode default = table) (hs : table.opcode ≠ opSha3)
    (hsent : ∀ c ∈ readCols table, (vpart.sent.getD c none).getD default =
      (colP (shape.heights.getD table.opcode 0) cols c).eval t)
    (hw : table.opcode = opJump → columnAt (st .c1) (.table table.opcode (colIndex table.columns "w"))
      (w.take (shape.heights.getD table.opcode 0)) =
        (colP (shape.heights.getD table.opcode 0) cols (colIndex table.columns "w")).eval t)
    (hinv : columnAt (st .c1) (.inverse table.opcode) (w.take (shape.heights.getD table.opcode 0)) =
      (memPoly (shape.heights.getD table.opcode 0) inverse).eval t) :
    tableNum st shape gamma t w (table, vpart) p = (partNum (partOf shape gamma table p) cols inverse).eval t := by
  have hc : ∀ c ∈ table.countColumns, (vpart.sent.getD c none).getD default =
      (colP (shape.heights.getD table.opcode 0) cols c).eval t :=
    fun c hc ↦ hsent c (List.mem_append_right _ hc)
  unfold tableNum partNum jumpNum counterNum partOf
  simp only [htab, hs, ↓reduceIte, add_zero]
  rw [foldl_mul_congr _ _ table.countColumns 1 hc]
  by_cases hj : table.opcode = opJump
  · have hv := hsent (colIndex table.columns "v_cond") (by simp [readCols, hj])
    have hb := hsent (colIndex table.columns "b") (by simp [readCols, hj])
    have hw' := hw hj
    simp only [hj, ↓reduceIte] at hv hb hw' hinv ⊢
    rw [hv, hb, hw', hinv]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_one, foldl_mulPoly_eval]
    ring
  · simp only [hj, ↓reduceIte]
    rw [hinv]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_one, foldl_mulPoly_eval,
      Polynomial.eval_zero, zero_add]
    ring

/-! ## `SHA3`'s lanes -/

/-- A lane's offset as the verifier adds it. -/
def offsetE (offset : UInt64) : E := if offset ≠ 0 then eK offset else 0

/-- **`SHA3`'s lane reads are the prover's copies**: `Σ_j g_j (lane_j(t) + q_j(y) + offset_j)`. -/
theorem incs_slotNum (st : Stacks) (table : KeccakVm.Table) (r : ℕ) (w y : List E) (gamma : E) :
    ∀ (l : List (String × ℕ)) (q : E), incs (slotNum st table r w y) (slotNext gamma) l q =
      ((copiesFrom gamma l q).map fun cp ↦ cp.1 * (columnAt (st .c1) (.table table.opcode cp.2.1) (w.take r) +
        slotAt (st .c1) cp.2.2.1 y + offsetE cp.2.2.2)).sum
  | [], _ => rfl
  | (name, c) :: l, q => by
    simp only [incs, copiesFrom]
    cases hk : keccakSlot name with
    | none =>
      simp only [slotNum, slotNext, hk, zero_add]
      exact incs_slotNum st table r w y gamma l q
    | some j =>
      simp only [slotNum, slotNext, hk, List.map_cons, List.sum_cons]
      rw [incs_slotNum st table r w y gamma l (q * gamma)]
      rfl

/-! ## The public lines -/

/-- **The public lines' read is the public numerator at `t`** (`pubNum`), when the memory's columns read are their
polynomials at `t` and the public words are the lines' limbs. -/
theorem incs_lineNum (st : Stacks) (lm : ℕ) (w : List E) (t gamma P : E) (publicWords : List E)
    (memory : List (Array K)) (l0 l1 : K × K)
    (hmem : ∀ k < 3, columnAt (st .c1) (.memory k) (w.take lm) = (memPoly lm (memory.getD k #[])).eval t)
    (h0 : publicWords[0]! = ofK l0.1) (h2 : publicWords[2]! = ofK l0.2)
    (h1 : publicWords[1]! = ofK l1.1) (h3 : publicWords[3]! = ofK l1.2) :
    incs (lineNum st lm w t) (lineNext gamma) (publicLines publicWords) P =
      (pubNum lm memory [P, P * gamma, P * gamma * gamma] [l0, l1, (0, 0)]).eval t := by
  unfold publicLines pubNum
  simp only [List.zipIdx, incs, lineNum, lineNext, List.zip_cons_cons, List.zip_nil_right, List.foldl_cons,
    List.foldl_nil, h0, h1, h2, h3]
  rw [hmem 0 (by omega), hmem 1 (by omega), hmem 2 (by omega)]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero,
    FlockSound.Uni.tx_ofK_add, Quot.ofK_zero']
  ring

/-! ## Table by table -/

/-- **A fact of each table's read and the prover's part**, at the same power, holds of the two lists. -/
theorem forall₂_tableReads (st : Stacks) (shape : Shape) (gamma t : E) (w : List E)
    (P : ℕ × E → ConstraintPart → Prop) :
    ∀ (l : List KeccakVm.Table) (vparts : List (TablePart E)) (p : E),
      (∀ table vpart q, (table, vpart) ∈ l.zip vparts →
        P (shape.heights.getD table.opcode 0, tableNum st shape gamma t w (table, vpart) q) (partOf shape gamma table q)) →
      l.length ≤ vparts.length →
      List.Forall₂ P (tableReads st shape gamma t w (l.zip vparts) p) (partsFrom shape gamma l p)
  | [], _, _, _, _ => by simp [tableReads, partsFrom]
  | _ :: _, [], _, _, hlen => by simp at hlen
  | table :: l, vpart :: vparts, p, h, hlen => by
    simp only [List.zip_cons_cons, tableReads, partsFrom]
    exact .cons (h table vpart p (List.mem_cons_self ..))
      (forall₂_tableReads st shape gamma t w P l vparts _ (fun tb vp q hx ↦ h tb vp q (List.mem_cons_of_mem _ hx))
        (by simp at hlen; omega))

theorem mem_tableReads (st : Stacks) (shape : Shape) (gamma t : E) (w : List E) :
    ∀ (l : List (KeccakVm.Table × TablePart E)) (p : E) (rv : ℕ × E), rv ∈ tableReads st shape gamma t w l p →
      ∃ x ∈ l, rv.1 = shape.heights.getD x.1.opcode 0
  | [], _, _, h => by simp [tableReads] at h
  | x :: l, p, rv, h => by
    simp only [tableReads, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨x, List.mem_cons_self .., rfl⟩
    · obtain ⟨y, hy, hr⟩ := mem_tableReads st shape gamma t w l _ rv h
      exact ⟨y, List.mem_cons_of_mem _ hy, hr⟩

theorem pows_zip (gamma : E) :
    ∀ (l : List KeccakVm.Table) (vparts : List (TablePart E)) (p : E), l.length ≤ vparts.length →
      pows (fun x p ↦ tableNext gamma x.1 p) (l.zip vparts) p = pows (fun x p ↦ tableNext gamma x p) l p
  | [], _, _, _ => rfl
  | _ :: _, [], _, hlen => by simp at hlen
  | table :: l, vpart :: vparts, p, hlen => by
    simp only [List.zip_cons_cons, pows, List.foldl_cons]
    exact pows_zip gamma l vparts _ (by simp at hlen; omega)

/-! ## The constraint relation from the prover's parts -/

/-- **The constraint relation holds at `t`** from the prover's parts of `Q_W` (`constraintParts`): each table's read
is, at its power, the value at `t` of its part's numerator (`numOf`), every part's numerator is exact at every power
(`numOf part = nov q_part · w_(r_part)`, `Rel.Quot`'s form), the public lines' read is the public part's exact
numerator at `t`, and the value sent is `Q_W(t)`, `Q_W`'s coefficients the parts' sums. -/
theorem constraint_holds_parts (st : Stacks) (shape : Shape) (vparts : List (TablePart E)) (publicWords : List E)
    (gamma t : E) (N : ℕ) {n : ℕ} (hn : shape.constraintVars < n) (h1 : 1 ≤ shape.constraintVars)
    (hlen : tables.length ≤ vparts.length)
    (hle : ∀ table ∈ tables, shape.heights.getD table.opcode 0 ≤ shape.constraintVars)
    (numOf : ConstraintPart → E[X]) (quoOf : ConstraintPart → ℕ → E)
    (hread : ∀ table vpart p, (table, vpart) ∈ tables.zip vparts →
      tableNum st shape gamma t (digitsE t n) (table, vpart) p = (numOf (partOf shape gamma table p)).eval t)
    (hexact : ∀ table ∈ tables, ∀ p, numOf (partOf shape gamma table p) =
      nov 0 N (quoOf (partOf shape gamma table p)) * digitPoly (shape.heights.getD table.opcode 0))
    (pub : E[X]) (qp : ℕ → E)
    (hpublic : incs (lineNum st shape.logMemory (digitsE t n) t) (lineNext gamma) (publicLines publicWords)
      ((constraintParts shape gamma).2.headD 0) = pub.eval t)
    (hpub : pub = nov 0 N qp * digitPoly 1)
    (constraintValue : E)
    (hvalue : constraintValue =
      (nov 0 N fun a ↦ ((constraintParts shape gamma).1.map fun part ↦ quoOf part a).sum + qp a).eval t) :
    RelationHolds st (constraintRelationE shape vparts publicWords gamma t (digitsE t n) constraintValue) := by
  rw [constraintParts_eq] at hpublic hvalue
  simp only [List.headD_cons] at hpublic
  rw [← pows_zip gamma tables vparts 1 hlen] at hpublic
  refine constraint_holds_polys st shape vparts publicWords gamma t N hn h1
    ((partsFrom shape gamma tables 1).map fun part ↦ (numOf part, quoOf part)) ?_ ?_ pub qp hpublic hpub
    constraintValue ?_
  · refine forall₂_map_right _ (fun part ↦ (numOf part, quoOf part)) _ _ ?_
    refine forall₂_tableReads st shape gamma t (digitsE t n) _ tables vparts 1 (fun table vpart q hx ↦ ?_) hlen
    exact ⟨hread table vpart q hx, hexact table (List.of_mem_zip hx).1 q⟩
  · intro rv hrv
    obtain ⟨x, hx, hr⟩ := mem_tableReads st shape gamma t (digitsE t n) _ 1 rv hrv
    rw [hr]
    exact hle x.1 (List.of_mem_zip hx).1
  · rw [hvalue]
    simp only [List.map_map, Function.comp_def]

/-- **The public lines' read is the prover's public part's numerator** (`pubNum` with `constraint_parts`' three
public powers) at `t`, when the memory's columns read are their polynomials at `t` and the public words are the
lines' limbs. -/
theorem public_read (st : Stacks) (shape : Shape) (lm : ℕ) (w : List E) (t gamma : E) (publicWords : List E)
    (memory : List (Array K)) (l0 l1 : K × K)
    (hmem : ∀ k < 3, columnAt (st .c1) (.memory k) (w.take lm) = (memPoly lm (memory.getD k #[])).eval t)
    (h0 : publicWords[0]! = ofK l0.1) (h2 : publicWords[2]! = ofK l0.2)
    (h1 : publicWords[1]! = ofK l1.1) (h3 : publicWords[3]! = ofK l1.2) :
    incs (lineNum st lm w t) (lineNext gamma) (publicLines publicWords) ((constraintParts shape gamma).2.headD 0) =
      (pubNum lm memory (constraintParts shape gamma).2 [l0, l1, (0, 0)]).eval t := by
  rw [constraintParts_eq]
  simp only [List.headD_cons]
  exact incs_lineNum st lm w t gamma _ publicWords memory l0 l1 hmem h0 h2 h1 h3

end Pi1.Complete.Core.AtT

end

/-- info: 'Pi1.Complete.Core.AtT.constraintParts_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.AtT.constraintParts_eq

/-- info: 'Pi1.Complete.Core.AtT.tableNum_eq_partNum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.AtT.tableNum_eq_partNum

/-- info: 'Pi1.Complete.Core.AtT.incs_slotNum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.AtT.incs_slotNum

/-- info: 'Pi1.Complete.Core.AtT.incs_lineNum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.AtT.incs_lineNum

/-- info: 'Pi1.Complete.Core.AtT.forall₂_tableReads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.AtT.forall₂_tableReads

/-- info: 'Pi1.Complete.Core.AtT.constraint_holds_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.AtT.constraint_holds_parts

/-- info: 'Pi1.Complete.Core.AtT.public_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.AtT.public_read
