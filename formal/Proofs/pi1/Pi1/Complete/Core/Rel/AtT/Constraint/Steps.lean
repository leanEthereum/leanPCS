-- New here: the constraint relation's fold at `t`, step by step, by the value each step adds (completeness).
module

public import Pi1.Complete.Core.Rel.AtT.Constraint

/-!
# The constraint relation's fold, by its steps' values

The verifier's constraint relation (`constraintRelationE`) folds `(known, terms, power)` over the tables and the public
lines. Each step adds to the fold's value (`accValue`) its lift times what it reads (`tableNum`, `lineNum`), and moves
the power of `γ` (`tableNext`, `lineNext`):

* **`slotsStep_value`**: `SHA3`'s lanes, one copy a lane;
* **`tableStep_value`**: a table: `JUMP`'s two constraints, the counters times their inverse plus one, the lanes;
* **`foldl_accValue`**: a fold of such steps adds the sum of its increments (`incs`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Core.AtT

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Pi1.Sound.Code Pi1.Complete.Core.Values

/-! ## A fold by its increments -/

/-- **The increments** of a fold whose step on `x` at power `p` adds `inc x p` and moves the power to `next x p`. -/
def incs {α : Type} (inc next : α → E → E) : List α → E → E
  | [], _ => 0
  | x :: l, p => inc x p + incs inc next l (next x p)

/-- The power after the steps. -/
def pows {α : Type} (next : α → E → E) (l : List α) (p : E) : E := l.foldl (fun p x ↦ next x p) p

theorem incs_mul {α : Type} (c : E) (inc next : α → E → E) :
    ∀ (l : List α) (p : E), incs (fun x p ↦ c * inc x p) next l p = c * incs inc next l p
  | [], _ => by simp [incs]
  | x :: l, p => by simp only [incs]; rw [incs_mul c inc next l]; ring

/-- **A fold of steps** adds its increments and moves the power along. -/
theorem foldl_accValue {α : Type} (st : Stacks) (f : ConstraintAcc → α → ConstraintAcc) (inc next : α → E → E)
    (hv : ∀ acc x, accValue st (f acc x) = accValue st acc + inc x acc.2.2)
    (hp : ∀ acc x, (f acc x).2.2 = next x acc.2.2) :
    ∀ (l : List α) (acc : ConstraintAcc),
      accValue st (l.foldl f acc) = accValue st acc + incs inc next l acc.2.2 ∧
        (l.foldl f acc).2.2 = pows next l acc.2.2
  | [], acc => by simp [incs, pows]
  | x :: l, acc => by
    obtain ⟨h1, h2⟩ := foldl_accValue st f inc next hv hp l (f acc x)
    refine ⟨?_, ?_⟩
    · rw [List.foldl_cons, h1, hv, hp]; simp only [incs]; ring
    · rw [List.foldl_cons, h2, hp]; rfl

/-! ## `SHA3`'s lanes -/

/-- **What a lane's step reads**, over its lift: `p (lane(t) + q_flock_j(y) + offset)` for a lane of slot `j`. -/
def slotNum (st : Stacks) (table : KeccakVm.Table) (r : ℕ) (w y : List E) (nc : String × ℕ) (p : E) : E :=
  match keccakSlot nc.1 with
  | none => 0
  | some j => p * (columnAt (st .c1) (.table table.opcode nc.2) (w.take r) + slotAt (st .c1) j y +
      (if keccakSlotOffset nc.1 ≠ 0 then eK (keccakSlotOffset nc.1) else 0))

/-- The power after a lane's step. -/
def slotNext (gamma : E) (nc : String × ℕ) (p : E) : E :=
  match keccakSlot nc.1 with
  | none => p
  | some _ => p * gamma

theorem slotStep_power (table : KeccakVm.Table) (r : ℕ) (w y : List E) (lift gamma : E) (acc : ConstraintAcc)
    (nc : String × ℕ) : (constraintSlotStepE table r w y lift gamma acc nc).2.2 = slotNext gamma nc acc.2.2 := by
  obtain ⟨known, terms, power⟩ := acc
  obtain ⟨name, c⟩ := nc
  unfold constraintSlotStepE slotNext
  cases hk : keccakSlot name <;> simp [hk]

/-- **`SHA3`'s lanes**: their steps add the lift times their reads. -/
theorem slotsStep_value (st : Stacks) (table : KeccakVm.Table) (r : ℕ) (w y : List E) (lift gamma : E)
    (l : List (String × ℕ)) (acc : ConstraintAcc) :
    accValue st (l.foldl (constraintSlotStepE table r w y lift gamma) acc) =
        accValue st acc + lift * incs (slotNum st table r w y) (slotNext gamma) l acc.2.2 ∧
      (l.foldl (constraintSlotStepE table r w y lift gamma) acc).2.2 = pows (slotNext gamma) l acc.2.2 := by
  rw [← incs_mul]
  refine foldl_accValue st _ _ _ (fun acc nc ↦ ?_) (fun acc nc ↦ slotStep_power table r w y lift gamma acc nc) l acc
  rw [slotStep_value]
  unfold slotNum
  rcases keccakSlot nc.1 with _ | j
  · simp
  · simp only; ring

/-! ## A table -/

/-- **What a table's step reads**, over its lift, from the power `p`: `JUMP`'s `p (b + v_cond w(t)) + p γ v_cond (b + 1)`,
the counters' `p' (Π c · z(t) + 1)` (`z` the inverse column), then `SHA3`'s lanes. -/
def tableNum (st : Stacks) (shape : Shape) (gamma t : E) (w : List E) (x : KeccakVm.Table × TablePart E) (p : E) :
    E :=
  let table := x.1
  let part := x.2
  let r := shape.heights.getD table.opcode 0
  let sentOf := fun name ↦ (part.sent.getD (colIndex table.columns name) none).getD default
  let (jumpValue, p1) := if table.opcode = opJump then
      let (cond, flag) := (sentOf "v_cond", sentOf "b")
      (p * (flag + cond * columnAt (st .c1) (.table table.opcode (colIndex table.columns "w")) (w.take r)) +
        p * gamma * (cond * (flag + 1)), p * gamma * gamma)
    else (0, p)
  let counters := table.countColumns.foldl (fun acc c ↦ acc * (part.sent.getD c none).getD default) 1
  let counterValue := p1 * (counters * columnAt (st .c1) (.inverse table.opcode) (w.take r) + 1)
  let lanes := if table.opcode = opSha3 then
      incs (slotNum st table r w (coordinatesAtE t (coordinateFunctionals r))) (slotNext gamma) table.columns.zipIdx
        (p1 * gamma)
    else 0
  jumpValue + counterValue + lanes

/-- The power after a table's step. -/
def tableNext (gamma : E) (table : KeccakVm.Table) (p : E) : E :=
  let p1 := if table.opcode = opJump then p * gamma * gamma else p
  if table.opcode = opSha3 then pows (slotNext gamma) table.columns.zipIdx (p1 * gamma) else p1 * gamma

theorem termValue_table (st : Stacks) (op c : ℕ) (pt : List E) (k : E) :
    termValue st (term (.table op c) pt k) = k * columnAt (st .c1) (.table op c) pt :=
  Pi1.Complete.Core.Values.termValue_term st (.table op c) (fun _ h ↦ by cases h) pt k

theorem termValue_inverse (st : Stacks) (op : ℕ) (pt : List E) (k : E) :
    termValue st (term (.inverse op) pt k) = k * columnAt (st .c1) (.inverse op) pt :=
  Pi1.Complete.Core.Values.termValue_term st (.inverse op) (fun _ h ↦ by cases h) pt k

theorem accValue_push (st : Stacks) (known : E) (terms : Array (Term E)) (x : Term E) (p : E) :
    accValue st (known, terms.push x, p) = accValue st (known, terms, p) + termValue st x := by
  unfold accValue
  simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
    List.sum_nil, add_zero]
  ring

theorem accValue_add (st : Stacks) (known a : E) (terms : Array (Term E)) (p : E) :
    accValue st (known + a, terms, p) = accValue st (known, terms, p) + a := by
  unfold accValue; ring

theorem accValue_power (st : Stacks) (known : E) (terms : Array (Term E)) (p q : E) :
    accValue st (known, terms, p) = accValue st (known, terms, q) := rfl

/-- **A table's step**: it adds its lift `vanishingRatio(w, r, r_W)` times its reads, and moves the power. -/
theorem tableStep_value (st : Stacks) (shape : Shape) (gamma t : E) (w : List E) (acc : ConstraintAcc)
    (x : KeccakVm.Table × TablePart E) :
    accValue st (constraintTableStepE shape gamma t w acc x) = accValue st acc +
        vanishingRatioE w (shape.heights.getD x.1.opcode 0) shape.constraintVars *
          tableNum st shape gamma t w x acc.2.2 ∧
      (constraintTableStepE shape gamma t w acc x).2.2 = tableNext gamma x.1 acc.2.2 := by
  obtain ⟨known, terms, power⟩ := acc
  obtain ⟨table, part⟩ := x
  have hjs : opJump ≠ opSha3 := by decide
  have hsj : opSha3 ≠ opJump := by decide
  unfold constraintTableStepE tableNum tableNext
  by_cases hj : table.opcode = opJump
  · simp only [hj, hjs, ↓reduceIte, accValue_push, accValue_add, termValue_table, termValue_inverse, and_true]
    rw [accValue_power st known terms _ power]
    ring
  · by_cases hs : table.opcode = opSha3
    · simp only [hj, hs, hsj, ↓reduceIte]
      rw [(slotsStep_value st table _ w _ _ gamma _ _).1, (slotsStep_value st table _ w _ _ gamma _ _).2]
      refine ⟨?_, rfl⟩
      simp only [accValue_push, accValue_add, termValue_inverse]
      rw [accValue_power st known terms _ power]
      ring
    · simp only [hj, hs, ↓reduceIte, accValue_push, accValue_add, termValue_inverse, and_true]
      rw [accValue_power st known terms _ power]
      ring

/-! ## The public lines -/

/-- **What a public line's step reads**, over its lift: `p (mem_k(t) + low + t (low + high))`. -/
def lineNum (st : Stacks) (lm : ℕ) (w : List E) (t : E) (line : (E × E) × ℕ) (p : E) : E :=
  p * (columnAt (st .c1) (.memory line.2) (w.take lm) + (line.1.1 + t * (line.1.1 + line.1.2)))

/-- The power after a public line's step. -/
def lineNext (gamma : E) (_ : (E × E) × ℕ) (p : E) : E := p * gamma

/-- **The public lines**: their steps add the lift times their reads. -/
theorem linesStep_value (st : Stacks) (lm : ℕ) (w : List E) (lift gamma t : E) (l : List ((E × E) × ℕ))
    (acc : ConstraintAcc) :
    accValue st (l.foldl (constraintLineStepE lm w lift gamma t) acc) =
      accValue st acc + lift * incs (lineNum st lm w t) (lineNext gamma) l acc.2.2 := by
  rw [← incs_mul]
  refine (foldl_accValue st _ _ (lineNext gamma) (fun acc line ↦ ?_) (fun acc line ↦ ?_) l acc).1
  · rw [lineStep_value]; unfold lineNum; ring
  · obtain ⟨known, terms, power⟩ := acc
    rfl

/-! ## The tables -/

/-- **The tables' steps**: the fold adds each table's lift times its reads. -/
theorem tablesStep_value (st : Stacks) (shape : Shape) (gamma t : E) (w : List E)
    (l : List (KeccakVm.Table × TablePart E)) (acc : ConstraintAcc) :
    accValue st (l.foldl (constraintTableStepE shape gamma t w) acc) = accValue st acc +
        incs (fun x p ↦ vanishingRatioE w (shape.heights.getD x.1.opcode 0) shape.constraintVars *
          tableNum st shape gamma t w x p) (fun x p ↦ tableNext gamma x.1 p) l acc.2.2 ∧
      (l.foldl (constraintTableStepE shape gamma t w) acc).2.2 = pows (fun x p ↦ tableNext gamma x.1 p) l acc.2.2 :=
  foldl_accValue st _ _ _ (fun acc x ↦ (tableStep_value st shape gamma t w acc x).1)
    (fun acc x ↦ (tableStep_value st shape gamma t w acc x).2) l acc

end Pi1.Complete.Core.AtT

end

/-- info: 'Pi1.Complete.Core.AtT.tableStep_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.AtT.tableStep_value

/-- info: 'Pi1.Complete.Core.AtT.tablesStep_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.AtT.tablesStep_value

/-- info: 'Pi1.Complete.Core.AtT.linesStep_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.AtT.linesStep_value
