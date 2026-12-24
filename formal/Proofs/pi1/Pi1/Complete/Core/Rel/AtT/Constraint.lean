-- New here: the constraint quotient's relation at `t`, step by step (completeness, the identities at `t`).
module

public import Pi1.Complete.Core.Rel.AtT.Digits

/-!
# The constraint quotient's relation at `t`

The verifier's constraint relation (`constraintRelationE`) is a fold over the tables and the public lines of
`(known, terms, power)`; it holds when `known + Σ terms = Q_W(t) · w_(r_W)(t)` (**`constraint_holds_of`**, in
characteristic two). Each step adds to that value (`accValue`) its part's numerator at `t` times its lift
`vanishingRatio(w, r, r_W)`:

* **`lift_mul`**: the lift times `w_r(t)` is `w_(r_W)(t)` (`w_(j+1) = w_j (w_j + 1)`), so a part's exact quotient
  `N_i = Q_i w_(r_i)` lifted is `Q_i(t) w_(r_W)(t)`;
* **`lineStep_value`**: a public line adds `g (mem_k(t) + low + t (low + high))`;
* **`slotStep_value`**: a `SHA3` lane adds `g (lane(t) + q_flock_j(y) + offset)`;
* **`tableStep_value`**: a table adds `JUMP`'s two constraints `g_1 (b + v_cond w) + g_2 v_cond (b + 1)`, the
  counters' `g (z Π c + 1)` and its lanes, at the sent values and the columns read at `t`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset Polynomial QuotientSecurity

namespace Pi1.Complete.Core.AtT

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Pi1.Sound.Code Pi1.Complete.Core.Values

/-! ## The lift -/

theorem foldl_range'_mul (f : ℕ → E) : ∀ (k r : ℕ) (a : E),
    (List.range' r k).foldl (fun acc j ↦ acc * f j) a = a * ∏ j ∈ range k, f (r + j)
  | 0, _, a => by simp
  | k + 1, r, a => by
    rw [List.range'_succ, List.foldl_cons, foldl_range'_mul f k (r + 1), Finset.prod_range_succ']
    simp only [Nat.add_zero]
    rw [Finset.prod_congr rfl fun j _ ↦ show f (r + 1 + j) = f (r + (j + 1)) by rw [Nat.add_assoc, Nat.add_comm 1 j]]
    ring

theorem iterate_sq_succ (t : E) (j : ℕ) :
    QuotientSecurity.sq^[j + 1] t = QuotientSecurity.sq^[j] t * (QuotientSecurity.sq^[j] t + 1) := by
  rw [Function.iterate_succ_apply']; unfold QuotientSecurity.sq; ring

/-- **The lift**: `vanishingRatio(w, r, m) · w_r(t) = w_m(t)` at the digits of `t`, `r ≤ m < n`. -/
theorem lift_mul (t : E) {n r m : ℕ} (hrm : r ≤ m) (hm : m < n) :
    vanishingRatioE (digitsE t n) r m * QuotientSecurity.sq^[r] t = QuotientSecurity.sq^[m] t := by
  unfold vanishingRatioE
  rw [foldl_range'_mul _ (m - r) r 1, one_mul]
  obtain ⟨k, rfl⟩ : ∃ k, m = r + k := ⟨m - r, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have hd : ∀ j ∈ range k, (digitsE t n)[r + j]! + 1 = QuotientSecurity.sq^[r + j] t + 1 := fun j hj ↦ by
    rw [getElem!_digitsE t (by have := Finset.mem_range.mp hj; omega)]
  rw [Finset.prod_congr rfl hd]
  clear hd hm hrm
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_right_comm, ih, ← Nat.add_assoc, iterate_sq_succ]

/-! ## The relation from its value -/

/-- **The fold's value**: what the sent values give plus the terms' values. -/
def accValue (st : Stacks) (acc : ConstraintAcc) : E := acc.1 + (acc.2.1.toList.map (termValue st)).sum

theorem rearrange {a b c : E} (h : a + b = c) : b = c + a := by
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  linear_combination h + (-a) * h2

/-- **The constraint relation holds** when its fold's value is `Q_W(t) w_(r_W)(t)`. -/
theorem constraint_holds_of (st : Stacks) (shape : Shape) (parts : List (TablePart E)) (publicWords : List E)
    (gamma t : E) (w : List E) (constraintValue : E)
    (hV : accValue st ((([(publicWords[0]!, publicWords[2]!), (publicWords[1]!, publicWords[3]!), ((0 : E), (0 : E))]
        ).zipIdx).foldl (constraintLineStepE shape.logMemory w (vanishingRatioE w 1 shape.constraintVars) gamma t)
        ((tables.zip parts).foldl (constraintTableStepE shape gamma t w) ((0 : E), (#[] : Array (Term E)), (1 : E))))
      = constraintValue * w[shape.constraintVars]!) :
    RelationHolds st (constraintRelationE shape parts publicWords gamma t w constraintValue) := by
  unfold accValue at hV
  exact rearrange hV

/-! ## The steps -/

theorem termValue_col (st : Stacks) (col : Column) (hcol : ∀ j, col ≠ .qflockSlot j) (pt : List E) (c : E) :
    termValue st (term col pt c) = c * columnAt (st col.commitment) col pt := termValue_term st col hcol pt c

/-- **A public line's step**: it adds `g (mem_k(t) + low + t (low + high))`, `g = power · lift`. -/
theorem lineStep_value (st : Stacks) (lm : ℕ) (w : List E) (lift gamma t : E) (acc : ConstraintAcc)
    (line : (E × E) × ℕ) :
    accValue st (constraintLineStepE lm w lift gamma t acc line) = accValue st acc +
      acc.2.2 * lift * (columnAt (st .c1) (.memory line.2) (w.take lm) +
        (line.1.1 + t * (line.1.1 + line.1.2))) := by
  obtain ⟨known, terms, power⟩ := acc
  obtain ⟨⟨low, high⟩, k⟩ := line
  unfold constraintLineStepE accValue
  simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
    List.sum_nil, add_zero]
  rw [termValue_col st (.memory k) (fun _ h ↦ by cases h), show (Column.memory k).commitment = .c1 from rfl]
  ring

/-- **A `SHA3` lane's step**: a lane `name` of slot `j` adds `g (lane(t) + q_flock_j(y) + offset)`,
`g = power · lift`; another column adds nothing. -/
theorem slotStep_value (st : Stacks) (table : KeccakVm.Table) (r : ℕ) (w y : List E) (lift gamma : E)
    (acc : ConstraintAcc) (nc : String × ℕ) :
    accValue st (constraintSlotStepE table r w y lift gamma acc nc) = accValue st acc +
      match keccakSlot nc.1 with
      | none => 0
      | some j => acc.2.2 * lift * (columnAt (st .c1) (.table table.opcode nc.2) (w.take r) +
          slotAt (st .c1) j y + (if keccakSlotOffset nc.1 ≠ 0 then eK (keccakSlotOffset nc.1) else 0)) := by
  obtain ⟨known, terms, power⟩ := acc
  obtain ⟨name, c⟩ := nc
  unfold constraintSlotStepE accValue
  rcases hk : keccakSlot name with _ | j
  · simp [hk]
  · simp only [hk, Array.toList_push, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, add_zero]
    rw [termValue_col st (.table table.opcode c) (fun _ h ↦ by cases h),
      show (Column.table table.opcode c).commitment = .c1 from rfl]
    have hs : termValue st (term (.qflockSlot j) y (power * lift)) = power * lift * slotAt (st .c1) j y := rfl
    rw [hs]
    split_ifs <;> ring

end Pi1.Complete.Core.AtT

end

/-- info: 'Pi1.Complete.Core.AtT.lift_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.AtT.lift_mul

/-- info: 'Pi1.Complete.Core.AtT.constraint_holds_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.AtT.constraint_holds_of

/-- info: 'Pi1.Complete.Core.AtT.lineStep_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.AtT.lineStep_value

/-- info: 'Pi1.Complete.Core.AtT.slotStep_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.AtT.slotStep_value
