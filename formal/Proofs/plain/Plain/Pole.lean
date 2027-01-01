-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Plain.Circuit
public import Plain.Check

/-!
# The pole condition and the permutation, as evaluated checks

Knowledge soundness (`Plain.Soundness.knowledgeSoundness_holds`) takes two facts of a circuit's padded wiring `σ`:
that it permutes the `2^24` cells (`Spec.Plain.PermOn`) and the pole condition (`Plain.PoleCondition`, F1's (P5z) of
`wiringOf σ`). Both are decided by compiled code a runner evaluates (`Plain.Check`, as membership's `wiringCheck`):

* **`permCheck σ`**: `σ` maps every cell `c` into the cells and an inverse table (`inverseOf σ`, any table: it is
  checked) takes `σ c` back to `c`; **`permOn_of_permCheck`**.
* **`poleCheck σ`**: the peeling of `half::peel` (`Spec.Membership.peel`), as a loop on a stack (the cells `0, 1, …`
  in order, a resolved term's edges pushed on top), resolving a term at a cell when it owns one of the cell's two edges
  and the other edge's owner is none, itself or resolved, the predecessor of the cell read from a table
  (`Spec.Membership.predOf σ`) and checked; it holds when every term is resolved. **`poleCondition_of_poleCheck`**:
  every term resolved is peeled (`Membership.F1.Wiring.Peeled`), so (P5z).

The terms by number: row `r`'s gate `r < 2^22`, pin `k` `2^22 + k` (`termOf`, `numOf`); the term owning a cell's out
edge (`ownerNum`: `half::owner`) owns it in F1's sense (`owns_iff`).
-/

open LeanPCS

@[expose] public section

open Finset

namespace Plain

open Spec.Field Spec.Membership Base.Ntt
open Membership.F1 (Wiring Cell Term pinCount)

/-! ## The permutation -/

/-- **`permCheck` decides `PermOn`** (one way: a passing check). -/
theorem permOn_of_permCheck {sigma : Array ℕ} (h : permCheck sigma = true) : Spec.Plain.PermOn sigma := by
  unfold permCheck at h
  rw [List.all_eq_true] at h
  have h' : ∀ c < Spec.Plain.plainCells, sigma.getD c 0 < Spec.Plain.plainCells ∧
      (inverseOf sigma).getD (sigma.getD c 0) 0 = c := fun c hc ↦ by
    have := h c (List.mem_range.mpr hc)
    simpa only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using this
  refine ⟨fun c hc ↦ (h' c hc).1, fun c hc d hd e ↦ ?_⟩
  rw [← (h' c hc).2, ← (h' d hd).2, e]

/-! ## The terms by number -/

/-- A term's number. -/
noncomputable def numOf : Term R' → ℕ
  | .inl r => rowIdx r
  | .inr k => 2 ^ 22 + k

/-- The term of a number (row `u`'s gate below `2^22`, else pin `(u − 2^22) mod 8`). -/
noncomputable def termOf (u : ℕ) : Term R' :=
  if h : u < 2 ^ 22 then .inl (rowE ⟨u, h⟩) else .inr ⟨(u - 2 ^ 22) % 8, Nat.mod_lt _ (by norm_num)⟩

theorem termOf_numOf (t : Term R') : termOf (numOf t) = t := by
  rcases t with r | k
  · unfold numOf termOf
    rw [dite_eq_left (rowIdx_lt r)]
    congr 1
    apply rowE.symm.injective
    rw [Equiv.symm_apply_apply]
    rfl
  · have hk : ¬ (2 ^ 22 + (k : ℕ) < 2 ^ 22) := by omega
    have hk8 := k.isLt
    unfold pinCount at hk8
    dsimp only [numOf, termOf]
    rw [dite_eq_right hk]
    exact congrArg Sum.inr (Fin.ext (by show (2 ^ 22 + (k : ℕ) - 2 ^ 22) % 8 = k; omega))

theorem numOf_lt (t : Term R') : numOf t < termCount := by
  unfold termCount Spec.Plain.plainLogRows
  rcases t with r | k
  · have := rowIdx_lt r
    dsimp only [numOf]
    omega
  · have := k.isLt
    unfold pinCount at this
    dsimp only [numOf]
    omega

/-- The owner of a row's `X` or `C` cell is its gate. -/
theorem ownerNum_gate {r j : ℕ} (hj : j = 0 ∨ j = 2) : ownerNum (4 * r + j) = some r := by
  unfold ownerNum
  rw [ite_eq_left (by omega)]
  congr 1
  omega

/-- The owner of a row's `V` cell below `8` is its pin. -/
theorem ownerNum_pin {k : ℕ} (hk : k < 8) : ownerNum (4 * k + 3) = some (2 ^ 22 + k) := by
  unfold ownerNum Spec.Plain.plainLogRows
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1
  omega

/-- What an owner says of its cell. -/
theorem ownerNum_some {d u : ℕ} (h : ownerNum d = some u) :
    ((d % 4 = 0 ∨ d % 4 = 2) ∧ u = d / 4) ∨ (d % 4 = 3 ∧ d / 4 < 8 ∧ u = 2 ^ 22 + d / 4) := by
  unfold ownerNum at h
  split_ifs at h with h1 h2
  · simp only [Option.some.injEq] at h
    exact Or.inl ⟨h1, h.symm⟩
  · simp only [Option.some.injEq] at h
    exact Or.inr ⟨h2.1, h2.2, h.symm⟩

variable (sigma : Array ℕ) (hσ : Spec.Plain.PermOn sigma)

/-- **The owner of a cell's out edge, by number**: term `t` owns cell `y` (F1's `Owns`, on `wiringOf σ`) iff
`ownerNum` of its number is `t`'s. -/
theorem owns_iff (t : Term R') (y : Cell R') :
    (wiringOf sigma hσ).Owns t y ↔ ownerNum (idx y) = some (numOf t) := by
  have e := idx_eq y
  have hy := y.2.isLt
  have hr := rowIdx_lt y.1
  rcases t with r | k
  · have hr' := rowIdx_lt r
    show (y = (r, 0) ∨ y = (r, 2)) ↔ ownerNum (idx y) = some (rowIdx r)
    constructor
    · rintro (rfl | rfl)
      · rw [idx_eq]; exact ownerNum_gate (Or.inl rfl)
      · rw [idx_eq]; exact ownerNum_gate (Or.inr rfl)
    · intro h
      rcases ownerNum_some h with ⟨h1, h2⟩ | ⟨-, -, h2⟩
      · have hrow : rowIdx y.1 = rowIdx r := by omega
        have h1' : y.1 = r := rowE.symm.injective (Fin.ext hrow)
        rcases h1 with h1 | h1
        · left
          exact Prod.ext h1' (Fin.ext (by show (y.2 : ℕ) = 0; omega))
        · right
          exact Prod.ext h1' (Fin.ext (by show (y.2 : ℕ) = 2; omega))
      · omega
  · have hk := k.isLt
    unfold pinCount at hk
    have hp : rowIdx (pinsOf k) = k := rowIdx_rowE _
    show y = ((pinsOf k : R'), 3) ↔ ownerNum (idx y) = some (2 ^ 22 + (k : ℕ))
    constructor
    · rintro rfl
      rw [idx_eq, hp]
      exact ownerNum_pin hk
    · intro h
      rcases ownerNum_some h with ⟨-, h2⟩ | ⟨h1, -, h2⟩
      · omega
      · have hrow : rowIdx y.1 = rowIdx (pinsOf k) := by rw [hp]; omega
        have h1' : y.1 = pinsOf k := rowE.symm.injective (Fin.ext hrow)
        exact Prod.ext h1' (Fin.ext (by show (y.2 : ℕ) = 3; omega))

/-! ## Soundness -/

/-- A term owning a cell's out edge has a term's number. -/
theorem numOf_termOf_of_owner {d t : ℕ} (hd : d < Spec.Plain.plainCells) (h : ownerNum d = some t) :
    numOf (termOf t) = t := by
  rw [plainCells_eq] at hd
  unfold ownerNum Spec.Plain.plainLogRows at h
  split_ifs at h with h1 h2
  · simp only [Option.some.injEq] at h
    subst h
    unfold termOf
    rw [dite_eq_left (by omega)]
    exact rowIdx_rowE _
  · simp only [Option.some.injEq] at h
    subst h
    unfold termOf
    rw [dite_eq_right (by omega)]
    show 2 ^ 22 + ((2 ^ 22 + d / 4 - 2 ^ 22) % 8) = _
    omega

/-- Every resolved term is peeled. -/
def Inv (done : Array Bool) : Prop := ∀ u, done.getD u false = true → (wiringOf sigma hσ).Peeled (termOf u)

/-- An owner's verdict in `stepOk`: none, `t`, or done. -/
theorem ok_of {done : Array Bool} {t u : ℕ} {o : Option ℕ} (ho : o = some u) (h : okOwner done t o = true) :
    u = t ∨ done.getD u false = true := by
  subst ho
  simpa only [okOwner, Bool.or_eq_true, beq_iff_eq] using h

/-- **A sound step peels its term.** -/
theorem peeled_of_step {done : Array Bool} (hinv : Inv sigma hσ done) {t c p : ℕ}
    (hc : c < Spec.Plain.plainCells)
    (hp : p < Spec.Plain.plainCells) (hpc : sigma.getD p 0 = c) (hs : stepOk done t c p = true) :
    (wiringOf sigma hσ).Peeled (termOf t) := by
  have hc' := hc
  have hp' := hp
  rw [plainCells_eq] at hc' hp'
  obtain ⟨x, rfl⟩ := exists_idx (show c < 4 * 2 ^ 22 by omega)
  obtain ⟨q, rfl⟩ := exists_idx (show p < 4 * 2 ^ 22 by omega)
  have hq : (wiringOf sigma hσ).σ.symm x = q := by
    rw [Equiv.symm_apply_eq]
    exact idx_injective (by rw [idx_wiringOf, hpc])
  unfold stepOk at hs
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hs
  obtain ⟨⟨hown, hokc⟩, hokp⟩ := hs
  have hnum : numOf (termOf t) = t := by
    rcases hown with h | h
    · exact numOf_termOf_of_owner hc h
    · exact numOf_termOf_of_owner hp h
  refine .step (termOf t) x ?_ fun t' ht' hne ↦ ?_
  · unfold Wiring.PoleAt
    rw [hq, owns_iff, owns_iff, hnum]
    exact hown.symm
  · unfold Wiring.PoleAt at ht'
    rw [hq, owns_iff, owns_iff] at ht'
    have hu : numOf t' = t ∨ done.getD (numOf t') false = true := by
      rcases ht' with h | h
      · exact ok_of h hokp
      · exact ok_of h hokc
    rcases hu with hu | hu
    · exact absurd (by rw [← termOf_numOf t', hu]) hne
    · rw [← termOf_numOf t']
      exact hinv _ hu

/-- A resolved step keeps the invariant. -/
theorem inv_set {done : Array Bool} (hinv : Inv sigma hσ done) {t : ℕ}
    (ht : (wiringOf sigma hσ).Peeled (termOf t)) :
    Inv sigma hσ (done.set! t true) := by
  intro u hu
  by_cases e : u = t
  · rw [e]; exact ht
  · refine hinv u ?_
    simpa [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, Ne.symm e]
      using hu

/-- **The term resolved at a cell is peeled.** -/
theorem peeled_of_stepAt (pred : Array ℕ) {done : Array Bool} (hinv : Inv sigma hσ done) {c t : ℕ}
    (h : stepAt sigma pred done c = some t) : (wiringOf sigma hσ).Peeled (termOf t) := by
  unfold stepAt at h
  dsimp only at h
  split_ifs at h with hc hp
  · split at h
    · split_ifs at h with hs
      simp only [Option.some.injEq] at h
      subst h
      exact peeled_of_step sigma hσ hinv hc hp.1 hp.2 hs
    · cases h

/-- **The peeling keeps the invariant.** -/
theorem inv_peelLoop (pred : Array ℕ) :
    ∀ (fuel i : ℕ) (stack : List ℕ) (done : Array Bool), Inv sigma hσ done →
      Inv sigma hσ (peelLoop sigma pred fuel i stack done)
  | 0, _, _, _, h => h
  | fuel + 1, i, c :: rest, done, h => by
    unfold peelLoop
    split
    · rename_i t ht
      exact inv_peelLoop pred fuel _ _ _ (inv_set sigma hσ h (peeled_of_stepAt sigma hσ pred h ht))
    · exact inv_peelLoop pred fuel _ _ _ h
  | fuel + 1, i, [], done, h => by
    unfold peelLoop
    split
    · rename_i t ht
      exact inv_peelLoop pred fuel _ _ _ (inv_set sigma hσ h (peeled_of_stepAt sigma hσ pred h ht))
    · exact inv_peelLoop pred fuel _ _ _ h

/-- **The pole condition from its check**: a padded wiring permuting the cells whose `poleCheck` passes meets (P5z). -/
theorem poleCondition_of_poleCheck (h : poleCheck sigma = true) : PoleCondition sigma hσ := by
  unfold poleCheck at h
  rw [List.all_eq_true] at h
  have hinv := inv_peelLoop sigma hσ (predOf sigma) (Spec.Plain.plainCells + 4 * termCount + 1) 0 []
    (Array.replicate termCount false) fun u hu ↦ by
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at hu
      split_ifs at hu <;> simp at hu
  intro t
  rw [← termOf_numOf t]
  exact hinv _ (h _ (List.mem_range.mpr (numOf_lt t)))

end Plain

end
