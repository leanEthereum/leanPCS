module

public import Pi1.Proof.Stack
public import Pi1.Proof.Sound
public import Pi1.Proof.Identities
public import Pi1.Proof.Parts.Tail

/-!
# π1's tail is sound

`Won` says that the claim after the challenges so far is true. In the bus rounds it is the χ claim, the bus claim and
the bytecode term. After `ρ` it is the joint sum's claim (`JointSum.RowWon` in the rows, then the slot rounds), whose
`extra` part is the combined form's weights on the three stacks (`linSum`). A false start makes `Won` false, each
challenge makes it true at `bound` values at most, and an accepting transcript ends with it true. So **`tailSound`**
follows from `prob_won_le`.
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1.Keccak Pi1.Statement Finset Polynomial LeanPcs.Field
open Pi1.Rounds
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open scoped ENNReal

namespace Tail

variable (t : Tail) (ch : List E) (msg : ℕ → List E)

/-! ## The verifier's targets -/

/-- The challenges at the indices `idx k` for `k < i`. -/
def chal (idx : ℕ → ℕ) (i : ℕ) : List E := (List.range i).map fun k ↦ ch.getD (idx k) 0

/-- The χ claim's target after `n` folds. -/
def nuTarget (n : ℕ) : E :=
  (List.range n).foldl (fun nu k ↦ nu + psi ((msg (2 * k)).getD 2 0) (folds.getD k 0) +
    ch.getD (2 * k + 1) 0 * (msg (2 * k)).getD 2 0) (roundConstants t.packs t.u t.v)

/-- The bus claim's target after `n` bus rounds. -/
def busTarget (n : ℕ) : E :=
  (List.range n).foldl (fun delta k ↦ round delta (msg (2 * k)) 2 (ch.getD (2 * k) 0)) 0

/-- The combined form at the bus point, the sent `a` and `ρ`. -/
def formAt : E × (ℕ → ℕ → E) := t.form (chal ch (2 * ·) 6) (msg 12) (ch.getD 12 0)

/-- The target after `ρ`, before the rows. -/
def startTarget : E :=
  nuTarget t ch msg 6 + ch.getD 12 0 * (msg 12).getD 0 0 + ch.getD 12 0 ^ 2 * (msg 12).getD 1 0 +
    ch.getD 12 0 ^ 3 * busTarget ch msg 6 + ch.getD 12 0 ^ 4 * t.bytecodeValue + (formAt t ch msg).1

/-- The bus pairs' sum `Σ_s X_s Y_s` over seven variables. -/
def busSum : ProdSum := ⟨7, 1, fun _ ↦ 1, fun _ ↦ t.X, fun _ ↦ t.Y⟩

/-- The combined form's weights against the three stacks, over the joint sumcheck's variables. -/
def linSum (form : E × (ℕ → ℕ → E)) : ProdSum :=
  ⟨t.packs.rowVars + t.slots, 3, fun _ ↦ 1, fun g x ↦ if x < 2 ^ t.vars g then form.2 g x else 0, t.stack⟩

/-- **The joint sum of π1** at the challenges: the χ terms on `C1` and the combined form's weights on the stacks. -/
def joint : JointSum :=
  ⟨t.packs, t.packs.rowVars + t.slots, t.trace, t.u, t.v, chal ch (2 * · + 1) 6, linSum t (formAt t ch msg)⟩

/-- The verifier's target and slot weights after the rows. -/
def rowsEnd : E × List E :=
  (joint t ch msg).rowState (ch.drop 5) (fun c ↦ msg (5 + c)) (startTarget t ch msg) t.packs.rowVars

/-- The target after the rows and `j` slot rounds. -/
def slotTarget (j : ℕ) : E :=
  (List.range j).foldl (fun target k ↦ round target (msg (t.slotAt k)) 2 (ch.getD (t.slotAt k) 0))
    (rowsEnd t ch msg).1

theorem verify_eq (values : ℕ → E) : t.verify msg ch values =
    (slotTarget t ch msg t.slots + ∑ g ∈ range 3, ((if g = 0 then sum (2 ^ t.slots) fun σ ↦
        (rowsEnd t ch msg).2.getD σ 0 * eqAt ((t.point ch).drop t.packs.rowVars) σ else 0) +
      rowValue (fun i ↦ if i < 2 ^ t.vars g then (formAt t ch msg).2 g i else 0) (t.point ch)) *
        (values g * ∏ l ∈ Ico (t.vars g) (t.point ch).length, (1 + (t.point ch).getD l 0)) == 0) := rfl

theorem nuTarget_succ (n : ℕ) : nuTarget t ch msg (n + 1) =
    foldClaim (folds.getD n 0) (nuTarget t ch msg n) ((msg (2 * n)).getD 2 0) (ch.getD (2 * n + 1) 0) := by
  simp only [nuTarget, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, foldClaim]

theorem busTarget_succ (n : ℕ) :
    busTarget ch msg (n + 1) = round (busTarget ch msg n) (msg (2 * n)) 2 (ch.getD (2 * n) 0) := by
  simp only [busTarget, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem slotTarget_succ (j : ℕ) : slotTarget t ch msg (j + 1) =
    round (slotTarget t ch msg j) (msg (t.slotAt j)) 2 (ch.getD (t.slotAt j) 0) := by
  simp only [slotTarget, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem chal_length (idx : ℕ → ℕ) (i : ℕ) : (chal ch idx i).length = i := by simp [chal]

theorem chal_zero (idx : ℕ → ℕ) : chal ch idx 0 = [] := rfl

theorem getD_drop (l : List E) (i : ℕ) : (l.drop 5).getD i 0 = l.getD (5 + i) 0 := by
  simp [List.getD_eq_getElem?_getD]

theorem point_eq : t.point ch = rowPoint t.packs (ch.drop 5) t.packs.rowVars ++ chal ch t.slotAt t.slots := by
  simp only [Tail.point, rowPoint, getD_drop, chal]

theorem joint_fits (hv : t.Valid) : (joint t ch msg).Fits :=
  ⟨hv.packs, by simp only [joint]; have := hv.slots; omega, rfl⟩

theorem joint_packs : (joint t ch msg).packs = t.packs := rfl

/-- A fold of a pair table at the bus point is the pair's extension. -/
theorem foldAll_pair (f : ℕ → E) (rb : List E) (hrb : rb.length = 6) (j : ℕ) :
    foldAll f rb j = Tail.pairValue f rb j := by
  rw [foldAll_eq_sum, Tail.pairValue, rowValue]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [cubeEq_eq_eqAt, hrb, Nat.add_comm, Nat.mul_comm]

theorem busSum_nil : (busSum t).T [] = ∑ s ∈ range (2 ^ 7), t.X s * t.Y s := by
  simp [ProdSum.T, busSum, foldAll]

theorem busSum_six (rb : List E) (hrb : rb.length = 6) : (busSum t).T rb =
    Tail.pairValue t.X rb 0 * Tail.pairValue t.Y rb 0 + Tail.pairValue t.X rb 1 * Tail.pairValue t.Y rb 1 := by
  simp [ProdSum.T, busSum, hrb, foldAll_pair _ _ hrb, sum_range_succ]

theorem linSum_nil (hv : t.Valid) (form : E × (ℕ → ℕ → E)) :
    (linSum t form).T [] = ∑ g ∈ range 3, ∑ x ∈ range (2 ^ t.vars g), form.2 g x * t.stack g x := by
  simp only [ProdSum.T, linSum, foldAll, List.foldl_nil, List.length_nil, Nat.sub_zero, one_mul]
  refine sum_congr rfl fun g hg ↦ ?_
  rw [← sum_subset (range_subset_range.mpr (Nat.pow_le_pow_right two_pos (hv.vars g (mem_range.mp hg))))
    fun x _ hx ↦ by rw [ite_eq_right (by simpa using hx), zero_mul]]
  exact sum_congr rfl fun x hx ↦ by rw [ite_eq_left (mem_range.mp hx)]

theorem linSum_full (form : E × (ℕ → ℕ → E)) (r : List E) (hr : r.length = t.packs.rowVars + t.slots) :
    (linSum t form).T r = ∑ g ∈ range 3,
      rowValue (fun x ↦ if x < 2 ^ t.vars g then form.2 g x else 0) r * rowValue (t.stack g) r := by
  rw [ProdSum.T_full _ r hr]
  simp [linSum, foldAll_zero]

/-- A stack's value at its own variables times `Π_(l ≥ vars g) (1 + r_l)` is its value at the full point. -/
theorem stack_extend {g : ℕ} (r : List E) (hg : t.vars g ≤ r.length) :
    rowValue (t.stack g) (r.take (t.vars g)) * ∏ l ∈ Ico (t.vars g) r.length, (1 + r.getD l 0) =
      rowValue (t.stack g) r := by
  rw [← rowValue_extend _ _ _ hg]
  congr 1
  funext x
  unfold Tail.stack
  split_ifs <;> rfl

theorem traceValue_trace (r : List E) : traceValue t.trace r = rowValue (t.stack 0) r :=
  sum_congr rfl fun x _ ↦ by unfold Tail.trace Tail.stack; split_ifs <;> simp

/-! ## Prefixes -/

variable (prover : List E → List E) {ch} {y : E}

theorem getD_snoc {i : ℕ} (h : ch.length = i) : (ch ++ [y]).getD i 0 = y := by
  rw [← h, getD_append_self]

theorem chal_append {idx : ℕ → ℕ} {i : ℕ} (h : ∀ k < i, idx k < ch.length) :
    chal (ch ++ [y]) idx i = chal ch idx i :=
  List.map_congr_left fun k hk ↦ getD_append_lt (h k (List.mem_range.mp hk))

theorem chal_snoc {idx : ℕ → ℕ} {i : ℕ} (h : ∀ k < i, idx k < ch.length) (hi : idx i = ch.length) :
    chal (ch ++ [y]) idx (i + 1) = chal ch idx i ++ [y] := by
  have h' := chal_append (y := y) h
  simp only [chal, List.range_succ, List.map_append, List.map_cons, List.map_nil] at h' ⊢
  rw [h', getD_snoc hi.symm]

theorem nuTarget_append {n : ℕ} (hn : 2 * n ≤ ch.length) :
    nuTarget t (ch ++ [y]) (msgs (ch ++ [y]) prover) n = nuTarget t ch (msgs ch prover) n := by
  unfold nuTarget
  refine List.foldl_ext _ _ _ fun _ k hk ↦ ?_
  have := List.mem_range.mp hk
  rw [getD_append_lt (by omega), msgs_append prover (by omega)]

theorem busTarget_append {n : ℕ} (hn : 2 * n ≤ ch.length + 1) :
    busTarget (ch ++ [y]) (msgs (ch ++ [y]) prover) n = busTarget ch (msgs ch prover) n := by
  unfold busTarget
  refine List.foldl_ext _ _ _ fun _ k hk ↦ ?_
  have := List.mem_range.mp hk
  rw [getD_append_lt (by omega), msgs_append prover (by omega)]

theorem formAt_append (h : 13 ≤ ch.length) :
    formAt t (ch ++ [y]) (msgs (ch ++ [y]) prover) = formAt t ch (msgs ch prover) := by
  rw [formAt, formAt, chal_append fun k hk ↦ by omega, msgs_append prover (by omega), getD_append_lt (by omega)]

theorem startTarget_append (h : 13 ≤ ch.length) :
    startTarget t (ch ++ [y]) (msgs (ch ++ [y]) prover) = startTarget t ch (msgs ch prover) := by
  rw [startTarget, startTarget, nuTarget_append t prover (by omega), busTarget_append prover (by omega),
    formAt_append t prover (by omega), getD_append_lt (by omega), msgs_append prover (by omega)]

theorem joint_append (h : 13 ≤ ch.length) :
    joint t (ch ++ [y]) (msgs (ch ++ [y]) prover) = joint t ch (msgs ch prover) := by
  rw [joint, joint, chal_append fun k hk ↦ by omega, formAt_append t prover h]

theorem drop_append (h : 5 ≤ ch.length) : (ch ++ [y]).drop 5 = ch.drop 5 ++ [y] :=
  List.drop_append_of_le_length h

variable (hv : t.Valid)
include hv

theorem rowsEnd_append (h : 5 + t.packs.rowAt t.packs.rowVars ≤ ch.length) :
    rowsEnd t (ch ++ [y]) (msgs (ch ++ [y]) prover) = rowsEnd t ch (msgs ch prover) := by
  have h13 : 13 ≤ ch.length := by
    have := rowAt_le hv.packs (Nat.zero_le t.packs.rowVars); rw [rowAt_zero] at this; omega
  unfold rowsEnd
  rw [joint_append t prover h13, startTarget_append t prover h13]
  exact (joint t ch (msgs ch prover)).rowState_congr _ _ _ (joint_fits t ch _ hv) _ le_rfl
    (fun c (hc : c < t.packs.rowAt t.packs.rowVars) ↦ by
      rw [getD_drop, getD_drop, getD_append_lt (by omega)])
    (fun c (hc : c < t.packs.rowAt t.packs.rowVars) ↦ msgs_append prover (by omega))

theorem slotTarget_append {j : ℕ} (h : t.slotAt j ≤ ch.length) :
    slotTarget t (ch ++ [y]) (msgs (ch ++ [y]) prover) j = slotTarget t ch (msgs ch prover) j := by
  have hrow := rowAt_rowVars hv.packs
  unfold slotTarget
  rw [rowsEnd_append t prover hv (by unfold Tail.slotAt at h; omega)]
  refine List.foldl_ext _ _ _ fun _ k hk ↦ ?_
  have : t.slotAt k < t.slotAt j := by simp only [List.mem_range] at hk; unfold Tail.slotAt; omega
  rw [getD_append_lt (by omega), msgs_append prover (by omega)]

theorem rowPoint_drop_append (h : 5 + t.packs.rowAt t.packs.rowVars ≤ ch.length) :
    rowPoint t.packs ((ch ++ [y]).drop 5) t.packs.rowVars = rowPoint t.packs (ch.drop 5) t.packs.rowVars := by
  rw [drop_append (by omega)]
  exact List.map_congr_left fun k hk ↦ getD_append_lt (by
    have := rowAt_lt hv.packs (show k < t.packs.rowVars by simpa using hk)
    simp only [List.length_drop]
    omega)

omit hv

/-! ## The claim after each challenge -/

variable (ch)

/-- The χ claim after `m` folds, the bus claim after `n` bus rounds and the bytecode term are true. -/
def BusWon (m n : ℕ) : Prop :=
  nuTarget t ch msg m = claimOf (2 ^ (6 - m)) (foldsOf (bundle t.packs t.trace t.u t.v) (chal ch (2 * · + 1) m)) ∧
    busTarget ch msg n = (busSum t).T (chal ch (2 * ·) n) ∧ t.bytecodeValue = t.bytecode

/-- **`Won`** says that the claim after the challenges `ch` is true. -/
def Won : Prop :=
  let msg := msgs ch prover
  if ch.length ≤ 12 then BusWon t ch msg (ch.length / 2) ((ch.length + 1) / 2)
  else if ch.length ≤ 5 + t.packs.rowAt t.packs.rowVars then
    (joint t ch msg).RowWon (ch.drop 5) (fun c ↦ msg (5 + c)) (startTarget t ch msg) (ch.length - 5)
  else
    let r := rowPoint t.packs (ch.drop 5) t.packs.rowVars
    let s := chal ch t.slotAt (ch.length - t.slotAt 0)
    slotTarget t ch msg (ch.length - t.slotAt 0) =
      ((joint t ch msg).slots (rowsEnd t ch msg).2 r).T s + (linSum t (formAt t ch msg)).T (r ++ s)

variable {ch}

theorem won_bus (h : ch.length ≤ 12) :
    Won t ch prover ↔ BusWon t ch (msgs ch prover) (ch.length / 2) ((ch.length + 1) / 2) := by
  simp only [Won, h, ↓reduceIte]

theorem won_row (h12 : 12 < ch.length) (hd : ch.length ≤ 5 + t.packs.rowAt t.packs.rowVars) : Won t ch prover ↔
    (joint t ch (msgs ch prover)).RowWon (ch.drop 5) (fun c ↦ msgs ch prover (5 + c))
      (startTarget t ch (msgs ch prover)) (ch.length - 5) := by
  simp only [Won, show ¬ch.length ≤ 12 by omega, hd, ↓reduceIte]

theorem won_slot (h : 5 + t.packs.rowAt t.packs.rowVars < ch.length) : Won t ch prover ↔
    slotTarget t ch (msgs ch prover) (ch.length - t.slotAt 0) =
      ((joint t ch (msgs ch prover)).slots (rowsEnd t ch (msgs ch prover)).2
          (rowPoint t.packs (ch.drop 5) t.packs.rowVars)).T (chal ch t.slotAt (ch.length - t.slotAt 0)) +
        (linSum t (formAt t ch (msgs ch prover))).T
          (rowPoint t.packs (ch.drop 5) t.packs.rowVars ++ chal ch t.slotAt (ch.length - t.slotAt 0)) := by
  have h8 : 8 ≤ t.packs.rowAt t.packs.rowVars := by unfold Packs.rowAt; omega
  simp only [Won, show ¬ch.length ≤ 12 by omega, show ¬ch.length ≤ 5 + t.packs.rowAt t.packs.rowVars by omega,
    ↓reduceIte]

/-! ## Each challenge turns the claim true at a few values -/

private theorem two_eq_zero : (2 : E) = 0 := CharTwo.two_eq_zero

open Classical

/-- If each winning challenge needs `P` and `Q y`, and `P` leaves at most `b` values with `Q`, at most `b` win. -/
theorem card_le_of_imp {P : Prop} {S Q : E → Prop} [DecidablePred S] [DecidablePred Q] {b : ℕ}
    (hS : ∀ y, S y → P ∧ Q y) (hQ : P → (univ.filter Q).card ≤ b) : (univ.filter S).card ≤ b := by
  by_cases hP : P
  · refine (card_le_card fun y hy ↦ ?_).trans (hQ hP)
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    exact (hS y hy).2
  · rw [filter_false_of_mem fun y _ hy ↦ hP (hS y hy).1, card_empty]
    exact Nat.zero_le _

variable {pre : List E}

theorem step_r {n : ℕ} (hL : pre.length = 2 * n) (hn : n < 6) (hw : ¬Won t pre prover) :
    (univ.filter fun y : E ↦ Won t (pre ++ [y]) prover).card ≤ 2 := by
  rw [won_bus t prover (by omega), BusWon, hL, show 2 * n / 2 = n by omega, show (2 * n + 1) / 2 = n by omega] at hw
  refine card_le_of_imp (P := _ ∧ _) (fun y hy ↦ ?_) fun hP ↦ card_round_le _ (msgs pre prover (2 * n))
    ((busSum t).H (chal pre (2 * ·) n)) 2 (Or.inl rfl) (ProdSum.deg_H _ _)
    fun h ↦ hw ⟨hP.1, h.trans (ProdSum.T_eq _ _ (by rw [chal_length]; show n < 7; omega)).symm, hP.2⟩
  rw [won_bus t prover (by simp; omega), BusWon] at hy
  simp only [List.length_append, List.length_singleton, hL, show (2 * n + 1) / 2 = n by omega,
    show (2 * n + 1 + 1) / 2 = n + 1 by omega] at hy
  rw [nuTarget_append t prover (by omega), chal_snoc (fun k hk ↦ by omega) (by omega),
    chal_append fun k hk ↦ by omega, busTarget_succ, busTarget_append prover (by omega),
    msgs_append prover (by omega), getD_snoc hL, ← ProdSum.eval_H] at hy
  exact ⟨⟨hy.1, hy.2.2⟩, hy.2.1⟩

theorem step_lam {n : ℕ} (hL : pre.length = 2 * n + 1) (hn : n < 6) (hw : ¬Won t pre prover) :
    (univ.filter fun y : E ↦ Won t (pre ++ [y]) prover).card ≤ 1 := by
  rw [won_bus t prover (by omega), BusWon, hL, show (2 * n + 1) / 2 = n by omega,
    show (2 * n + 1 + 1) / 2 = n + 1 by omega,
    show 6 - n = 1 + (5 - n) by omega, pow_add, pow_one] at hw
  refine card_le_of_imp (fun y hy ↦ ?_) fun hP ↦ card_foldBad_le_one (2 ^ (5 - n))
    (by interval_cases n <;> norm_num) _ _ ((msgs pre prover (2 * n)).getD 2 0) fun h ↦ hw ⟨h, hP⟩
  rw [won_bus t prover (by simp; omega), BusWon] at hy
  simp only [List.length_append, List.length_singleton, hL, show (2 * n + 1 + 1) / 2 = n + 1 by omega,
    show (2 * n + 1 + 1 + 1) / 2 = n + 1 by omega, show 6 - (n + 1) = 5 - n by omega] at hy
  rw [nuTarget_succ, nuTarget_append t prover (by omega), msgs_append prover (by omega), getD_snoc hL,
    chal_snoc (fun k hk ↦ by omega) (by omega), chal_append fun k hk ↦ by omega,
    busTarget_append prover (by omega), foldsOf_append _ _ _ (by rw [chal_length]; omega), chal_length,
    folds_getD hn] at hy
  exact ⟨hy.2, hy.1⟩

/-- After `ρ` the claim is the rows' sum and the combined form's weights, the joint sum's claim before the rows. -/
theorem won_rho (hv : t.Valid) (hL : ch.length = 13) : Won t ch prover ↔
    startTarget t ch (msgs ch prover) = rowSum t.packs t.u t.v (factors (chal ch (2 * · + 1) 6)) t.trace +
      (linSum t (formAt t ch (msgs ch prover))).T [] := by
  have hR := joint_fits t ch (msgs ch prover) hv
  have h0 := (joint t ch (msgs ch prover)).rowWon_at (ch.drop 5) (fun c ↦ msgs ch prover (5 + c))
    (startTarget t ch (msgs ch prover)) hR (Nat.zero_le _)
  simp only [joint_packs, rowAt_zero, JointSum.rowState, List.range_zero, List.foldl_nil, rowPoint, List.map_nil,
    (joint t ch (msgs ch prover)).claim_start hR] at h0
  have h8 : 8 ≤ t.packs.rowAt t.packs.rowVars := by unfold Packs.rowAt; omega
  rw [won_row t prover (by omega) (by omega), hL, show 13 - 5 = 8 from rfl, h0]
  rfl

theorem step_rho (hv : t.Valid) (hL : pre.length = 12) (hw : ¬Won t pre prover) :
    (univ.filter fun ρ : E ↦ Won t (pre ++ [ρ]) prover).card ≤ 4 := by
  rw [won_bus t prover hL.le, BusWon, hL] at hw
  set msg := msgs pre prover
  set rb := chal pre (2 * ·) 6
  set lams := chal pre (2 * · + 1) 6
  set a := msg 12
  have hrb : rb.length = 6 := chal_length _ _ _
  set e : ℕ → E := fun i ↦ [nuTarget t pre msg 6 + rowSum t.packs t.u t.v (factors lams) t.trace,
    a.getD 0 0 + Tail.pairValue t.X rb 0, a.getD 1 0 + Tail.pairValue t.X rb 1,
    busTarget pre msg 6 + a.getD 0 0 * Tail.pairValue t.Y rb 0 + a.getD 1 0 * Tail.pairValue t.Y rb 1,
    t.bytecodeValue + t.bytecode].getD i 0 with he
  have hne : ∃ i < 5, e i ≠ 0 := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    have h0 := h 0 (by norm_num)
    have h1 := h 1 (by norm_num)
    have h2 := h 2 (by norm_num)
    have h3 := h 3 (by norm_num)
    have h4 := h 4 (by norm_num)
    simp only [he, List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2 h3 h4
    refine hw ⟨?_, ?_, CharTwo.add_eq_zero.mp h4⟩
    · rw [show 12 / 2 = 6 from rfl, Nat.sub_self, pow_zero]
      simp only [claimOf, sum_range_one, psi, ↓reduceIte]
      rw [foldsEnd t.packs t.trace t.u t.v lams (chal_length _ _ _)]
      exact CharTwo.add_eq_zero.mp h0
    · rw [busSum_six t rb hrb]
      linear_combination h3 - Tail.pairValue t.Y rb 0 * h1 - Tail.pairValue t.Y rb 1 * h2
  refine (card_le_card fun ρ hρ ↦ ?_).trans (rhoSound E e hne)
  simp only [mem_filter, mem_univ, true_and] at hρ ⊢
  rw [won_rho t prover hv (by simp [hL])] at hρ
  rw [startTarget, formAt, nuTarget_append t prover (by omega), busTarget_append prover (by omega),
    msgs_append prover (by omega), chal_append fun k hk ↦ by omega, chal_append fun k hk ↦ by omega, getD_snoc hL,
    linSum_nil t hv] at hρ
  have hf := hv.form rb a ρ hrb
  simp only [he, sum_range_succ, sum_range_zero, List.getD_cons_zero, List.getD_cons_succ, pow_zero, pow_one,
    one_mul, zero_add]
  linear_combination hρ - hf + (rowSum t.packs t.u t.v (factors lams) t.trace +
    ∑ g ∈ range 3, ∑ x ∈ range (2 ^ t.vars g), (t.form rb a ρ).2 g x * t.stack g x) * two_eq_zero

theorem step_row (hv : t.Valid) (h13 : 13 ≤ pre.length) (hd : pre.length < 5 + t.packs.rowAt t.packs.rowVars)
    (hw : ¬Won t pre prover) : (univ.filter fun y : E ↦ Won t (pre ++ [y]) prover).card ≤ 3 := by
  rw [won_row t prover (by omega) hd.le] at hw
  have hlen : (pre.drop 5).length = pre.length - 5 := List.length_drop
  rw [← hlen] at hw
  refine (card_le_card fun y hy ↦ ?_).trans ((joint t pre (msgs pre prover)).card_rowWon (pre.drop 5) _ _
    (joint_fits t pre _ hv) (sent' := fun y c ↦ msgs (pre ++ [y]) prover (5 + c))
    (fun y c hc ↦ msgs_append prover (by omega)) (by rw [joint_packs]; omega) hw)
  simp only [mem_filter, mem_univ, true_and] at hy ⊢
  rw [won_row t prover (by simp; omega) (by simp; omega), joint_append t prover h13,
    startTarget_append t prover h13, drop_append (by omega), List.length_append, List.length_singleton,
    show pre.length + 1 - 5 = (pre.drop 5).length + 1 by omega] at hy
  exact hy

theorem step_slot (hv : t.Valid) (h1 : 5 + t.packs.rowAt t.packs.rowVars ≤ pre.length)
    (h2 : pre.length < 5 + t.packs.rowAt t.packs.rowVars + t.slots) (hw : ¬Won t pre prover) :
    (univ.filter fun y : E ↦ Won t (pre ++ [y]) prover).card ≤ 2 := by
  have hrow := rowAt_rowVars hv.packs
  have hR := joint_fits t pre (msgs pre prover) hv
  have hs0 : t.slotAt 0 = 5 + t.packs.rowAt t.packs.rowVars := by unfold Tail.slotAt; omega
  have h13 : 13 ≤ pre.length := by unfold Packs.rowAt at h1; omega
  set j := pre.length - t.slotAt 0
  have hj : t.slotAt j = pre.length := by simp only [j, Tail.slotAt] at hs0 ⊢; omega
  set R := joint t pre (msgs pre prover)
  set r := rowPoint t.packs (pre.drop 5) t.packs.rowVars
  have hn' : slotTarget t pre (msgs pre prover) j ≠ (R.slots (rowsEnd t pre (msgs pre prover)).2 r).T
      (chal pre t.slotAt j) + R.extra.T (r ++ chal pre t.slotAt j) := by
    rcases h1.lt_or_eq with h1 | h1
    · rwa [won_slot t prover h1] at hw
    · have h0 := R.rowWon_at (pre.drop 5) (fun c ↦ msgs pre prover (5 + c)) (startTarget t pre (msgs pre prover)) hR
        (i := t.packs.rowVars) le_rfl
      have hc := R.claim_end hR
      simp only [R, joint_packs] at hc h0
      rw [hc] at h0
      rw [won_row t prover (by omega) h1.ge, ← h1, Nat.add_sub_cancel_left, h0] at hw
      have hj0 : j = 0 := by simp only [j, Tail.slotAt] at hs0 ⊢; omega
      simpa [hj0, slotTarget, chal, rowsEnd, R, joint] using hw
  refine (card_le_card fun y hy ↦ ?_).trans (R.card_slot hR
    (by rw [rowPoint_length, chal_length]; simp only [R, joint]; omega) (msgs pre prover (t.slotAt j)) hn')
  simp only [mem_filter, mem_univ, true_and] at hy ⊢
  rw [won_slot t prover (by simp; omega), List.length_append, List.length_singleton,
    show pre.length + 1 - t.slotAt 0 = j + 1 by omega, slotTarget_succ, slotTarget_append t prover hv hj.le,
    msgs_append prover hj.le, hj, getD_snoc rfl, chal_snoc (fun k hk ↦ by unfold Tail.slotAt at hj ⊢; omega) hj,
    joint_append t prover h13, rowsEnd_append t prover hv h1, rowPoint_drop_append t hv h1,
    formAt_append t prover h13, ← List.append_assoc] at hy
  rw [hj]
  exact hy

/-- The challenges' bounds are `2` for each `r`, `1` for each `λ`, `4` for `ρ`, `3` for each cubic round and for each
`ξ`, `2` for each slot round. -/
def bound (L : ℕ) : ℕ :=
  if L < 12 then (if L % 2 = 0 then 2 else 1) else if L = 12 then 4
  else if L < 5 + t.packs.rowAt t.packs.rowVars then 3 else 2

theorem step (hv : t.Valid) (hL : pre.length ≤ 5 + t.packs.rowAt t.packs.rowVars + t.slots - 1)
    (hw : ¬Won t pre prover) : (univ.filter fun y : E ↦ Won t (pre ++ [y]) prover).card ≤ bound t pre.length := by
  have h3 := hv.slots
  unfold bound
  split_ifs with h12 h2 h12' hd
  · exact step_r t prover (n := pre.length / 2) (by omega) (by omega) hw
  · exact step_lam t prover (n := pre.length / 2) (by omega) (by omega) hw
  · exact step_rho t prover hv h12' hw
  · exact step_row t prover hv (by omega) hd hw
  · exact step_slot t prover hv (by omega) (by omega) hw

theorem sum_bound (hv : t.Valid) :
    ∑ L ∈ range (5 + t.packs.rowAt t.packs.rowVars + t.slots), bound t L = t.soundnessError := by
  have hrow := rowAt_rowVars hv.packs
  rw [show 5 + t.packs.rowAt t.packs.rowVars + t.slots = 13 + (t.packs.rowVars + t.packs.tables.length) + t.slots by
      omega, sum_range_add, sum_range_add, sum_congr rfl fun k hk ↦ show bound t (13 + k) = 3 by
      simp only [mem_range] at hk; simp only [bound]; split_ifs <;> omega,
    sum_congr rfl fun k _ ↦ show bound t (13 + (t.packs.rowVars + t.packs.tables.length) + k) = 2 by
      simp only [bound]; split_ifs <;> omega]
  simp [sum_range_succ, bound, Tail.soundnessError, folds]
  omega

theorem not_won_nil (hv : t.Valid) (hfalse : transition t.packs t.trace t.u t.v ≠ 0 ∨
    ∑ s ∈ range (2 ^ 7), t.X s * t.Y s ≠ 0 ∨
    t.bytecodeValue ≠ t.bytecode) : ¬Won t [] prover := by
  rw [won_bus t prover (Nat.zero_le _), BusWon]
  simp only [List.length_nil, Nat.zero_div, zero_add, Nat.reduceDiv, Nat.sub_zero, Nat.reducePow, chal_zero,
    nuTarget, busTarget, foldsOf, List.zip_nil_right, List.range_zero, List.foldl_nil]
  rintro ⟨hnu, hbus, hbc⟩
  rw [frobeniusForm t.packs hv.packs t.trace t.u t.v, ← hnu, CharTwo.add_self_eq_zero, ← busSum_nil, ← hbus] at hfalse
  exact hfalse.elim (· rfl) (·.elim (· rfl) (· hbc))

/-- **A full transcript is accepted exactly when its claim is true.** -/
theorem won_iff_accepts (hv : t.Valid) {ch : List E} (hlen : ch.length = t.challenges) :
    Won t ch prover ↔ t.accepts prover ch := by
  have hrow := rowAt_rowVars hv.packs
  have h3 := hv.slots
  set R := joint t ch (msgs ch prover)
  set r := rowPoint t.packs (ch.drop 5) t.packs.rowVars
  set s := chal ch t.slotAt t.slots
  have hj : ch.length - t.slotAt 0 = t.slots := by rw [hlen, Tail.challenges]; simp [Tail.slotAt]
  have hr : (t.point ch).length = t.packs.rowVars + t.slots := by
    rw [point_eq, List.length_append, rowPoint_length, chal_length]
  have hkeccak : sum (2 ^ t.slots) (fun σ ↦ (rowsEnd t ch (msgs ch prover)).2.getD σ 0 *
      eqAt ((t.point ch).drop t.packs.rowVars) σ) = rowValue (fun σ ↦
        (rowsEnd t ch (msgs ch prover)).2.getD σ 0) s := by
    rw [sum_eq, point_eq, List.drop_left' (rowPoint_length _ _ _), rowValue, chal_length]
    exact sum_congr rfl fun σ _ ↦ mul_comm _ _
  have hext (g : ℕ) (hg : g < 3) := stack_extend t (g := g) (t.point ch) (hr ▸ hv.vars g hg)
  rw [won_slot t prover (by rw [hlen, Tail.challenges]; omega), hj,
    R.slots_full (by rw [chal_length, rowPoint_length]; simp only [R, joint]; omega),
    linSum_full _ _ _ (by rw [List.length_append, rowPoint_length, chal_length])]
  show _ ↔ t.verify (msgs ch prover) ch (fun g ↦ rowValue (t.stack g) ((t.point ch).take (t.vars g))) = true
  rw [verify_eq, beq_iff_eq, CharTwo.add_eq_zero]
  refine Iff.of_eq (congrArg (_ = ·) ?_)
  simp only [sum_range_succ, sum_range_zero, zero_add, one_ne_zero, two_ne_zero, ↓reduceIte]
  have hst0 : rowValue (t.stack 0) (r ++ s) = rowValue (foldAll R.word r) s := by
    rw [← traceValue_trace, show t.trace = R.trace from rfl, R.traceValue_append]
  rw [hext 0 (by norm_num), hext 1 (by norm_num), hext 2 (by norm_num), hkeccak, point_eq, hst0]
  ring

end Tail

/-- **π1's tail is sound.** -/
theorem tailSound : TailSound := by
  intro t prover hv hfalse
  have hrow := rowAt_rowVars hv.packs
  have h3 := hv.slots
  have hn : t.challenges = 5 + t.packs.rowAt t.packs.rowVars + t.slots - 1 + 1 := by unfold Tail.challenges; omega
  calc Pr{let draws ← Pi1.Rounds.draws E t.challenges}[t.accepts prover draws]
      ≤ Pr{let draws ← Pi1.Rounds.draws E t.challenges}[Tail.Won t draws prover] :=
        pr_mono _ _ _ fun _ hch hacc ↦ (Tail.won_iff_accepts t prover hv hch).mpr hacc
    _ ≤ ((∑ i ∈ range (5 + t.packs.rowAt t.packs.rowVars + t.slots - 1 + 1), Tail.bound t i : ℕ) : ℝ≥0∞) /
          (Fintype.card E : ℝ≥0∞) := by
        rw [hn]
        exact prob_won_le _ _ _ (Tail.not_won_nil t prover hv hfalse) fun _ hL hw ↦ Tail.step t prover hv hL hw
    _ = t.soundnessError / (Fintype.card E : ℝ≥0∞) := by
        rw [show 5 + t.packs.rowAt t.packs.rowVars + t.slots - 1 + 1 = 5 + t.packs.rowAt t.packs.rowVars + t.slots by
          omega, Tail.sum_bound t hv]

end Pi1.Proof

end
