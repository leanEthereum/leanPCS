-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from
-- b928045d:formal/legacy/UniKeccakSound/UniKeccakSound/Ids/FlockReg.lean (`auxOfFlockK`, `CopiesK`) and
-- b928045d:formal/legacy/UniSound/UniSound/Ids/LvLink.lean (`rpWalk`, `rowPosition_lt`), on `Pi1.Stack`'s `kvStack` and
-- `Pi1.Sound.RelK`.
module

public import Pi1.Ids.Build
public import Pi1.Ids.Counts
public import Pi1.Sound.Stack

/-!
# Round `0`'s bus model: the instance, the copies, and round `0`'s relation (`relOf`)

At a deployment `D` with a valid program, round `0`'s statement `s = (pi, counts)` names the Keccak VM's instance at
the shape's memory and the counts (`instK`), and a `C1` stack `c` names the Keccak VM's stack (`stackK`, `kvStack`).

* **`CopiesK D s c`**: the counts fit the shape (`CountsFit`), and on every `SHA3` row `x` of `C1` each lane column is
  `q_flock`'s port word of block `x` (input lane `l`: word `4 l + 2`, plus `END_BIT` for `l = 16`; output lane `l`:
  word `4 l`), what the verifier's constraint quotient checks of the lanes' copies.
* **`relOf`**: `MainHolds` (the constraints, the bus, the counts nonzero, the public lines, the copies) of the bus
  model on `instK`, `stackK`, and Flock's predicate on `q_flock`, give round `0`'s relation `rel4`: through the
  Keccak-f region `KeccakAux` (`auxOfFlock`: the instance's block `t` is `q_flock`'s block `rowPosition t`).
-/

@[expose] public section

namespace Pi1.Ids

open LeanVM.Parameters LeanVM.Protocol UniSound Spec Spec.Pi1 Pi1.Stack
open _root_.KeccakVm.KeccakIsa (Col kappa keccakIsaμ blocks flockCol sha3Col)
open Spec.KeccakVm (opSha3)

/-! ## `rowPosition` stays in its table -/

/-- `rowPosition`'s loop as a recursion over the bits `bs` (`r − 1, …, 0`), its state `(answer, y)`. -/
def rpWalk (count r : ℕ) (v : Bool) : List ℕ → ℕ → Option ℕ × ℕ
  | [], y => (none, y)
  | b :: bs, y =>
    if count.testBit b = v then
      if y < 2 ^ b then (some (2 ^ r - 2 ^ (b + 1) + y), y) else rpWalk count r v bs (y - 2 ^ b)
    else rpWalk count r v bs y

/-- An answer of the walk over bits below `r` is below `2^r`. -/
theorem rpWalk_lt (count r : ℕ) (v : Bool) : ∀ (bs : List ℕ) (y p : ℕ), (∀ b ∈ bs, b < r) →
    (rpWalk count r v bs y).1 = some p → p < 2 ^ r
  | [], y, p, _, h => by simp [rpWalk] at h
  | b :: bs, y, p, hb, h => by
    have hbr : b < r := hb b List.mem_cons_self
    have hbs : ∀ b' ∈ bs, b' < r := fun b' hb' ↦ hb b' (List.mem_cons_of_mem _ hb')
    rw [rpWalk] at h
    split_ifs at h with h1 h2
    · simp only [Option.some.injEq] at h
      subst h
      have h3 : 2 ^ (b + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hbr
      have h4 : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ, mul_comm]
      omega
    · exact rpWalk_lt count r v bs _ p hbs h
    · exact rpWalk_lt count r v bs _ p hbs h

/-- **The `for` loop of `rowPosition` is `rpWalk`** over the reversed indices. -/
theorem forIn_rpWalk (count r : ℕ) (v : Bool) (F : ℕ → Option ℕ × ℕ → Id (ForInStep (Option ℕ × ℕ)))
    (hF : ∀ i s, F i s = if (count.testBit (r - 1 - i) == v) = true then
        (if s.2 < 2 ^ (r - 1 - i) then pure (ForInStep.done (some (2 ^ r - 2 ^ (r - 1 - i + 1) + s.2), s.2))
          else pure (ForInStep.yield (none, s.2 - 2 ^ (r - 1 - i))))
        else pure (ForInStep.yield (none, s.2)))
    (L : List ℕ) (y : ℕ) :
    forIn L ((none : Option ℕ), y) F = (rpWalk count r v (L.map fun i ↦ r - 1 - i) y : Id (Option ℕ × ℕ)) := by
  induction L generalizing y with
  | nil => rfl
  | cons i L ih =>
    rw [List.forIn_cons, hF, List.map_cons, rpWalk]
    simp only [beq_iff_eq]
    split_ifs with h1 h2
    · rfl
    · exact ih _
    · exact ih _

theorem range'_map_reverse (r : ℕ) : (List.range' 0 r).map (fun i ↦ r - 1 - i) = (List.range r).reverse := by
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_map, List.getElem_range', List.getElem_reverse, List.getElem_range, List.length_range]
    omega

/-- **`rowPosition` of a non-full table**, by its loop. -/
theorem rowPosition_of_ne {count r : ℕ} (hf : count ≠ 2 ^ r) (x : ℕ) :
    rowPosition count r x =
      ((rpWalk count r (decide (x < count)) (List.range r).reverse
        (if x < count then x else x - count)).1).getD (2 ^ r - 1) := by
  unfold rowPosition
  simp only [Id.run, hf, ↓reduceIte]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', forIn_rpWalk count r (decide (x < count)) _ (fun _ _ ↦ rfl)]
  have hsize : (Std.Legacy.Range.mk 0 r 1 (by omega)).size = r := by
    simp [Std.Legacy.Range.size]
  have hL := range'_map_reverse r
  simp only [decide_eq_true_eq]
  rw [hsize, hL]
  rcases rpWalk count r (decide (x < count)) (List.range r).reverse (if x < count then x else x - count) with
    ⟨_ | v, y'⟩ <;> rfl

theorem rowPosition_full (r x : ℕ) : rowPosition (2 ^ r) r x = x := by
  unfold rowPosition
  simp only [Id.run]
  rfl

/-- **`rowPosition` stays in its table**: row `x < 2^⌈log₂ count⌉` sits at `C1`'s row `rowPosition count r x < 2^r`. -/
theorem rowPosition_lt {count r x : ℕ} (hx : x < 2 ^ Nat.clog 2 count) : rowPosition count r x < 2 ^ r := by
  by_cases hf : count = 2 ^ r
  · subst hf
    rw [rowPosition_full]
    rwa [Nat.clog_pow 2 r (by norm_num)] at hx
  · rw [rowPosition_of_ne hf]
    cases h : (rpWalk count r (decide (x < count)) (List.range r).reverse
        (if x < count then x else x - count)).1 with
    | none => exact Nat.sub_lt (Nat.two_pow_pos r) one_pos
    | some p => exact rpWalk_lt count r _ _ _ p (fun b hb ↦ List.mem_range.mp (List.mem_reverse.mp hb)) h

/-! ## A column's block in a stack's layout -/

/-- The blocks a fold over pieces places: each a piece with an offset. -/
theorem mem_fold_blocks (step : List (Column × ℕ × ℕ × ℕ) × ℕ → Column × ℕ × ℕ → List (Column × ℕ × ℕ × ℕ) × ℕ)
    (hstep : ∀ acc p, step acc p = (acc.1 ++ [(p.1, p.2.1, p.2.2, acc.2)], acc.2 + 2 ^ p.2.2)) :
    ∀ (l : List (Column × ℕ × ℕ)) (bs : List (Column × ℕ × ℕ × ℕ)) (o : ℕ) (b : Column × ℕ × ℕ × ℕ),
      b ∈ (l.foldl step (bs, o)).1 → b ∈ bs ∨ (b.1, b.2.1, b.2.2.1) ∈ l
  | [], bs, o, b, h => Or.inl h
  | p :: l, bs, o, b, h => by
    rw [List.foldl_cons, hstep] at h
    rcases mem_fold_blocks step hstep l _ _ b h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact Or.inl h
      · rw [List.mem_singleton] at h
        subst h
        exact Or.inr List.mem_cons_self
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem mem_fold_blocks_of (step : List (Column × ℕ × ℕ × ℕ) × ℕ → Column × ℕ × ℕ → List (Column × ℕ × ℕ × ℕ) × ℕ)
    (hstep : ∀ acc p, step acc p = (acc.1 ++ [(p.1, p.2.1, p.2.2, acc.2)], acc.2 + 2 ^ p.2.2)) :
    ∀ (l : List (Column × ℕ × ℕ)) (bs : List (Column × ℕ × ℕ × ℕ)) (o : ℕ) (p : Column × ℕ × ℕ), p ∈ l →
      ∃ off, (p.1, p.2.1, p.2.2, off) ∈ (l.foldl step (bs, o)).1
  | [], _, _, _, h => absurd h List.not_mem_nil
  | q :: l, bs, o, p, h => by
    rw [List.foldl_cons, hstep]
    rcases List.mem_cons.mp h with rfl | h
    · refine ⟨o, ?_⟩
      have : ∀ (l : List (Column × ℕ × ℕ)) (bs : List (Column × ℕ × ℕ × ℕ)) (o : ℕ) b, b ∈ bs →
          b ∈ (l.foldl step (bs, o)).1 := by
        intro l
        induction l with
        | nil => intro _ _ _ hb; exact hb
        | cons q l ih =>
          intro bs o b hb
          rw [List.foldl_cons, hstep]
          exact ih _ _ _ (List.mem_append_left _ hb)
      exact this l _ _ _ (List.mem_append_right _ List.mem_cons_self)
    · exact mem_fold_blocks_of step hstep l _ _ p h

/-- **A one-limb column's blocks**: every entry of its limbs has the column's variables, and there is one. -/
theorem limbs_new_of {columns : List (Column × ℕ × Bool)} {c : Column} {v : ℕ}
    (hc : ∀ x ∈ columns, x.1 = c → x.2 = (v, false)) (hmem : (c, v, false) ∈ columns) :
    (∀ e ∈ (StackLayout.new columns).limbs c, e.1 = 0 ∧ e.2.1 = v) ∧ (StackLayout.new columns).limbs c ≠ [] := by
  set pieces := columns.flatMap fun (x : Column × ℕ × Bool) ↦
    (List.range (if x.2.2 then 3 else 1)).map fun limb ↦ (x.1, limb, x.2.1) with hpieces
  have hpc : ∀ p ∈ pieces, p.1 = c → p.2 = (0, v) := by
    intro p hp hp1
    obtain ⟨x, hx, hpx⟩ := List.mem_flatMap.mp hp
    obtain ⟨limb, hl, rfl⟩ := List.mem_map.mp hpx
    have := hc x hx hp1
    rw [this] at hl
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_range, Nat.lt_one_iff] at hl
    subst hl
    simp [this]
  have hpm : (c, 0, v) ∈ pieces := List.mem_flatMap.mpr ⟨_, hmem, by simp⟩
  have hstep : ∀ (acc : List (Column × ℕ × ℕ × ℕ) × ℕ) (p : Column × ℕ × ℕ),
      (fun (acc : List (Column × ℕ × ℕ × ℕ) × ℕ) (p : Column × ℕ × ℕ) ↦
        (acc.1 ++ [(p.1, p.2.1, p.2.2, acc.2)], acc.2 + 2 ^ p.2.2)) acc p =
        (acc.1 ++ [(p.1, p.2.1, p.2.2, acc.2)], acc.2 + 2 ^ p.2.2) := fun _ _ ↦ rfl
  constructor
  · intro e he
    unfold StackLayout.limbs StackLayout.new at he
    simp only [List.mem_map, List.mem_filter, beq_iff_eq] at he
    obtain ⟨b, ⟨hb, hb1⟩, rfl⟩ := he
    rcases mem_fold_blocks _ hstep _ [] 0 b hb with h | h
    · exact absurd h List.not_mem_nil
    · have h' := List.mem_mergeSort.mp h
      have := hpc _ h' hb1
      simp only [Prod.mk.injEq] at this
      exact ⟨this.1, this.2⟩
  · intro he
    obtain ⟨off, hoff⟩ := mem_fold_blocks_of _ hstep (pieces.mergeSort fun a b ↦ decide (a.2.2 ≥ b.2.2)) [] 0
      (c, 0, v) (List.mem_mergeSort.mpr hpm)
    have : (0, v, off) ∈ (StackLayout.new columns).limbs c := by
      unfold StackLayout.limbs StackLayout.new
      simp only [List.mem_map, List.mem_filter, beq_iff_eq]
      exact ⟨_, ⟨hoff, rfl⟩, rfl⟩
    rw [he] at this
    exact List.not_mem_nil this

/-- `q_flock` is one column of `C1`, of `h_SHA3 + 11` variables. -/
theorem c1Columns_qflock (S : Spec.Pi1.Shape) :
    (∀ x ∈ c1Columns S, x.1 = Column.qflock → x.2 = (S.heights.getD opSha3 0 + qflockRowBits, false)) ∧
      (Column.qflock, S.heights.getD opSha3 0 + qflockRowBits, false) ∈ c1Columns S := by
  refine ⟨fun x hx hq ↦ ?_, by simp [c1Columns]⟩
  simp only [c1Columns, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false] at hx
  rcases hx with ((rfl | ⟨t, -, ⟨k, -, rfl⟩ | rfl⟩) | ⟨k, -, rfl⟩) | rfl <;> simp_all

/-- `C1`'s layout is `layoutOf S .c1`. -/
theorem layoutOf_c1 (S : Spec.Pi1.Shape) : layoutOf S .c1 = c1Layout S := rfl

/-- **`q_flock`'s block in `C1`**: one limb, at `qfOff`, of `h_SHA3 + 11` variables. -/
theorem qflock_block (S : Spec.Pi1.Shape) : ∃ rest, (c1Layout S).limbs .qflock =
    (0, S.heights.getD opSha3 0 + qflockRowBits, qfOff S) :: rest := by
  obtain ⟨h1, h2⟩ := limbs_new_of (c1Columns_qflock S).1 (c1Columns_qflock S).2
  rcases hl : (c1Layout S).limbs .qflock with _ | ⟨e, rest⟩
  · exact absurd hl h2
  · refine ⟨rest, ?_⟩
    obtain ⟨he1, he2⟩ := h1 e (by show e ∈ (c1Layout S).limbs .qflock; rw [hl]; exact List.mem_cons_self)
    have hoff : qfOff S = e.2.2 := by
      unfold qfOff
      rw [layoutOf_c1, hl]
      rfl
    rw [hoff]
    obtain ⟨a, b, d⟩ := e
    simp only at he1 he2
    rw [he1, he2]

/-- **`q_flock`'s words, read off a `C1` stack** (`c1Block`): word `i < 2^(h_SHA3 + 11)` is `c (qfOff + i)`. -/
theorem c1Block_qflock (S : Spec.Pi1.Shape) (c : Stk) {i : ℕ} (hi : i < 2 ^ (S.heights.getD opSha3 0 + qflockRowBits)) :
    (c1Block (c1Layout S) c .qflock).getD i 0 = c (qfOff S + i) := by
  obtain ⟨rest, h⟩ := qflock_block S
  unfold c1Block
  rw [h]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some]

/-! ## The instance, the stack, the copies -/

/-- The row counts as integers. -/
def countsNat (s : St4) : List ℕ := s.2.map fun x ↦ x.c0.lane.toNat

/-- The Keccak VM's sizes at a statement. -/
abbrev sizesK (D : Dep) (s : St4) : Lv42.Protocol.LeanIsa.Sizes := sizesOf D.shape (countsNat s)

/-- **The Keccak VM's instance** at a statement. -/
abbrev instK (D : Dep) (hp : D.program.Valid) (s : St4) : Lv42.Protocol.M3Instance :=
  _root_.KeccakVm.keccakIsaInstance (KeccakVmProofs.progOf D.program hp) (sizesK D s)

/-- **The Keccak VM's stack a `C1` stack carries** at a statement. -/
abbrev stackK (D : Dep) (hp : D.program.Valid) (s : St4) (c : Stk) : LeanVM.Protocol.Column (instK D hp s).μ :=
  kvStack (KeccakVmProofs.progOf D.program hp) (sizesK D s) D.shape c

/-- The public input at a statement. -/
abbrev inputK (D : Dep) (hp : D.program.Valid) (s : St4) : (instK D hp s).Stmt := KeccakVmProofs.inputOf s.1

/-- `SHA3`'s column `col` at `C1`'s row `x` (basis `B`, height `h_SHA3`). -/
def sha3Val (D : Dep) (c : Stk) (col x : ℕ) : K :=
  basisValue (c1Block (c1Layout D.shape) c (.table opSha3 col)) (D.shape.heights.getD opSha3 0) x

/-- **The lanes' copies** (`CopiesK`): the counts fit the shape, and on every `SHA3` row `x` of `C1`, input lane `l` is
`q_flock`'s word `4 l + 2` of block `x` plus `END_BIT` in lane `16`, output lane `l` its word `4 l`. -/
def CopiesK (D : Dep) (s : St4) (c : Stk) : Prop :=
  CountsFit D.shape s.2 ∧
    ∀ x < 2 ^ D.shape.heights.getD opSha3 0, ∀ l : Fin 25,
      sha3Val D c (_root_.KeccakVm.Sha3Table.inLane l.val) x =
          c (qfOff D.shape + (4 * l.val + 2) + 2 ^ qflockRowBits * x) + _root_.KeccakVm.laneOffset l ∧
        sha3Val D c (_root_.KeccakVm.Sha3Table.outLane l.val) x = c (qfOff D.shape + 4 * l.val + 2 ^ qflockRowBits * x)

/-! ## The Keccak-f region -/

/-- Blocks of two columns whose cells agree have the same bit tables' blocks. -/
theorem batchBlock_bitTable_congr {κ₁ κ₂ : ℕ} (c₁ : Column (_root_.KeccakVm.kWords + κ₁))
    (c₂ : Column (_root_.KeccakVm.kWords + κ₂)) (t₁ : Fin (2 ^ κ₁)) (t₂ : Fin (2 ^ κ₂))
    (h : ∀ w : Fin (2 ^ _root_.KeccakVm.kWords), _root_.KeccakVm.kBlockCell c₁ t₁ w = _root_.KeccakVm.kBlockCell c₂ t₂ w) :
    Lv42.Protocol.BlockR1CS.batchBlock (Lv42.Protocol.bitTable c₁) t₁ =
      Lv42.Protocol.BlockR1CS.batchBlock (Lv42.Protocol.bitTable c₂) t₂ := by
  apply Vector.ext
  intro j hj
  simp only [Lv42.Protocol.BlockR1CS.batchBlock, Lv42.Protocol.bitTable, Vector.getElem_ofFn, Fin.getElem_fin,
    Vector.get_eq_getElem]
  have := h ((cubeSplit Lv42.Parameters.Flock.kSkip _root_.KeccakVm.kWords).symm ⟨j, hj⟩).2
  unfold _root_.KeccakVm.kBlockCell at this
  exact congrArg (Lv42.Protocol.cellBit · _) this

variable (D : Dep) (hp : D.program.Valid)

/-- **`QFLOCK`'s block `t` is `q_flock`'s block `rowPosition t`**: cell `w`. -/
theorem flock_cell (s : St4) (c : Stk) (t : Fin (2 ^ (sizesK D s).τ 5)) (w : Fin (2 ^ _root_.KeccakVm.kWords))
    (hr : rowPosition ((sizesK D s).rows 5) (D.shape.heights.getD 5 0) t.val < 2 ^ D.shape.heights.getD 5 0) :
    _root_.KeccakVm.kBlockCell (_root_.KeccakVm.flockColumn (KeccakVmProofs.progOf D.program hp) (sizesK D s)
        (stackK D hp s c)) t w =
      c (qfOff D.shape + (w.val + 2 ^ 11 * rowPosition ((sizesK D s).rows 5) (D.shape.heights.getD 5 0) t.val)) := by
  unfold _root_.KeccakVm.kBlockCell _root_.KeccakVm.flockColumn
  refine (column_kvStack (KeccakVmProofs.progOf D.program hp) (sizesK D s) D.shape c flockCol (cubeIndex w t)).trans ?_
  simp only [kvColumn, flockCol, Vector.getElem_ofFn, cubeIndex_val]
  have hw : w.val < 2 ^ 11 := w.isLt
  have e1 : (w.val + 2 ^ _root_.KeccakVm.kWords * t.val) % 2 ^ _root_.KeccakVm.kWords = w.val := by
    show (w.val + 2 ^ 11 * t.val) % 2 ^ 11 = w.val
    omega
  have e2 : (w.val + 2 ^ _root_.KeccakVm.kWords * t.val) / 2 ^ _root_.KeccakVm.kWords = t.val := by
    show (w.val + 2 ^ 11 * t.val) / 2 ^ 11 = t.val
    omega
  rw [e1, e2]
  have hlt : w.val + 2 ^ 11 * rowPosition ((sizesK D s).rows 5) (D.shape.heights.getD 5 0) t.val <
      2 ^ (D.shape.heights.getD opSha3 0 + qflockRowBits) := by
    show _ < 2 ^ (D.shape.heights.getD 5 0 + 11)
    rw [pow_add]
    have := hr
    nlinarith
  exact c1Block_qflock D.shape c hlt

/-- **`SHA3`'s cell `x` of column `i` is `C1`'s at row `rowPosition x`.** -/
theorem sha3_cell (s : St4) (c : Stk) (i : ℕ) (hi : i < _root_.KeccakVm.Sha3Table.width) (x : Fin (2 ^ (sizesK D s).τ 5)) :
    _root_.KeccakVm.sha3Cell (KeccakVmProofs.progOf D.program hp) (sizesK D s) (stackK D hp s c) i hi x =
      sha3Val D c i (rowPosition ((sizesK D s).rows 5) (D.shape.heights.getD 5 0) x.val) := by
  unfold _root_.KeccakVm.sha3Cell
  refine (column_kvStack (KeccakVmProofs.progOf D.program hp) (sizesK D s) D.shape c (sha3Col i hi) x).trans ?_
  simp only [kvColumn, sha3Col, Vector.getElem_ofFn]
  rfl

/-- **Flock's predicate on `q_flock` and the copies give `KeccakAux`** (legacy `auxOfFlockK`), for a Keccak-f block
whose ports are the verifier's (input lane `l` at word `4 l + 2`, output lane `l` at `4 l`). -/
theorem auxOfFlock (F : _root_.KeccakVm.KeccakFlockSpec)
    (hF : ∀ l : Fin 25, (F.inSlot l).val = 4 * l.val + 2 ∧ (F.outSlot l).val = 4 * l.val)
    (s : St4) (c : Stk) (hcp : CopiesK D s c) (hflock : UniKeccakSound.KFlockHolds F D.κ (qf D.shape D.κ c)) :
    _root_.KeccakVm.KeccakAux F (KeccakVmProofs.progOf D.program hp) (sizesK D s) (stackK D hp s c) := by
  have hκ : D.κ = D.shape.heights.getD 5 0 := rfl
  have hpos : ∀ t : Fin (2 ^ (sizesK D s).τ 5),
      rowPosition ((sizesK D s).rows 5) (D.shape.heights.getD 5 0) t.val < 2 ^ D.shape.heights.getD 5 0 :=
    fun t ↦ rowPosition_lt t.isLt
  refine ⟨fun t ↦ ?_, fun t _ l ↦ ?_⟩
  · have ht' : rowPosition ((sizesK D s).rows 5) (D.shape.heights.getD 5 0) t.val < 2 ^ D.κ := hκ ▸ hpos t
    have key := batchBlock_bitTable_congr (_root_.KeccakVm.flockColumn (KeccakVmProofs.progOf D.program hp)
      (sizesK D s) (stackK D hp s c)) (qf D.shape D.κ c) t ⟨_, ht'⟩ fun w ↦ by
        rw [flock_cell D hp s c t w (hpos t)]
        unfold _root_.KeccakVm.kBlockCell qf
        simp [cubeIndex_val, _root_.KeccakVm.kWords]
    rw [key]
    exact hflock ⟨_, ht'⟩
  · obtain ⟨hin, hout⟩ := hcp.2 _ (hpos t) l
    set rp := rowPosition ((sizesK D s).rows 5) (D.shape.heights.getD 5 0) t.val with hrp
    obtain ⟨hFi, hFo⟩ := hF l
    refine ⟨?_, ?_⟩
    · rw [sha3_cell, ← hrp, hin, flock_cell D hp s c t _ (hpos t), ← hrp, hFi]
      have e : qfOff D.shape + (4 * l.val + 2) + 2 ^ qflockRowBits * rp =
          qfOff D.shape + (4 * l.val + 2 + 2 ^ 11 * rp) := by
        rw [show qflockRowBits = 11 from rfl]
        ring
      rw [e]
    · rw [sha3_cell, ← hrp, hout, flock_cell D hp s c t _ (hpos t), ← hrp, hFo]
      have e : qfOff D.shape + 4 * l.val + 2 ^ qflockRowBits * rp = qfOff D.shape + (4 * l.val + 2 ^ 11 * rp) := by
        rw [show qflockRowBits = 11 from rfl]
        ring
      rw [e]

/-- The Keccak-f block of the Keccak VM has the verifier's ports. -/
theorem keccakFlock_ports : ∀ l : Fin 25, (KeccakFlock.keccakFlockSpec.inSlot l).val = 4 * l.val + 2 ∧
    (KeccakFlock.keccakFlockSpec.outSlot l).val = 4 * l.val := fun _ ↦ ⟨rfl, rfl⟩

/-! ## Round `0`'s relation -/

/-- `stackOf` of words is `stk` of them. -/
theorem stackOf_eq_stk (w : Pi1.Sound.Chain.Words) : stackOf w.2 = Pi1.Piop.stk w := rfl

/-- The counts that fit, as integers, fit as `Pi1.Sound.CountsFit`. -/
theorem countsFit_nat {S : Spec.Pi1.Shape} (h6 : S.heights.length = 6) {ints : List E} (h : CountsFit S ints) :
    Pi1.Sound.CountsFit S (ints.map fun x ↦ x.c0.lane.toNat) := by
  obtain ⟨hlen, hj⟩ := h
  refine ⟨by rw [List.length_map, hlen, h6], fun j hj6 ↦ ?_⟩
  have hjl : j < ints.length := by rw [hlen, h6]; exact hj6
  obtain ⟨n, hn, hn32, he⟩ := hj j hjl
  have hval : (ints.getD j 0).c0.lane.toNat = n := by
    rw [he]
    show (n.toUInt64).toNat = n
    rw [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hjl, Option.map_some,
    Option.getD_some, ← List.getD_eq_getElem _ 0 hjl, hval]
  exact hn

/-- **`relOf`**: at a deployment with a valid program, `MainHolds` of a bus model on the Keccak VM's instance whose
copies are `CopiesK`, and Flock's predicate on `q_flock`, give round `0`'s relation. -/
theorem relOf (deployment : Security.Pi1.Deployment) (hp : deployment.program.Valid)
    (hshape : deployment.shape.heights.length = 6)
    (B : Pi1.Piop.BusModelG (instK ⟨deployment.shape, deployment.program⟩ hp)
      (stackK ⟨deployment.shape, deployment.program⟩ hp) (inputK ⟨deployment.shape, deployment.program⟩ hp))
    (hcp : B.Copies = CopiesK ⟨deployment.shape, deployment.program⟩)
    (s : St4) (c : Stk) (hm : B.MainHolds s c)
    (hflock : UniKeccakSound.KFlockHolds KeccakVmProofs.flock (Dep.κ ⟨deployment.shape, deployment.program⟩)
      (qf deployment.shape (Dep.κ ⟨deployment.shape, deployment.program⟩) c)) :
    rel4 deployment s c := by
  set D : Dep := ⟨deployment.shape, deployment.program⟩
  intro w hw
  have hcopies : CopiesK D s c := hcp ▸ hm.2.2.2.2
  refine ⟨countsFit_nat hshape hcopies.1, hp, ?_⟩
  rw [stackOf_eq_stk, hw]
  refine ⟨⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, fun r hr ↦ by simp at hr⟩, ?_⟩
  exact auxOfFlock D hp KeccakVmProofs.flock keccakFlock_ports s c hcopies hflock

end Pi1.Ids

end

/-- info: 'Pi1.Ids.rowPosition_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.rowPosition_lt

/-- info: 'Pi1.Ids.auxOfFlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.auxOfFlock

/-- info: 'Pi1.Ids.relOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.relOf
