module

public import Pi2.Circuit.Sem
public import Spec.Pi2.Compile.Builder
public import Pi2.Circuit.Poly

/-!
# π2's compiled circuit: every placement of a value carries one word

The compiler (`crates/leanvm/rec/src/circuit/layout.rs`, `Builder::finish`) places values at positions and makes `σ`
chain each value's placements: its producer (an expression slot) → its forwards → its end; a free value's forwards in a
cycle. A **flow** (`Flow`) records, per final position, the value placed there, and per value its producer, plus a rank
along the chains and `σ`'s inverse. `Flow.ok`, an evaluable check against the circuit alone, asks that every placement
`q` be reached by `σ` from its value's producer, from a forward holding the same value at a lower rank, or (a free
value) be its anchor. Then (`val_holds`), on any satisfying witness, every placement carries its value's word
(`Flow.val`: its producer's push, or a free value's anchor's word), and a produced value is its formula on the values
its row holds (`val_produced`). The flow is a certificate: how it was computed does not matter, only that it passes.
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM.Parameters Spec.Pi2 Spec.Pi2.Compile Lay

/-! ## A tail-recursive `∀ i < n` -/

/-- `f i` for every `i` from `i₀` below `n`, tail-recursively. -/
def allFrom (f : Nat → Bool) (i n : Nat) : Bool :=
  if i < n then f i && allFrom f (i + 1) n else true
termination_by n - i

theorem allFrom_iff (f : Nat → Bool) (i n : Nat) :
    allFrom f i n = true ↔ ∀ k, i ≤ k → k < n → f k = true := by
  unfold allFrom
  split
  · rename_i h
    rw [Bool.and_eq_true, allFrom_iff f (i + 1) n]
    constructor
    · rintro ⟨h1, h2⟩ k hk hkn
      rcases Nat.eq_or_lt_of_le hk with rfl | hk'
      · exact h1
      · exact h2 k hk' hkn
    · intro H
      exact ⟨H i le_rfl h, fun k hk hkn ↦ H k (by omega) hkn⟩
  · rename_i h
    simp only [true_iff]
    intro k hk hkn
    omega
termination_by n - i

/-- **A polynomial reads only its cells.** -/
theorem poly_eval_congr (p : Layout.Poly) {f g : Nat → K} (h : ∀ r ∈ p.reads, f r = g r) : p.eval f = p.eval g := by
  unfold Layout.Poly.eval
  rw [foldl_add_eq (fun (x : Nat × Nat × K) ↦ x.2.2 * (f x.1 * f x.2.1)),
    foldl_add_eq (fun (x : Nat × K) ↦ x.2 * f x.1), foldl_add_eq (fun (x : Nat × Nat × K) ↦ x.2.2 * (g x.1 * g x.2.1)),
    foldl_add_eq (fun (x : Nat × K) ↦ x.2 * g x.1)]
  unfold Layout.Poly.reads at h
  have hl : p.linear.map (fun (x : Nat × K) ↦ x.2 * f x.1) = p.linear.map (fun (x : Nat × K) ↦ x.2 * g x.1) := by
    apply List.map_congr_left
    intro x hx
    rw [h x.1 (List.mem_append_left _ (List.mem_map_of_mem hx))]
  have hq : p.quadratic.map (fun (x : Nat × Nat × K) ↦ x.2.2 * (f x.1 * f x.2.1)) =
      p.quadratic.map (fun (x : Nat × Nat × K) ↦ x.2.2 * (g x.1 * g x.2.1)) := by
    apply List.map_congr_left
    intro x hx
    have hm : x.1 ∈ p.quadratic.flatMap (fun (a, b, _) ↦ [a, b]) ∧ x.2.1 ∈ p.quadratic.flatMap (fun (a, b, _) ↦ [a, b]) :=
      ⟨List.mem_flatMap.mpr ⟨x, hx, by simp⟩, List.mem_flatMap.mpr ⟨x, hx, by simp⟩⟩
    rw [h x.1 (List.mem_append_right _ hm.1), h x.2.1 (List.mem_append_right _ hm.2)]
  rw [hl, hq]

/-! ## Flows -/

/-- **A flow**: per final position, the value placed there (`noneV` if none); per value, its producing position
(`noneV`: free) and a free value's anchor placement; per position, a rank along its value's chain and the position
whose push `σ` sends there. -/
structure Flow where
  cell : Array Nat
  producer : Array Nat
  anchor : Array Nat
  rank : Array Nat
  inv : Array Nat
  deriving Inhabited

def isExpr : Layout.Formula → Bool
  | .expr _ => true
  | _ => false

def isForward : Layout.Formula → Bool
  | .forward => true
  | _ => false

namespace Flow

variable (c : Layout.Circuit) (F : Flow)

/-- The value placed at `q`. -/
def cellAt (q : Nat) : Nat := F.cell.getD q noneV

/-- A value's producer. -/
def producerOf (u : Nat) : Nat := F.producer.getD u noneV

/-- **Placement `q` is reached** by `σ` from its value's producer, from a forward of the same value at a lower rank,
or is a free value's anchor. -/
def placeOk (q : Nat) : Bool :=
  let u := F.cellAt q
  u == noneV ||
    (let i := F.inv.getD q 0
     decide (i < size c) && sigmaAt c i == q &&
      ((F.producerOf u == i && isExpr (formulaAt c i)) ||
       (F.producerOf u == noneV && F.anchor.getD u noneV == q) ||
       (isForward (formulaAt c i) && F.cellAt i == u && decide (F.rank.getD i 0 < F.rank.getD q 0))))

/-- **The flow check**: every position's placement is reached (and the positions are fewer than `noneV`). -/
def ok : Bool := decide (size c ≤ noneV) && allFrom (F.placeOk c) 0 (size c)

/-- **A value's word** on a witness: its producer's push, or a free value's anchor's word. -/
def val (w : Nat → K) (u : Nat) : K :=
  if F.producerOf u == noneV then w (F.anchor.getD u noneV) else push c w (F.producerOf u)

theorem ok_iff : F.ok c = true ↔ size c ≤ noneV ∧ ∀ q < size c, F.placeOk c q = true := by
  unfold ok
  rw [Bool.and_eq_true, decide_eq_true_iff, allFrom_iff]
  simp

theorem isExpr_iff {f : Layout.Formula} : isExpr f = true ↔ ∃ p, f = .expr p := by
  cases f <;> simp [isExpr]

theorem isForward_iff {f : Layout.Formula} : isForward f = true ↔ f = .forward := by
  cases f <;> simp [isForward]

theorem not_isPort_of_isExpr {i : Nat} (h : isExpr (formulaAt c i) = true) : ¬ IsPort c i := by
  rintro ⟨l, hl⟩
  rw [hl] at h
  simp [isExpr] at h

theorem not_isPort_of_isForward {i : Nat} (h : isForward (formulaAt c i) = true) : ¬ IsPort c i := by
  rintro ⟨l, hl⟩
  rw [hl] at h
  simp [isForward] at h

theorem placeOk_spec {q : Nat} (h : F.placeOk c q = true) :
    F.cellAt q = noneV ∨
      (F.inv.getD q 0 < size c ∧ sigmaAt c (F.inv.getD q 0) = q ∧
        ((F.producerOf (F.cellAt q) = F.inv.getD q 0 ∧ ∃ p, formulaAt c (F.inv.getD q 0) = .expr p) ∨
         (F.producerOf (F.cellAt q) = noneV ∧ F.anchor.getD (F.cellAt q) noneV = q) ∨
         (formulaAt c (F.inv.getD q 0) = .forward ∧ F.cellAt (F.inv.getD q 0) = F.cellAt q ∧
           F.rank.getD (F.inv.getD q 0) 0 < F.rank.getD q 0))) := by
  unfold placeOk at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with h | h
  · exact Or.inl h
  · right
    refine ⟨h.1.1, h.1.2, ?_⟩
    rcases h.2 with h2 | h2
    · rcases h2 with h3 | h3
      · exact Or.inl ⟨h3.1, isExpr_iff.mp h3.2⟩
      · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr ⟨isForward_iff.mp h2.1.1, h2.1.2, h2.2⟩)

/-- **Every placement carries its value's word** on a satisfying witness. -/
theorem val_holds (hok : F.ok c = true) {w : Nat → K} (hw : Satisfied c w) :
    ∀ q < size c, F.cellAt q ≠ noneV → w q = F.val c w (F.cellAt q) := by
  obtain ⟨hsize, hall⟩ := (F.ok_iff c).mp hok
  intro q
  induction hr : F.rank.getD q 0 using Nat.strong_induction_on generalizing q with
  | _ r ih =>
    intro hq hu
    rcases F.placeOk_spec c (hall q hq) with hp | ⟨hi, hs, hcase⟩
    · exact absurd hp hu
    · rcases hcase with ⟨hprod, P, hexpr⟩ | ⟨hfree, hanchor⟩ | ⟨hfwd, hcell, hrank⟩
      · have hne : F.producerOf (F.cellAt q) ≠ noneV := by rw [hprod]; omega
        have hnp : ¬ IsPort c (F.inv.getD q 0) := by rintro ⟨l, hl⟩; rw [hl] at hexpr; cases hexpr
        have e := hw _ hi hnp (by rw [hs]; exact hq)
        rw [hs] at e
        rw [e]
        unfold val
        rw [ite_eq_right (by simpa using hne), hprod]
      · unfold val
        rw [ite_eq_left (by simpa using hfree), hanchor]
      · have hnp : ¬ IsPort c (F.inv.getD q 0) := by rintro ⟨l, hl⟩; rw [hl] at hfwd; cases hfwd
        have e := hw _ hi hnp (by rw [hs]; exact hq)
        rw [hs] at e
        rw [e]
        have : push c w (F.inv.getD q 0) = w (F.inv.getD q 0) := by unfold push; rw [hfwd]
        rw [this, ← hcell]
        exact ih _ (hr ▸ hrank) _ rfl hi (by rw [hcell]; exact hu)

/-- **A produced value is its formula on the values its row holds** (plus `κ`), when every cell the formula reads
holds a value. -/
theorem val_produced (hok : F.ok c = true) {w : Nat → K} (hw : Satisfied c w) {u : Nat}
    (hpn : F.producerOf u ≠ noneV) {P : Layout.Poly} (hP : formulaAt c (F.producerOf u) = .expr P)
    (hreads : ∀ r ∈ P.reads, F.producerOf u / width c * width c + r < size c ∧
      F.cellAt (F.producerOf u / width c * width c + r) ≠ noneV) :
    F.val c w u = P.eval (fun r ↦ F.val c w (F.cellAt (F.producerOf u / width c * width c + r))) +
      kappaAt c (F.producerOf u) := by
  have hv : F.val c w u = push c w (F.producerOf u) := by
    unfold val
    rw [ite_eq_right (by simpa using hpn)]
  rw [hv]
  unfold push
  rw [hP]
  dsimp only
  congr 1
  apply poly_eval_congr
  intro r hr
  exact F.val_holds c hok hw _ (hreads r hr).1 (hreads r hr).2

end Flow

end Pi2.Circuit

end
