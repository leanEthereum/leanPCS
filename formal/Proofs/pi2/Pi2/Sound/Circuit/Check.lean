module

public import Pi2.Sound.Cells
public import Pi2.Sound.Good
public import Pi2.Circuit.Flow
public import Pi2.Eval.Sound.Circuit.Check

/-!
# π2's compiled circuit: the evaluated checks of its layout

What the circuit part of π2's soundness takes of the compiler's layout `L` (`Spec.Pi2.compileLayout`) and the PIOP's
circuit `adapt L`, each an evaluable check whose meaning the lemmas below state:

* `blocksOk`: the layout's blocks are pairwise disjoint;
* `pairsOk`: every pair of `adapt L` is a non-forward role of a block, with that role's formula, and every
  non-forward role of a block is a pair;
* `shapeOk`: `adapt L`'s pairs are shaped (aligned, inside, roles in the row), disjoint, its formulas and groups read
  their row, no `κ`, and its sizes (`2^16 ≤ N ≤ 2^24`, rows of at most 32, the public side, `γ`'s powers);
* `sigmaOk`: `σ` is injective, into the positions and the ports' tags `N + J`, and every port's tag is pushed to
  (a certificate: `σ`'s inverse, however computed);
* `portsOk`: each port's position is a hole whose limbs are its row's first cells and which `σ` sends to `N + J`;
  the statement's and the three claim hashes' ports are where `Pi2.Circuit.portOf` finds them;
* `streamOk`: each value the stream is read from (a hashed byte's free bits, a free limb) sits at its place
  (`placeOf`: its producer, or a free value's anchor).
-/

open LeanPCS

@[expose] public section

namespace Pi2.Sound

open Spec.Field Spec.Pi2 Pi2.Circuit LeanPcs.Field
open LeanPCS.Spec.Pi2.Compile (noneV Trace)

/-- A block holds row `y` (`Lay.regionAt`'s test). -/
def holdsRow (y : Nat) (b : Layout.Block) : Bool := decide (b.row ≤ y ∧ y < b.row + 2 ^ b.logRows)

/-! ## The checks' meanings -/

section Meaning

variable {L : Layout.Circuit} {C : Circuit}

/-- `adapt` keeps `logN`. -/
theorem adapt_logN (L : Layout.Circuit) : (adapt L).logN = L.logN := rfl
/-- `adapt`'s row size is the layout's `logWidth`. -/
theorem adapt_logRow (L : Layout.Circuit) : (adapt L).logRow = L.logWidth := rfl
/-- `adapt` keeps `σ`. -/
theorem adapt_sigma (L : Layout.Circuit) : (adapt L).sigma = L.sigma := rfl
/-- `adapt` keeps the layout's nonzero `κ` entries. -/
theorem adapt_kappa (L : Layout.Circuit) : (adapt L).kappa = L.kappa.filter (·.2 != 0) := rfl
/-- `adapt`'s public terms are the ports' values at the tags `N + j`. -/
theorem adapt_publicTerms (L : Layout.Circuit) :
    (adapt L).publicTerms = L.ports.zipIdx.map fun (p, j) ↦ ⟨2 ^ L.logN + j, L.portValue L.publicCounts.1 p.source⟩ :=
  rfl

/-- What a passing `shapeOk` gives: the sizes, shaped disjoint pairs and no `κ`. -/
structure ShapeOk (C : Circuit) : Prop where
  logN_ge : 16 ≤ C.logN
  logN_le : C.logN ≤ 24
  logRow_le : C.logRow ≤ 5
  kappa : C.kappa = []
  pairs : ∀ p ∈ C.pairs.toList, pairShapeOk C p = true
  cells : ∀ i < C.pairs.size, ∀ x ∈ (Piop.formulaAt C i).cells, x < 2 ^ C.logRow
  apart : ∀ i < C.pairs.size, ∀ i' < C.pairs.size, i ≠ i' →
    pairsApart (C.pairs.getD i default) (C.pairs.getD i' default) = true
  pubJ_le : pubJ C ≤ 2 ^ 24
  maxGamma_pos : 1 ≤ C.maxGamma
  maxGamma_le : C.maxGamma ≤ 2 ^ 10
  groupCells : ∀ g ∈ (VerifierSpec.of C).groups, ∀ x ∈ g.formula.cells, x < 2 ^ C.logRow

/-- A passing `shapeOk` gives `ShapeOk`. -/
theorem shapeOk_spec {C : Circuit} (h : shapeOk C = true) : ShapeOk C := by
  unfold shapeOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq, and_assoc] at h
  obtain ⟨logN_ge, logN_le, logRow_le, kappa, pairs, cells, apart, pubJ_le, maxGamma_pos, maxGamma_le,
    groupCells⟩ := h
  exact ⟨logN_ge, logN_le, logRow_le, kappa, pairs, cells,
    fun i hi i' hi' hne ↦ (apart i hi i' hi').resolve_left hne, pubJ_le, maxGamma_pos, maxGamma_le, groupCells⟩

/-- Two of the layout's blocks holding one row are equal. -/
theorem blocksOk_spec (h : blocksOk L = true) {b b' : Layout.Block} (hb : b ∈ L.blocks) (hb' : b' ∈ L.blocks) {y : Nat}
    (hy : holdsRow y b = true) (hy' : holdsRow y b' = true) : b = b' := by
  unfold blocksOk at h
  have := List.all_eq_true.mp (List.all_eq_true.mp h b hb) b' hb'
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  unfold holdsRow at hy hy'
  simp only [decide_eq_true_eq] at hy hy'
  rcases this with (e | e) | e
  · exact e
  · omega
  · omega

/-- Every pair is a non-forward role of a block, with that role's formula. -/
theorem pairsOk_pair (h : pairsOk L C = true) {p : Pair} (hp : p ∈ C.pairs.toList) :
    ∃ b ∈ L.blocks, b.row = p.firstRow ∧ b.logRows = p.logRows ∧ roleOf L b p.role ≠ .forward ∧
      C.formulas.getD p.formula default = adaptFormula (roleOf L b p.role) := by
  unfold pairsOk at h
  obtain ⟨h1, -⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨b, hb, hh⟩ := List.any_eq_true.mp (List.all_eq_true.mp h1 p hp)
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hh
  exact ⟨b, hb, hh.1.1.1, hh.1.1.2, hh.1.2, hh.2⟩

/-- Every non-forward role of a block is a pair. -/
theorem pairsOk_role (h : pairsOk L C = true) {b : Layout.Block} (hb : b ∈ L.blocks) {k : Nat}
    (hk : k < 2 ^ L.logWidth) (hf : roleOf L b k ≠ .forward) :
    ∃ p ∈ C.pairs.toList, p.firstRow = b.row ∧ p.logRows = b.logRows ∧ p.role = k := by
  unfold pairsOk at h
  obtain ⟨-, h2⟩ := Bool.and_eq_true _ _ |>.mp h
  have := List.all_eq_true.mp (List.all_eq_true.mp h2 b hb) k (List.mem_range.mpr hk)
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  rcases this with h | h
  · exact absurd h hf
  · obtain ⟨p, hp, hh⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, beq_iff_eq] at hh
    exact ⟨p, hp, hh.1.1, hh.1.2, hh.2⟩

/-- `σ` maps positions into the tags injectively and reaches every port's tag. -/
theorem sigmaOk_spec (h : sigmaOk L = true) :
    (∀ i < 2 ^ L.logN, L.sigma.getD i 0 < 2 ^ L.logN + L.ports.length) ∧
    (∀ i < 2 ^ L.logN, ∀ i' < 2 ^ L.logN, L.sigma.getD i 0 = L.sigma.getD i' 0 → i = i') ∧
    (∀ j < L.ports.length, ∃ i < 2 ^ L.logN, L.sigma.getD i 0 = 2 ^ L.logN + j) := by
  unfold sigmaOk at h
  simp only [Bool.and_eq_true, allFrom_iff, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun i hi ↦ (h1 i (Nat.zero_le _) hi).1, fun i hi i' hi' he ↦ ?_, fun j hj ↦ ?_⟩
  · have a := (h1 i (Nat.zero_le _) hi).2
    have b := (h1 i' (Nat.zero_le _) hi').2
    rw [he] at a
    exact a.symm.trans b
  · exact ⟨_, (h2 j (Nat.zero_le _) hj).1, (h2 j (Nat.zero_le _) hj).2⟩

/-- Port `J` sits at a position with its port formula, sent to tag `N + J`. -/
theorem portsOk_port (h : portsOk L = true) {J : Nat} (hJ : J < L.ports.length) :
    (L.ports.getD J default).position < 2 ^ L.logN ∧
      Lay.formulaAt L (L.ports.getD J default).position = .port (List.range (L.ports.getD J default).source.limbs) ∧
      L.sigma.getD (L.ports.getD J default).position 0 = 2 ^ L.logN + J := by
  unfold portsOk at h
  obtain ⟨h1, -⟩ := Bool.and_eq_true _ _ |>.mp h
  have hm : (L.ports[J], J) ∈ L.ports.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simp [hJ])
  have := List.all_eq_true.mp h1 _ hm
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  rw [List.getD_eq_getElem _ _ hJ]
  exact ⟨this.1.1, this.1.2, this.2⟩

/-- Every named source has a port carrying it. -/
theorem portsOk_named (h : portsOk L = true) {src : Layout.Source} (hs : src ∈ namedSources) :
    portOf L src < L.ports.length ∧ (L.ports.getD (portOf L src) default).source = src := by
  unfold portsOk at h
  obtain ⟨-, h2⟩ := Bool.and_eq_true _ _ |>.mp h
  have := List.all_eq_true.mp h2 src hs
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  exact this

end Meaning

end Pi2.Sound

end
