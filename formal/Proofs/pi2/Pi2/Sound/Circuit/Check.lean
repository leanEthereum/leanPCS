module

public import Pi2.Sound.Cells
public import Pi2.Sound.Good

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
* `streamOk`: each value π1's stream is read from (a hashed byte's free bits, a free limb) sits at its place
  (`placeOf`: its producer, or a free value's anchor).
-/

@[expose] public section

namespace Pi2.Sound

open LeanVM.Parameters Spec.Pi2 Pi2.Circuit
open Spec.Pi2.Compile (noneV Trace)

/-- What `adapt` makes of a role's formula. -/
def adaptFormula : Layout.Formula → Formula
  | .forward => default
  | .expr p => exprFormula p
  | .port limbs => portFormula limbs

/-- Role `k`'s formula in a block's region. -/
def roleOf (L : Layout.Circuit) (b : Layout.Block) (k : Nat) : Layout.Formula :=
  (L.regions.getD b.region default).roles.getD k .forward

/-- A block holds row `y` (`Lay.regionAt`'s test). -/
def holdsRow (y : Nat) (b : Layout.Block) : Bool := decide (b.row ≤ y ∧ y < b.row + 2 ^ b.logRows)

/-- **The blocks are pairwise disjoint.** -/
def blocksOk (L : Layout.Circuit) : Bool :=
  L.blocks.all fun b ↦ L.blocks.all fun b' ↦
    b == b' || decide (b.row + 2 ^ b.logRows ≤ b'.row) || decide (b'.row + 2 ^ b'.logRows ≤ b.row)

/-- **The pairs are the blocks' non-forward roles**, with their formulas. -/
def pairsOk (L : Layout.Circuit) (C : Circuit) : Bool :=
  (C.pairs.toList.all fun p ↦ L.blocks.any fun b ↦ b.row == p.firstRow && b.logRows == p.logRows &&
    roleOf L b p.role != .forward && C.formulas.getD p.formula default == adaptFormula (roleOf L b p.role)) &&
  L.blocks.all fun b ↦ (List.range (2 ^ L.logWidth)).all fun k ↦ roleOf L b k == .forward ||
    C.pairs.toList.any fun p ↦ p.firstRow == b.row && p.logRows == b.logRows && p.role == k

/-- A pair's shape (`Pi2.Piop.PairShape`'s first three fields). -/
def pairShapeOk (C : Circuit) (p : Pair) : Bool :=
  p.firstRow % 2 ^ p.logRows == 0 && decide (p.firstRow + 2 ^ p.logRows ≤ 2 ^ (C.logN - C.logRow)) &&
    decide (p.role < 2 ^ C.logRow)

/-- Two pairs share no position. -/
def pairsApart (p p' : Pair) : Bool :=
  p.role != p'.role || decide (p.firstRow + 2 ^ p.logRows ≤ p'.firstRow) ||
    decide (p'.firstRow + 2 ^ p'.logRows ≤ p.firstRow)

/-- **The PIOP circuit's shape and sizes** (`Pi2.Piop.Shape`, `Facts`' bounds). -/
def shapeOk (C : Circuit) : Bool :=
  decide (16 ≤ C.logN) && decide (C.logN ≤ 24) && decide (C.logRow ≤ 5) && C.kappa.isEmpty &&
    C.pairs.toList.all (pairShapeOk C) &&
    (List.range C.pairs.size).all (fun i ↦ (Piop.formulaAt C i).cells.all (· < 2 ^ C.logRow)) &&
    (List.range C.pairs.size).all (fun i ↦ (List.range C.pairs.size).all fun i' ↦
      i == i' || pairsApart (C.pairs.getD i default) (C.pairs.getD i' default)) &&
    decide (pubJ C ≤ 2 ^ 24) && decide (1 ≤ C.maxGamma) && decide (C.maxGamma ≤ 2 ^ 10) &&
    (VerifierSpec.of C).groups.all fun g ↦ g.formula.cells.all (· < 2 ^ C.logRow)

/-- `σ`'s inverse on its image (a certificate: how it is computed does not matter). -/
def sigmaInv (L : Layout.Circuit) : Array Nat := Id.run do
  let n := 2 ^ L.logN
  let mut inv := Array.replicate (n + L.ports.length) noneV
  for i in [0:n] do inv := inv.set! (L.sigma.getD i 0) i
  return inv

/-- **`σ` is injective, into the positions and the ports' tags, each tag pushed to.** -/
def sigmaOk (L : Layout.Circuit) : Bool :=
  let n := 2 ^ L.logN
  let inv := sigmaInv L
  allFrom (fun i ↦ decide (L.sigma.getD i 0 < n + L.ports.length) && inv.getD (L.sigma.getD i 0) noneV == i) 0 n &&
    allFrom (fun j ↦ decide (inv.getD (n + j) noneV < n) && L.sigma.getD (inv.getD (n + j) noneV) 0 == n + j) 0
      L.ports.length

/-- The sources whose ports the circuit part reads. -/
def namedSources : List Layout.Source := [.statement, .claimHash 0, .claimHash 1, .claimHash 2]

/-- **Each port is a hole of its row's first cells, `σ` sends it to its tag; the named ports are found.** -/
def portsOk (L : Layout.Circuit) : Bool :=
  (L.ports.zipIdx.all fun (pt, J) ↦ decide (pt.position < 2 ^ L.logN) &&
    Lay.formulaAt L pt.position == .port (List.range pt.source.limbs) &&
    L.sigma.getD pt.position 0 == 2 ^ L.logN + J) &&
  namedSources.all fun src ↦ decide (portOf L src < L.ports.length) && (L.ports.getD (portOf L src) default).source == src

/-- A value sits at its place, a position. -/
def placedOk (L : Layout.Circuit) (F : Flow) (u : Nat) : Bool :=
  decide (placeOf F u < 2 ^ L.logN) && F.cellAt (placeOf F u) == u && u != noneV

/-- **Each value π1's stream is read from sits at its place.** -/
def streamOk (L : Layout.Circuit) (F : Flow) (tr : Trace) : Bool :=
  let owner := freeOwner tr
  (List.range tr.hashed.size).all fun i ↦
    if tr.hashed.getD i false then (List.range 8).all fun j ↦ placedOk L F (tr.bitSelf.getD (8 * i + j) 0)
    else
      let id := owner.getD i noneV
      match tr.nodes.getD id default with
      | .input o _ => placedOk L F ((limbsOf tr id).getD (2 - (i - o) / 8) 0)
      | _ => true

/-- **The layout's checks** for a fold, on π1's graph, the compiler's layout `L`, its run's flow and trace. -/
def layoutCheck (fold : Fold) (graph : Spec.Pi1.Graph) (L : Layout.Circuit) (F : Flow) (tr : Trace) : Bool :=
  let C := adapt L
  L.logN == foldLogN fold && L.logWidth == foldLogRow fold && (VerifierSpec.of C).fold == fold &&
    C.reads == [.hash, .hash, .hash] && L.calls.isEmpty && L.hashed == [0, 1, 2] && graph.calls.length == 3 &&
    L.kappa.all (·.2 == 0) && blocksOk L && pairsOk L C && shapeOk C && sigmaOk L && portsOk L && streamOk L F tr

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

/-- A passing `shapeOk` gives the sizes, shaped disjoint pairs and no `κ`. -/
theorem shapeOk_spec {C : Circuit} (h : shapeOk C = true) :
    16 ≤ C.logN ∧ C.logN ≤ 24 ∧ C.logRow ≤ 5 ∧ C.kappa = [] ∧ (∀ p ∈ C.pairs.toList, pairShapeOk C p = true) ∧
      (∀ i < C.pairs.size, ∀ x ∈ (Piop.formulaAt C i).cells, x < 2 ^ C.logRow) ∧
      (∀ i < C.pairs.size, ∀ i' < C.pairs.size, i ≠ i' →
        pairsApart (C.pairs.getD i default) (C.pairs.getD i' default) = true) ∧
      pubJ C ≤ 2 ^ 24 ∧ 1 ≤ C.maxGamma ∧ C.maxGamma ≤ 2 ^ 10 ∧
      ∀ g ∈ (VerifierSpec.of C).groups, ∀ x ∈ g.formula.cells, x < 2 ^ C.logRow := by
  unfold shapeOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, fun i hi i' hi' hne ↦ (h7 i hi i' hi').resolve_left hne, h8, h9, h10, h11⟩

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
