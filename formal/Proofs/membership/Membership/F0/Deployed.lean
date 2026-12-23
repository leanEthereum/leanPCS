-- New here: F0's end statements on `Spec.Membership`, from the ported `Kc5Deployed`, `Kc5Circuit` and `SigmaEq`.
module

public import Membership.F0.Kc5.Pole
public import Membership.F0.SigmaEq

@[expose] public section

/-!
# F0: the deployed circuit on the half domain

On the deployed circuit `Spec.Membership.membership logRows` (`2^22` rows) and its padded wiring
(`Spec.Membership.paddedSigma`, `half::padded_sigma`):

* **`wiring`**: the padded wiring as F1's `Wiring` on the cells `R' × Fin 4` (`idx_sigma`: a cell's successor is
  `paddedSigma`'s at its number), the pins the `V` cells of the anchors `0 … 10` (`idx_pinCell`);
* **`deployedParams`**: the half domain on the statement's Cantor basis with that wiring, its labels `half::label`'s
  (`deployedParams_ℓ`);
* **`relation_of_sat`**: cells satisfying `deployedParams.Sat` at the statement's pinned values (`stmtOf`: its eight
  words, then `0`, `1`, `3`) spell a witness of the statement (`witnessOfCells`: the input rows' `V` cells read
  `= 1`, in `membershipInputs`'s order), for `32`-byte `y` and root;
* **`p5z_deployed`**: the pole condition (P5z) of the deployed wiring, by the circuit's structure.
-/

set_option linter.unusedSectionVars false

open Finset

namespace Membership.F0

open Spec.Membership LeanVM.Parameters
open Membership.F1 (Cell)

/-! ## The wiring and the instance -/

/-- **The deployed wiring** on the half domain's cells: the padded σ, the pins the anchors' `V` cells. -/
noncomputable def wiring : Membership.F1.Wiring R' := Kc5Deployed.wiring5

/-- A cell's successor is the padded wiring's at the cell's number. -/
theorem idx_sigma (i : Cell R') : idx (wiring.σ i) = (paddedSigma (membership logRows)).getD (idx i) 0 := by
  show idx (Kc5Deployed.sigma5 i) = _
  rw [Kc5Deployed.idx_sigma5, Kc5Circuit.sigP_def, show logRows = 22 from rfl, paddedSigma_agree]

/-- Pin `k`'s cell is anchor `k`'s `V` cell. -/
theorem idx_pinCell (k : Fin Membership.F1.pinCount) : idx (wiring.pinCell k) = 4 * k + 3 :=
  Kc5Deployed.idx_pinCell k

/-- **The deployed instance**: the half domain on the statement's basis, `2^22` rows, the padded wiring. -/
noncomputable def deployedParams : Membership.F1.Params K :=
  Membership.F1.Params.ofCantor5 cB 22 (by decide) wiring

/-- Its labels are `half::label`'s. -/
theorem deployedParams_ℓ (i : Cell R') : deployedParams.ℓ i = cellLabel (idx i) (2 ^ 24) :=
  label_eq_cellLabel i

/-- **(P5z)** of the deployed wiring, proved from the circuit's structure. -/
theorem p5z_deployed : deployedParams.P5z := Kc5Deployed.p5z_deployed

/-! ## The relation -/

/-- The statement's pinned values: its eight words, then `0`, `1`, `3`. -/
def stmtOf (s : Statement) : Membership.F1.Params.Stmt K := fun k ↦ anchorValues s.words k.val

/-- **The witness the cells spell**: the input rows' `V` cells, read `= 1`, in `membershipInputs`'s order
(`x`'s `256` bits, then each level's sibling's `256` bits and its direction). -/
noncomputable def witnessOfCells (w : Cell R' → K) : Witness :=
  let bit (k : ℕ) : Bool := decide (Kc5Deployed.wIdx w (4 * (membership logRows).inputs.getD k 0 + 3) = 1)
  ⟨PcsCircuit.bytesOfBits bit,
    (List.range depth).map fun i => PcsCircuit.bytesOfBits fun j => bit (256 + 257 * i + j),
    PcsCircuit.bitsToNat ((List.range depth).map fun i => bit (256 + 257 * i + 256))⟩

theorem foldl_congr_mem {α β : Type} (f g : β → α → β) :
    ∀ (l : List α) (b : β), (∀ x ∈ l, ∀ b, f b x = g b x) → l.foldl f b = l.foldl g b
  | [], _, _ => rfl
  | x :: l, b, h => by
    rw [List.foldl_cons, List.foldl_cons, h x (List.mem_cons_self ..) b]
    exact foldl_congr_mem f g l _ fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- A fold over `zipIdx` is a fold over the indices. -/
theorem foldl_zipIdx {α β : Type} (G : β → α × ℕ → β) (d : α) :
    ∀ (L : List α) (n : ℕ) (a : β),
      (L.zipIdx n).foldl G a = (List.range' n L.length).foldl (fun acc i => G acc (L.getD (i - n) d, i)) a
  | [], _, _ => rfl
  | x :: L, n, a => by
    rw [List.zipIdx_cons, List.foldl_cons, foldl_zipIdx G d L (n + 1), List.length_cons, List.range'_succ,
      List.foldl_cons, Nat.sub_self, List.getD_cons_zero]
    refine foldl_congr_mem _ _ _ _ fun i hi b => ?_
    have hi' := (List.mem_range'_1.mp hi).1
    rw [show i - n = (i - (n + 1)) + 1 by omega, List.getD_cons_succ]

/-- **The secret's root is the witness's**, for `32` siblings. -/
theorem secret_root_eq (sec : PcsCircuit.Secret) (h : sec.siblings.length = 32) :
    sec.root = (⟨sec.x, sec.siblings, sec.directions⟩ : Witness).root := by
  unfold Witness.root PcsCircuit.Secret.root
  rw [foldl_zipIdx _ [] _ 0, h, ← List.range_eq_range']
  rfl

theorem secretOfBits_siblings_length (B : ℕ → Bool) : (PcsCircuit.secretOfBits B).siblings.length = 32 := by
  simp [PcsCircuit.secretOfBits, PcsCircuit.depth]

theorem secretOfBits_sibling_length (B : ℕ → Bool) :
    ∀ sib ∈ (PcsCircuit.secretOfBits B).siblings, sib.length = 32 := by
  intro sib hs
  simp only [PcsCircuit.secretOfBits, List.mem_map, List.mem_range] at hs
  obtain ⟨i, -, rfl⟩ := hs
  exact PcsCircuit.bytesOfBits_length _

theorem secretOfBits_directions_lt (B : ℕ → Bool) : (PcsCircuit.secretOfBits B).directions < 2 ^ depth := by
  have := PcsCircuit.bitsToNat_lt ((List.range PcsCircuit.depth).map fun i => B (256 + 257 * i + 256))
  simpa [PcsCircuit.secretOfBits, PcsCircuit.depth, depth] using this

/-- A secret of bits, read as a witness, is in the relation with a statement whose `y` and root are its own. -/
theorem relation_of_secret {s : Statement} (B : ℕ → Bool) (ey : (PcsCircuit.secretOfBits B).y = s.y)
    (er : (PcsCircuit.secretOfBits B).root = s.root) :
    Relation s ⟨(PcsCircuit.secretOfBits B).x, (PcsCircuit.secretOfBits B).siblings,
      (PcsCircuit.secretOfBits B).directions⟩ :=
  ⟨PcsCircuit.bytesOfBits_length _, secretOfBits_siblings_length B, secretOfBits_sibling_length B,
    secretOfBits_directions_lt B, by rw [← ey]; rfl, by rw [← er, secret_root_eq _ (secretOfBits_siblings_length B)]⟩

attribute [local irreducible] Spec.Membership.membershipBuilder Kc3Circuit.membershipBuild membershipT
  Spec.Membership.membership Kc5Deployed.wIdx

/-- **Cells satisfying the deployed instance at the statement's pinned values spell a witness of the statement**,
for `32`-byte `y` and root. -/
theorem relation_of_sat {s : Statement} (hy : s.y.length = 32) (hr : s.root.length = 32) {w : Cell R' → K}
    (h : deployedParams.Sat (stmtOf s) w) : Relation s (witnessOfCells w) := by
  obtain ⟨ey, er⟩ := Kc5Deployed.relation_of_sat_deployed5 hy hr w h
  have hw : witnessOfCells w = ⟨(PcsCircuit.secretOfBits fun k => Kc3Closed.vOf (Kc5Deployed.wIdx w)
      (Kc3Closed.qr.2.inputs.getD k 0)).x, (PcsCircuit.secretOfBits fun k => Kc3Closed.vOf (Kc5Deployed.wIdx w)
      (Kc3Closed.qr.2.inputs.getD k 0)).siblings, (PcsCircuit.secretOfBits fun k => Kc3Closed.vOf
      (Kc5Deployed.wIdx w) (Kc3Closed.qr.2.inputs.getD k 0)).directions⟩ := by
    unfold witnessOfCells
    rw [show logRows = 22 from rfl, inputs_v5c, Kc3Closed.inputs_eq]
    rfl
  rw [hw]
  exact relation_of_secret _ ey er

end Membership.F0

/-- info: 'Membership.F0.idx_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.F0.idx_sigma

/-- info: 'Membership.F0.idx_pinCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.F0.idx_pinCell

/-- info: 'Membership.F0.deployedParams_ℓ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.F0.deployedParams_ℓ

/-- info: 'Membership.F0.p5z_deployed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.F0.p5z_deployed

/-- info: 'Membership.F0.relation_of_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.F0.relation_of_sat

end
