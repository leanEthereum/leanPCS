-- New here: the bad edges of the slots' degenerate point draw, and their count.
module

public import Pi1.Complete.Bad.Y.Walk
public import Pi1.Complete.Bad.Hits.Sets
public import Pi1.Ids.Model

/-!
# The bad edges of the slots' degenerate point draw

The slots' point draw is degenerate (`Glue.Stages.BadY`) when `t` is a root of `Z_bad = (y_0 + X)(y_0 + p_0)`
(`Pi1.Ids.zBad`), `p_0` Flock's point's first coordinate: the lincheck's last challenge, the challenge of the state
the point draw's message starts with. So the edge is bad (**`YEdge shape`**) when its input continues a sponge chain
(its capacity an older output's, or the zero state's), the chain walked back through the older edges (`chainStart`)
starts at `x_0`, `p_0` is `x_0`'s rate's first challenge (**`p0Of`**), `Z_bad` is a nonzero polynomial of degree at most
`2^25`, and the output's first challenge `t` is a root.

**`sparse_yEdge`**: given the input, `p_0` is fixed (`chainStart` is a function), so the bad outputs are at most `2^25`
roots times `2^1408` (`2^1433`); given the output, the inputs are at most `(L + 1) · 2^1088`. With a broken capacity
chain (`CapChain`, `CapOutColl`): **`YCol`**, sparse with `2^1434 + L · 2^1090` (**`sparse_yCol`**).
-/

@[expose] public section

set_option exponentiation.threshold 2048

namespace Pi1.Complete.Bad

open LeanVM LeanVM.Parameters LeanVM.Semantics Common Spec.Pi1 Security.Pi1

/-- **A state's rate's first challenge**: the challenge of its first `32` rate bytes, read as a channel's state. -/
def p0Of (x : KeccakState) : E := challengeAt (Spec.rateBytes x) 0

/-- **A bad edge of the slots' point draw** at a shape: the input continues a sponge chain whose first input is
`x_0`, `Z_bad` at `x_0`'s challenge is nonzero of degree at most `2^25`, and the output's first challenge is its
root. -/
def YEdge (shape : Spec.Pi1.Shape) : EdgeBad := fun E x y ↦
  ((∃ e ∈ E, capOf x = capOf e.2) ∨ capOf x = capZero) ∧
    ∃ x0, chainStart E x = some x0 ∧ Pi1.Ids.zBad shape (p0Of x0) ≠ 0 ∧
      (Pi1.Ids.zBad shape (p0Of x0)).natDegree ≤ 2 ^ 25 ∧
      (Pi1.Ids.zBad shape (p0Of x0)).eval ((chalsOfState 1 y).headD 0) = 0

/-- `chalsOfState 1` is its one challenge. -/
theorem chalsOfState_one (y : KeccakState) : chalsOfState 1 y = [(chalsOfState 1 y).headD 0] := by
  simp [chalsOfState]

open Classical in
/-- **The outputs whose first challenge is a root of a nonzero polynomial of degree at most `2^25`** are at most
`2^1433`. -/
theorem cardLe_root {P : Polynomial E} (hP : P ≠ 0) (hd : P.natDegree ≤ 2 ^ 25) :
    CardLe (fun y ↦ P.eval ((chalsOfState 1 y).headD 0) = 0) (2 ^ 1433) := by
  let S : Finset (List E) := P.roots.toFinset.image fun t ↦ [t]
  have hS : S.card ≤ 2 ^ 25 :=
    Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hd))
  refine CardLe.of_imp ((cardLe_chals (count := 1) (by norm_num) S).mono ?_) fun y hy ↦ ?_
  · calc S.card * 2 ^ (1600 - 192 * 1) ≤ 2 ^ 25 * 2 ^ 1408 := Nat.mul_le_mul_right _ hS
      _ = 2 ^ 1433 := by rw [← pow_add]
  · rw [chalsOfState_one y]
    exact Finset.mem_image.mpr ⟨_, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr hy), rfl⟩

/-- **The bad edges of the slots' point draw are sparse**: `2^1433` outputs of an input, `(L + 1) · 2^1088` inputs of
an output. -/
theorem sparse_yEdge (shape : Spec.Pi1.Shape) :
    SparseLen (YEdge shape) fun L ↦ 2 ^ 1433 + (L + 1) * 2 ^ 1088 := by
  constructor
  · intro E x
    rcases hs : chainStart E x with _ | x0
    · exact cardLe_of_empty (fun y ⟨_, x0, h, _⟩ ↦ by rw [hs] at h; cases h) _
    · by_cases hP : Pi1.Ids.zBad shape (p0Of x0) ≠ 0 ∧ (Pi1.Ids.zBad shape (p0Of x0)).natDegree ≤ 2 ^ 25
      · refine CardLe.of_imp ((cardLe_root hP.1 hP.2).mono (Nat.le_add_right _ _)) fun y ⟨_, x0', h, _, _, hy⟩ ↦ ?_
        rw [hs] at h
        cases h
        exact hy
      · exact cardLe_of_empty (fun y ⟨_, x0', h, h1, h2, _⟩ ↦ by
          rw [hs] at h
          cases h
          exact hP ⟨h1, h2⟩) _
  · intro E y
    exact (CardLe.of_imp (cardLe_capOut E) fun x h ↦ h.1).mono (Nat.le_add_left _ _)

/-- **The slots' point draw's bad edges and the broken capacity chains** of a deployment. -/
def YCol (deployment : Deployment) : EdgeBad := fun E x y ↦
  YEdge deployment.shape E x y ∨ CapChain E x y ∨ CapOutColl E x y

/-- **`YCol` is sparse with `2^1434 + L · 2^1090`.** -/
theorem sparse_yCol (deployment : Deployment) : SparseLen (YCol deployment) fun L ↦ 2 ^ 1434 + L * 2 ^ 1090 :=
  ((sparse_yEdge deployment.shape).or (sparseLen_capChain.or sparseLen_capOutColl)).mono fun L ↦ by
    have h1 : (2 : ℕ) ^ 1090 = 4 * 2 ^ 1088 := by norm_num
    have h2 : (2 : ℕ) ^ 1433 + 3 * 2 ^ 1088 ≤ 2 ^ 1434 := by norm_num
    rw [h1]
    generalize (2 : ℕ) ^ 1088 = c at h2 ⊢
    generalize (2 : ℕ) ^ 1433 = a at h2 ⊢
    generalize (2 : ℕ) ^ 1434 = b at h2 ⊢
    nlinarith [Nat.zero_le (L * c)]

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.sparse_yEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.sparse_yEdge

/-- info: 'Pi1.Complete.Bad.sparse_yCol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.sparse_yCol
