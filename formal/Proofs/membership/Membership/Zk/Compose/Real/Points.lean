-- New here: the masked layouts' points and data words are the deployed prover's.
module

public import Membership.Zk.Compose.Real.Couple

/-!
# The points and the data words, as the deployed prover has them

Pieces of `UnifCoupling`:

* `toWords_toArray_of_size`: `toWords n A` read back is `A` when `A` has `2^n` words (`W`'s data words,
  `wDataOf`, are the columns' coefficients);
* `wPoint_eq`: at a witness claim's point (`26` coordinates, `1, 0` at coordinates `19, 20`, as `embedPoint` makes
  them), `W`'s layout's point of its data point (`LeanPcs.Zk.point ∘ wPointOf`) is the point the deployed prover
  opens `W` at (`toPoint 26`);
* `verifyWith_claimsAt`: the verifier's claims are `claimsAt`'s (so `witnessPoint_eq`, `copyPoint_eq` give their
  points' shapes);
* `tPoint_eq`: at a copy claim's point (`A ‖ (the limb coordinates, 0) ‖ B`, `20 + 3 + 5` coordinates, as
  `copyPoint_eq` gives it), `T`'s layout's point of its data point (`tPt ∘ tPointOf`) is the deployed prover's
  (`toPoint 28`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Membership.Zk.Compose

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanPcs LeanPcs.Zk.Masked Spec.Membership

/-- **`toWords` read back.** -/
theorem toWords_toArray_of_size {n : Nat} {A : Array K} (h : A.size = 2 ^ n) : (toWords n A).toArray = A := by
  apply Array.ext
  · simp [toWords, h]
  · intro i _ h2
    simp [toWords, Array.getD_eq_getD_getElem?, h2]

/-- **`W`'s point**: at a point of `26` coordinates with `1, 0` at coordinates `19, 20`, the layout's point of the
data point is the point. -/
theorem wPoint_eq {L : List E} (hl : L.length = 26) (h19 : L.getD 19 0 = 1) (h20 : L.getD 20 0 = 0) :
    LeanPcs.Zk.point (wPointOf L) = toPoint 26 L := by
  rw [List.getD_eq_getElem?_getD] at h19 h20
  apply Vector.ext
  intro i hi
  simp only [LeanPcs.Zk.point, toPoint, wPointOf, Vector.getElem_ofFn, Vector.toArray_ofFn, Array.getD_eq_getD_getElem?,
    Array.getElem?_ofFn, List.getD_eq_getElem?_getD]
  have hi' : i < 26 := by simpa [wDataVars, logRows] using hi
  interval_cases i <;> simp_all [wDataVars, logRows]

/-- A list of `n` values padded to `m ≥ n` coordinates (`toPoint`), read back. -/
theorem toList_toPoint {L : List E} {m : Nat} (h : L.length ≤ m) :
    (toPoint m L).toList = L ++ List.replicate (m - L.length) 0 := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [toPoint, Vector.toList_ofFn, List.getElem_ofFn, List.getD_eq_getElem?_getD]
    by_cases hi : i < L.length
    · rw [List.getElem_append_left hi, List.getElem?_eq_getElem hi]
      rfl
    · rw [List.getElem_append_right (by omega), List.getElem_replicate, List.getElem?_eq_none (by omega)]
      rfl

/-- **`T`'s point**: at a point `A ‖ (the limb coordinates, 0) ‖ B` of `20 + 3 + 5` coordinates, the layout's point of
the data point is the point. -/
theorem tPoint_eq {A B : List E} (hA : A.length = 20) (hB : B.length = 5) :
    Membership.Zk.T.tPt (tPointOf (A ++ [limbCoordinates.1.1, limbCoordinates.1.2, 0] ++ B)) =
      toPoint 28 (A ++ [limbCoordinates.1.1, limbCoordinates.1.2, 0] ++ B) := by
  have hk : kernelBits tKernel = 20 := rfl
  have hq : (tPointOf (A ++ [limbCoordinates.1.1, limbCoordinates.1.2, 0] ++ B)).toList = A ++ B ++ [0] := by
    have e1 : (A ++ [limbCoordinates.1.1, limbCoordinates.1.2, 0] ++ B).take 20 = A := by
      rw [List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have e2 : (A ++ [limbCoordinates.1.1, limbCoordinates.1.2, 0] ++ B).drop 23 = B := by
      rw [show 23 = (A ++ [limbCoordinates.1.1, limbCoordinates.1.2, 0]).length by simp [hA], List.drop_left]
    rw [tPointOf, e1, e2, toList_toPoint (by simp [hA, hB, tDataVars, logRows])]
    simp [hA, hB, tDataVars, logRows]
  show (Vector.ofFn fun i ↦ (tEmbedPoint (tPointOf _).toList).getD i.val 0) = _
  rw [hq]
  have ht : tEmbedPoint (A ++ B ++ [0]) = A ++ [limbCoordinates.1.1, limbCoordinates.1.2, 0] ++ B := by
    unfold tEmbedPoint
    rw [hk]
    dsimp only
    rw [show A ++ B ++ [0] = A ++ (B ++ [0]) from List.append_assoc _ _ _, List.take_left' hA,
      List.drop_left' hA, show 25 - 20 = 5 from rfl, List.take_left' hB, List.append_assoc]
  rw [ht]
  rfl

/-- **The reduction's claims are `claimsAt`'s**, at a function for the permutation. -/
theorem reduceWith_claimsAt {p : KeccakState → KeccakState} {index : Commitment} {st : Statement} {stream : List E}
    {red : Reduced} (h : reduceWith (m := Id) p index st stream logRows = some red) :
    ∃ α s t r x c sum nU nV : E, claimsAt logRows st.words α s t r x c sum nU nV = some red.claims := by
  unfold reduceWith at h
  rcases stream with _ | ⟨w0, _ | ⟨w1, _ | ⟨wOod, _ | ⟨t0, _ | ⟨t1, _ | ⟨tOod, _ | ⟨x, _ | ⟨c, _ | ⟨sum, _ |
    ⟨nU, _ | ⟨nV, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  any_goals (simp at h; done)
  dsimp only at h
  split at h
  · exact absurd h (by simp)
  · simp only [bind, pure] at h
    obtain ⟨cl, hcl, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_, _, _, _, _, _, _, _, _, hcl⟩

/-- **The verifier's claims are `claimsAt`'s**, at a function for the permutation. -/
theorem verifyWith_claimsAt {p : KeccakState → KeccakState} {index : Commitment} {st : Statement} {stream : List E}
    {r : Commitments × Claims} (h : (Spec.Membership.verifyWith (m := Id) p index st stream logRows).run = some r) :
    ∃ α s t rr x c sum nU nV : E, claimsAt logRows st.words α s t rr x c sum nU nV = some r.2 := by
  unfold Spec.Membership.verifyWith at h
  split at h
  on_goal 1 => simp at h
  simp only [Id.run_bind] at h
  split at h
  on_goal 2 => simp at h
  split at h
  on_goal 2 => simp at h
  split at h
  on_goal 2 => simp at h
  obtain rfl := Option.some.inj h
  exact reduceWith_claimsAt (by assumption)

/-- info: 'Membership.Zk.Compose.wPoint_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wPoint_eq

/-- info: 'Membership.Zk.Compose.tPoint_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tPoint_eq

/-- info: 'Membership.Zk.Compose.verifyWith_claimsAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verifyWith_claimsAt

end Membership.Zk.Compose

end
