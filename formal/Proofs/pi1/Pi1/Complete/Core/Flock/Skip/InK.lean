-- New here: the skip's coset weights and the eq point's first coordinates lie in `K`.
module

public import Pi1.Complete.Core.Flock.Skip.Defs
public import Pi1.Complete.Core.Flock.Skip.Poly

/-!
# What lies in `K`

The nodes `φ(m)` lie in `K` (`inK_phi`), so do the window denominator (`inK_windowDenominator`), the Lagrange weights
at a node (`inK_lagrange`), and the eq weights of points in `K` (`inK_cubeEq`); an element of `K` is `ofK` of its
`c0` (`ofK_c0`). Hence the prover's tables read in `K` are the values in `E` (`ofK_tableOf`, `ofK_lowOf`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.FlockCore.Skip

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.FlockProver Finset UniSound

/-- **An element of `E` in `K`**: in `ofK`'s image. -/
def InK (x : E) : Prop := x ∈ ofKHom.fieldRange

theorem inK_ofK (k : K) : InK (ofK k) := ⟨k, rfl⟩

theorem ofK_c0 {x : E} (h : InK x) : ofK x.c0 = x := by
  obtain ⟨y, rfl⟩ := h
  rfl

theorem inK_phi (m : Nat) : InK (Spec.Pi1.phi m) := ⟨_, (FlockSound.Uni.phi_eq m).symm⟩

theorem inK_windowDenominator (count : Nat) : InK (Spec.Pi1.windowDenominator count) := by
  unfold Spec.Pi1.windowDenominator InK
  rw [FlockSound.Uni.tx_foldl_mul_range']
  refine Subfield.inv_mem _ (Subfield.mul_mem _ (Subfield.one_mem _) (Subfield.prod_mem _ fun k _ ↦ inK_phi _))

/-- **The prover's weights at a node lie in `K`.** -/
theorem inK_lagrange (m : Nat) {s : Nat} (hs : s < 8) : InK ((lagrange 8 (Spec.Pi1.phi m)).getD s 0) := by
  rw [lagrange_getD 8 _ hs]
  exact Subfield.mul_mem _ (inK_windowDenominator 8)
    (Subfield.prod_mem _ fun j _ ↦ Subfield.add_mem _ (inK_phi m) (inK_phi j))

/-- **The eq weights of points in `K` lie in `K`.** -/
theorem inK_cubeEq (p : List E) (hp : ∀ k, InK (p.getD k 0)) (n x : Nat) : InK (cubeEq p n x) := by
  unfold cubeEq
  refine Subfield.prod_mem _ fun k _ ↦ Subfield.add_mem _ (Subfield.add_mem _ (Subfield.one_mem _) (hp k)) ?_
  split
  · exact Subfield.one_mem _
  · exact Subfield.zero_mem _

/-! ## The tables -/

theorem map_getElem! {α β : Type} [Inhabited α] [Inhabited β] (f : α → β) (xs : Array α) {i : Nat}
    (hi : i < xs.size) : (xs.map f)[i]! = f xs[i]! := by
  rw [getElem!_pos (xs.map f) i (by simpa using hi), Array.getElem_map, getElem!_pos xs i hi]

theorem getElem!_eq_getD' (xs : Array E) (i : Nat) : xs[i]! = xs.getD i 0 := by
  rw [Array.getElem!_eq_getD]; rfl

/-- **A byte's value at a coset node**, read in `K`, is its weights' sum at `φ(8 + i)`. -/
theorem ofK_tableOf {byte i : Nat} (hb : byte < 256) (hi : i < 8) :
    ofK ((tableOf[byte]!)[i]!) =
      ∑ s ∈ range 8, if byte.testBit s then (lagrange 8 (Spec.Pi1.phi (8 + i))).getD s 0 else 0 := by
  rw [tableOf, ofFn_getElem! _ hb, ofFn_getElem! _ hi, byteValue_eq]
  rw [show ofK = ofKHom from rfl, map_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs8 := Finset.mem_range.mp hs
  split
  · rw [lwOf, ofFn_getElem! _ hi, map_getElem! _ _ (by simp [lagrange]; exact hs8)]
    show ofK _ = _
    rw [getElem!_eq_getD', ofK_c0 (inK_lagrange _ hs8)]
  · exact map_zero ofKHom

/-- **The products of two bytes' values** at a coset node. -/
theorem productsOf_get {i ab bb : Nat} (hi : i < 8) (ha : ab < 256) (hb : bb < 256) :
    productsOf[65536 * i + 256 * ab + bb]! = (tableOf[ab]!)[i]! * (tableOf[bb]!)[i]! := by
  rw [productsOf, ofFn_getElem! _ (by omega)]
  simp only
  rw [show (65536 * i + 256 * ab + bb) / 65536 = i by omega,
    show (65536 * i + 256 * ab + bb) % 65536 / 256 = ab by omega,
    show (65536 * i + 256 * ab + bb) % 65536 % 256 = bb by omega]

/-- **The low eq weights**, read in `K`, are the eq weights of the first three coordinates. -/
theorem ofK_lowOf (r : List E) (h3 : (r.take 3).length = 3) (hK : ∀ k, InK ((r.take 3).getD k 0)) {j : Nat}
    (hj : j < 8) : ofK ((lowOf r)[j]!) = cubeEq (r.take 3) 3 j := by
  have hj' : j < (eqTable (r.take 3)).size := by rw [FlockCore.eqTable_size, h3]; exact hj
  rw [lowOf, map_getElem! _ _ hj', getElem!_eq_getD', FlockCore.eqTable_getD _ (by rw [h3]; exact hj), h3]
  exact ofK_c0 (inK_cubeEq _ hK _ _)

/-- **The other eq weights.** -/
theorem restOf_get (r : List E) {w : Nat} (hw : w < 2 ^ (r.drop 3).length) :
    (restOf r)[w]! = cubeEq (r.drop 3) (r.drop 3).length w := by
  rw [restOf, getElem!_eq_getD', FlockCore.eqTable_getD _ hw]

/-- `scaleK` is the product by the element of `K`. -/
theorem scaleK_eq (e : E) (k : K) : scaleK e k = ofK k * e := by
  rw [ofK_def, E.mul_def]
  apply E.ext_c <;> simp [scaleK, mul_comm]

end Pi1.Complete.FlockCore.Skip

end
