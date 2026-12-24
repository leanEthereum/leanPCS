module

public import Pi2.Complete.Algebra.Limbs

/-!
# The prover's arrays as polynomials

The novel-basis polynomial of an array of coefficients (`novE`, `novK`: membership's `Base.Novel.nov`), its values on `V_m`
and on a coset (`Spec.Membership.values`, `coefficients` interpolate), and the uniqueness of a polynomial of degree
below `2^m` from its values on `V_m` or on a coset of it. `W`'s polynomial (`Pi2.Complete.wPoly`, the multilinear
extension of the witness's `B` coefficients) is the novel-basis polynomial of its novel coefficients (`wPoly_eq`),
and takes the witness's words on `V_m` (`wPoly_eval_omega`).
-/

@[expose] public section

namespace Pi2.Complete.Alg

open Finset Polynomial LeanVM.Parameters Spec Spec.Pi2 Pi2.Piop Pi2.Sound Base.Novel
open Base.Novel (nov_coefficients_E nov_coefficients_K values_getD_nov_E values_getD_nov_K)

/-- **The novel-basis polynomial** of `2^m` coefficients in `E`. -/
noncomputable def novE (m : Nat) (a : Array E) : E[X] := nov 0 m fun j ↦ a.getD j 0

/-- **The novel-basis polynomial** of `2^m` coefficients in `K`, over `E`. -/
noncomputable def novK (m : Nat) (a : Array K) : E[X] := nov 0 m fun j ↦ ofK (a.getD j 0)

/-- A novel-basis polynomial over `E` on `2^m` coefficients has degree below `2^m`. -/
theorem natDegree_novE (m : Nat) (a : Array E) : (novE m a).natDegree < 2 ^ m := natDegree_nov_lt m _

/-- A novel-basis polynomial over `K` on `2^m` coefficients has degree below `2^m`. -/
theorem natDegree_novK (m : Nat) (a : Array K) : (novK m a).natDegree < 2 ^ m := natDegree_nov_lt m _

/-- The point `ω_i` is the image of the `K` point `point i`. -/
theorem omega_eq_ofK (i : Nat) : omega i = ofK (Spec.Membership.point i) := by
  rw [membership_point_eq]; rfl

theorem novK_eval_ofK (m : Nat) (a : Array K) (x : K) :
    (novK m a).eval (ofK x) = ofK ((nov 0 m fun j ↦ a.getD j 0).eval x) := by
  have h := Base.Novel.map_nov m (fun j ↦ a.getD j 0)
  unfold novK
  rw [show (fun j ↦ ofK (a.getD j 0)) = fun j ↦ algebraMap K E (a.getD j 0) from rfl, ← h, eval_map_algebraMap,
    show ofK x = algebraMap K E x from rfl, Polynomial.aeval_algebraMap_apply]
  rfl

/-- **`coefficients` over `E` interpolates on a coset.** -/
theorem novE_coefficients {m : Nat} (hm : m ≤ extBasis) (o : K) (v : Array E) (hv : v.size = 2 ^ m) {p : Nat}
    (hp : p < 2 ^ m) : (novE m (Spec.Membership.coefficients m o v)).eval (ofK (o + Spec.Membership.point p)) =
      v.getD p 0 := nov_coefficients_E hm o v hv hp

/-- **`coefficients` over `K` interpolates on a coset.** -/
theorem novK_coefficients {m : Nat} (hm : m ≤ extBasis) (o : K) (v : Array K) (hv : v.size = 2 ^ m) {p : Nat}
    (hp : p < 2 ^ m) : (novK m (Spec.Membership.coefficients m o v)).eval (ofK (o + Spec.Membership.point p)) =
      ofK (v.getD p 0) := by
  rw [novK_eval_ofK, nov_coefficients_K hm o v hv hp]

/-- **`values` over `E`**: entry `p` is the polynomial at `o + B(p)`. -/
theorem values_novE {m : Nat} (hm : m ≤ extBasis) (o : K) (c : Array E) (hc : c.size = 2 ^ m) {p : Nat}
    (hp : p < 2 ^ m) : (Spec.Membership.values m o c).getD p 0 = (novE m c).eval (ofK (o + Spec.Membership.point p)) :=
  values_getD_nov_E hm o c hc hp

/-- **`values` over `K`**: entry `p` is the polynomial at `o + B(p)`. -/
theorem values_novK {m : Nat} (hm : m ≤ extBasis) (o : K) (c : Array K) (hc : c.size = 2 ^ m) {p : Nat}
    (hp : p < 2 ^ m) :
    ofK ((Spec.Membership.values m o c).getD p 0) = (novK m c).eval (ofK (o + Spec.Membership.point p)) := by
  rw [novK_eval_ofK, values_getD_nov_K hm o c hc hp]

/-- **Two polynomials of degree below `2^m` agreeing on a coset `o + V_m` are equal.** -/
theorem poly_ext_coset {m : Nat} (hm : m ≤ extBasis) (o : K) {p q : E[X]} (hp : p.natDegree < 2 ^ m)
    (hq : q.natDegree < 2 ^ m)
    (h : ∀ i < 2 ^ m, p.eval (ofK (o + Spec.Membership.point i)) = q.eval (ofK (o + Spec.Membership.point i))) :
    p = q := by
  classical
  set s := (range (2 ^ m)).image fun i ↦ ofK (o + Spec.Membership.point i)
  have hinj : ∀ a ∈ range (2 ^ m), ∀ b ∈ range (2 ^ m),
      ofK (o + Spec.Membership.point a) = ofK (o + Spec.Membership.point b) → a = b := by
    intro a ha b hb hab
    have h1 : kE (point a) = kE (point b) := by
      have := ofKHom.injective hab
      rw [← membership_point_eq, ← membership_point_eq]
      exact congrArg ofK (add_left_cancel this)
    have hlt : ∀ x ∈ range (2 ^ m), x < 2 ^ extBasis := fun x hx ↦
      lt_of_lt_of_le (mem_range.mp hx) (Nat.pow_le_pow_right (by norm_num) hm)
    exact omega_injOn cantorOK (hlt a ha) (hlt b hb) h1
  have hcard : s.card = 2 ^ m := by rw [card_image_of_injOn hinj, card_range]
  refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq s ?_ fun x hx ↦ ?_
  · rw [hcard]
    refine lt_of_le_of_lt (degree_sub_le p q) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hp)
    · exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hq)
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact h i (mem_range.mp hi)

/-- **Two polynomials of degree below `2^m` agreeing on `V_m` are equal.** -/
theorem poly_ext_omega {m : Nat} (hm : m ≤ extBasis) {p q : E[X]} (hp : p.natDegree < 2 ^ m)
    (hq : q.natDegree < 2 ^ m) (h : ∀ i < 2 ^ m, p.eval (omega i) = q.eval (omega i)) : p = q :=
  poly_ext_coset hm 0 hp hq fun i hi ↦ by simpa [omega_eq_ofK] using h i hi

/-! ## `W`'s polynomial -/

/-- Padding an array to its own size leaves it unchanged. -/
theorem padTo_eq_self {M : Type} [Zero M] (a : Array M) {n : Nat} (h : a.size = n) : Membership.padTo a n = a := by
  subst h
  refine Array.ext (by simp [Membership.padTo]) fun i h1 h2 ↦ ?_
  simp [Membership.padTo, Array.getD_eq_getD_getElem?]

/-- **The `B` coefficients of values on `V_m` take those values** (`Pi2.Sound.valueAt_setupWords`, for any values). -/
theorem valueAt_bWords {m : Nat} (h36 : m ≤ extBasis) (vals : Array K) (hv : vals.size = 2 ^ m) {i : Nat}
    (hi : i < 2 ^ m) :
    valueAt m (subsetSums m (Spec.Membership.coefficients m 0 vals)).toList i = vals.getD i 0 := by
  set co := Spec.Membership.coefficients m 0 vals with hco
  have hcs : co.size = 2 ^ m := by rw [hco, Base.Ntt.coefficients_size, hv]
  have hB : Base.Ntt.CantorUpTo m := Base.Ntt.cantorUpTo h36
  have hw : ∀ k < 2 ^ m, (subsetSums m co).toList.getD k 0 = ssF m (fun q ↦ co.getD q 0) k := by
    intro k hk
    rw [List.getD_eq_getElem?_getD, Array.getElem?_toList, ← Array.getD_eq_getD_getElem?]
    exact subsetSums_getD co m k (by rw [hcs]; exact hk)
  set d : Nat → K := fun l ↦ point (i >>> l) with hd
  have hval : valueAt m (subsetSums m co).toList i = ∑ j ∈ range (2 ^ m), co.getD j 0 * nBasis m j d := by
    rw [← bSum_subsetSumsF d m]
    unfold valueAt bBasis
    exact sum_congr rfl fun k hk ↦ by rw [hw k (mem_range.mp hk)]
  have hval2 := Base.Ntt.values_getD_K hB h36 0 co hcs hi
  rw [hco, Base.Ntt.values_coefficients_K m 0 vals hv, ← hco] at hval2
  rw [hval, hval2]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]
  congr 1
  unfold Base.Ntt.X nBasis
  refine prod_congr rfl fun l hl ↦ ?_
  rw [zero_add, Base.Ntt.iterate_point hB h36 hi (mem_range.mp hl).le, membership_point_eq]
  simp only [d, Nat.shiftRight_eq_div_pow]

/-- **`W`'s polynomial takes the witness's words on `V_m`.** -/
theorem wPoly_eval_omega {m : Nat} (hm : m ≤ extBasis) (w : Array K) {i : Nat} (hi : i < 2 ^ m) :
    (wPoly m w).eval (omega i) = kE ((Membership.padTo w (2 ^ m)).getD i 0) := by
  have hi' : i < 2 ^ extBasis := lt_of_lt_of_le hi (Nat.pow_le_pow_right (by norm_num) hm)
  unfold wPoly
  rw [eval_mlePoly_omega _ _ hi', valueAt_bWords hm _ (by simp [Membership.padTo]) hi]

/-- **`W`'s polynomial is the novel-basis polynomial of the witness's novel coefficients.** -/
theorem wPoly_eq {m : Nat} (hm : m ≤ extBasis) (w : Array K) :
    wPoly m w = novK m (Spec.Membership.coefficients m 0 (Membership.padTo w (2 ^ m))) := by
  refine poly_ext_omega hm (natDegree_mlePoly_lt _ _) (natDegree_novK _ _) fun i hi ↦ ?_
  rw [wPoly_eval_omega hm w hi, omega_eq_ofK, ← zero_add (Spec.Membership.point i),
    novK_coefficients hm 0 _ (by simp [Membership.padTo]) hi]
  rfl

end Pi2.Complete.Alg

end
