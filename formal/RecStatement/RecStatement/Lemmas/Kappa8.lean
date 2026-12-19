-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import RecStatement.Verifier8
import RecPiop.LZero

/-!
# The verifier's `κ(t)` is the setup polynomial's value

`κP` of a `RecPiop.SetupPolys` has degree below `N`, so it is its Lagrange interpolation on `V_m = {ω_i}`. `Z_V` is invariant
under translation by a node (the nodes are closed under `+`), so `Z_V'(ω_i) = Z_V'(0) = 1` on a Cantor basis, the node weights are
`1`, and off the nodes `κP(t) = Z_V(t) Σ_i κ_i/(t + ω_i)`. With `κ_i` the sum of the entries of `kents` at `i`, this is the
verifier's `kappaAt` (`kappaAt_eq`).
-/

set_option linter.unusedSectionVars false

namespace RecPiop

open Finset Polynomial

variable {F : Type} [Field F] [CharP F 2] [DecidableEq F]

namespace Circuit

variable (G : Circuit F) {ω : ℕ → F} {n : ℕ}

theorem nodal_eq_zV : Lagrange.nodal (range G.N) ω = G.zV ω := by
  unfold Lagrange.nodal zV
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [sub_eq_add_neg, CharTwo.neg_eq]

/-- `Z_V` is invariant under translation by a node. -/
theorem zV_comp_node (hP : Points ω n) {i : ℕ} (hi : i < G.N) :
    (G.zV ω).comp (X + C (ω i)) = G.zV ω := by
  have hmem : ∀ a b, a < G.N → b < G.N → a ^^^ b < G.N := fun a b ha hb => by
    unfold Circuit.N at *; exact Nat.xor_lt_two_pow ha hb
  have : (G.zV ω).comp (X + C (ω i)) = ∏ j ∈ range G.N, (X + C (ω (i ^^^ j))) := by
    unfold zV
    rw [Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [add_comp, X_comp, C_comp, hP.xor, C_add]
    ring
  rw [this]
  unfold zV
  refine Finset.prod_nbij (fun j => i ^^^ j) ?_ ?_ ?_ ?_
  · intro j hj; exact Finset.mem_range.mpr (hmem _ _ hi (Finset.mem_range.mp hj))
  · intro a _ b _ h; simpa using h
  · intro b hb
    exact ⟨i ^^^ b, Finset.mem_range.mpr (hmem _ _ hi (Finset.mem_range.mp hb)), by simp⟩
  · intro j _; rfl

theorem derivative_zV_eval_node (hP : Points ω n) {i : ℕ} (hi : i < G.N) :
    (derivative (G.zV ω)).eval (ω i) = (G.zV ω).coeff 1 := by
  have h := congrArg derivative (zV_comp_node G hP hi)
  rw [derivative_comp] at h
  have h2 := congrArg (fun p => p.eval 0) h
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, zero_add, derivative_add, derivative_X, derivative_C, add_zero,
    one_mul] at h2
  rw [h2, ← coeff_zero_eq_eval_zero, coeff_derivative]
  simp

/-- **The weights are one**, given `Z_V`'s coefficient of `x` is `1`. -/
theorem nodalWeight_eq_one (hP : Points ω n) (hZ : (G.zV ω).coeff 1 = 1) {i : ℕ}
    (hi : i < G.N) : Lagrange.nodalWeight (range G.N) ω i = 1 := by
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_range.mpr hi), nodal_eq_zV,
    derivative_zV_eval_node G hP hi, hZ, inv_one]

theorem sum_list_group (g : ℕ → F) (l : List (ℕ × F)) (hl : ∀ x ∈ l, x.1 < G.N) :
    (l.map fun x => g x.1 * x.2).sum
      = ∑ i ∈ range G.N, g i * ((l.filter fun x => x.1 = i).map (·.2)).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx : x.1 < G.N := hl x (by simp)
    have ih' := ih fun y hy => hl y (by simp [hy])
    have key : ∀ i, g i * (((x :: l).filter fun y => y.1 = i).map (·.2)).sum
        = (if x.1 = i then g x.1 * x.2 else 0) + g i * ((l.filter fun y => y.1 = i).map (·.2)).sum := by
      intro i
      by_cases h : x.1 = i
      · subst h; simp; ring
      · simp [h]
    simp_rw [key]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp [hx, ← ih']

/-- **`κP` at `t` off `V_m`** (`κ(t) = Z_V(t) Σ_i κ_i/(t + ω_i)`, the verifier's, with `κ_i` the entries of `kents` at `i`). -/
theorem kappaAt_eq_eval (hP : Points ω n) (hn : G.logN ≤ n) (hZ : (G.zV ω).coeff 1 = 1)
    (S : SetupPolys G ω) (kents : List (ℕ × F)) (hent : ∀ x ∈ kents, x.1 < G.N)
    (hsum : ∀ i < G.N, S.κP.eval (ω i) = ((kents.filter fun x => x.1 = i).map (·.2)).sum)
    (t : F) (ht : (G.zV ω).eval t ≠ 0) :
    (G.zV ω).eval t * (kents.map fun x => x.2 / (t + ω x.1)).sum = S.κP.eval t := by
  have hN : G.N ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hinj : Set.InjOn ω (range G.N : Set ℕ) := fun a ha b hb h => by
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    exact hP.inj a (by omega) b (by omega) h
  have hdeg : S.κP.degree < (range G.N).card := by
    rw [Finset.card_range]
    exact (Polynomial.degree_le_natDegree).trans_lt (by exact_mod_cast S.κ_deg)
  have hI := Lagrange.eq_interpolate hinj hdeg
  have hx : ∀ i ∈ range G.N, t ≠ ω i := by
    intro i hi h
    apply ht
    rw [h]; exact zV_eval (Finset.mem_range.mp hi)
  rw [hI, Lagrange.eval_interpolate_not_at_node _ hx, nodal_eq_zV]
  congr 1
  have hg := sum_list_group G (fun i => (t + ω i)⁻¹) kents hent
  have e1 : (kents.map fun x => x.2 / (t + ω x.1)).sum = (kents.map fun x => (t + ω x.1)⁻¹ * x.2).sum := by
    congr 1; refine List.map_congr_left fun x _ => ?_; rw [div_eq_inv_mul]
  rw [e1, hg]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [nodalWeight_eq_one G hP hZ (Finset.mem_range.mp hi), hsum i (Finset.mem_range.mp hi),
    sub_eq_add_neg, CharTwo.neg_eq, one_mul]

end Circuit

end RecPiop

namespace RecStatement

open Finset Polynomial RecPiop LeanVM.Parameters

/-- **The verifier's `κ(t)` is `κP.eval t`**, on a Cantor basis `B` of `m = G.logN` vectors off the nodes. -/
theorem kappaAt_eq {n : ℕ} {S : CoreSpec E} {G : RecPiop.Circuit E} (B : QuotientSecurity.CantorBasis E n)
    (hn : G.logN ≤ n) (hlog : S.logN = G.logN) (hω : S.ω = Heap.omega B)
    (St : RecPiop.SetupPolys G (Heap.omega B)) (kents : List (ℕ × E)) (hent : ∀ x ∈ kents, x.1 < G.N)
    (hsum : ∀ i < G.N, St.κP.eval (Heap.omega B i) = ((kents.filter fun x => x.1 = i).map (·.2)).sum)
    (t : E) (ht : QuotientSecurity.sq^[G.logN] t ≠ 0) :
    kappaAt S kents t = St.κP.eval t := by
  have hz := Circuit.zV_eval_eq (G := G) B hn t
  unfold kappaAt
  rw [hlog, hω, ← hz]
  exact Circuit.kappaAt_eq_eval G (Points.ofCantor B) hn (Circuit.zV_coeff_one_of_cantor G B hn) St kents hent hsum t
    (by rw [hz]; exact ht)

end RecStatement
