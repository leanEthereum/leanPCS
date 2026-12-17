-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-A; `docs/ZK_PLAIN_WHIR.md` Lemma 4 (b), (N1), (N2)).
import ZkAlg.Lemma4
import ZkAlg.Cube

/-!
# Lemma 4 (b): separation by products over coordinates, and `eq`'s conjugates

* `linearIndependent_cubeEq`: points `P_i` of `F^m` (any field) whose `eq(P_i, ·)` are **separated**
  (`Separated`: for each `i` a product `Π_{b ∈ B_i} (t_b − κ_b)` over distinct coordinates, nonzero at `P_i`, zero at
  every other `P_j`) have `E`-linearly independent `eq(P_i, ·)`: pair a relation with the product, which is its own
  multilinear extension (`mle_prod_sub`).
* `frob_iter_cubeEq`: `φ^t (eq(p, x)) = eq(φ^t p, x)`.
* `mleK`: the extension of a `K`-valued function at an `E`-point; `mleK_pi_surjective` (Lemma 4 (a) for `eq`
  vectors): `V ↦ (V(z_k))_k` maps `K^{2^m}` onto `E^κ` when the `3 |κ|` conjugate points' `eq` vectors are
  independent, e.g. separated.
* `separated_conj_of_two`, `mleK_surjective_of_two` ((N1), (N2)): for a point with two coordinates outside `K`, its
  three conjugates are separated, so `V ↦ V(p)` maps `K^{2^m}` onto `E`.
-/

set_option linter.unusedSectionVars false

namespace ZkAlg

open V5zCore

/-! ## (b) over any field -/

section B

variable {F : Type*} [Field F] {ι : Type*} {m : ℕ}

/-- `Π_{b ∈ B} (t_b − κ_b)` separates `P i` from the other points. -/
def Separates (P : ι → Fin m → F) (i : ι) (B : Finset (Fin m)) (κ : Fin m → F) : Prop :=
  (∏ b ∈ B, (P i b - κ b)) ≠ 0 ∧ ∀ j, j ≠ i → ∏ b ∈ B, (P j b - κ b) = 0

/-- Every point is separated from the others by some product over distinct coordinates. -/
def Separated (P : ι → Fin m → F) : Prop := ∀ i, ∃ B κ, Separates P i B κ

/-- **Lemma 4 (b).** Separated points have linearly independent `eq` vectors. -/
theorem linearIndependent_cubeEq [Fintype ι] {P : ι → Fin m → F} (h : Separated P) :
    LinearIndependent F (fun i ↦ cubeEq (P i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  obtain ⟨B, κ, hne, hzero⟩ := h i
  -- pair the relation with the separating product
  have hpair : ∑ x, (∏ b ∈ B, ((if x b then 1 else 0) - κ b)) * (∑ j, g j • cubeEq (P j)) x = 0 := by
    rw [hg]; simp
  have : ∑ x, (∏ b ∈ B, ((if x b then 1 else 0) - κ b)) * (∑ j, g j • cubeEq (P j)) x =
      ∑ j, g j * ∏ b ∈ B, (P j b - κ b) := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mle_prod_sub B κ (P j), mle, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [this, Finset.sum_eq_single i (fun j _ hj ↦ by rw [hzero j hj, mul_zero]) (by simp)] at hpair
  exact (mul_eq_zero.1 hpair).resolve_right hne

end B

/-! ## Conjugate points over `K ⊂ E` -/

variable {K E : Type*} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E] [CubicOver K E]
variable {m : ℕ}

/-- **`φ^t (eq(p, x)) = eq(φ^t p, x)`.** -/
theorem frob_iter_cubeEq (t : ℕ) (p : Fin m → E) (x : Fin m → Bool) :
    (frob K E)^[t] (cubeEq p x) = cubeEq (fun b ↦ (frob K E)^[t] (p b)) x := by
  unfold cubeEq
  rw [frob_iter_prod]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  split_ifs
  · rfl
  · rw [frob_iter_sub, frob_iter_one]

/-- The multilinear extension of a `K`-valued function at an `E`-point. -/
def mleK (V : (Fin m → Bool) → K) (p : Fin m → E) : E := mle (fun x ↦ algebraMap K E (V x)) p

/-- `φ^t (V(p)) = V(φ^t p)` for `K`-valued `V`. -/
theorem frob_iter_mleK (t : ℕ) (V : (Fin m → Bool) → K) (p : Fin m → E) :
    (frob K E)^[t] (mleK V p) = mleK V (fun b ↦ (frob K E)^[t] (p b)) := by
  unfold mleK mle
  rw [frob_iter_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [frob_iter_mul, frob_iter_algebraMap, frob_iter_cubeEq]

/-- **Lemma 4 (a) for `eq` vectors.** If the `eq` vectors of the conjugates `φ^t(z_k)` are independent, then
`V ↦ (V(z_k))_k` maps `K^{2^m}` onto `E^κ`. -/
theorem mleK_pi_surjective {κ : Type*} [Fintype κ] [DecidableEq κ] (z : κ → Fin m → E)
    (h : LinearIndependent E (fun q : κ × Fin 3 ↦ cubeEq (fun b ↦ (frob K E)^[q.2] (z q.1 b)))) :
    Function.Surjective (fun V : (Fin m → Bool) → K ↦ fun k ↦ mleK V (z k)) := by
  have hs := combo_surjective (K := K) (fun k x ↦ cubeEq (z k) x) (by
    convert h using 2 with q
    funext x
    exact frob_iter_cubeEq _ _ _)
  intro e
  obtain ⟨V, hV⟩ := hs e
  refine ⟨V, ?_⟩
  rw [← hV]
  funext k
  rw [combo_apply]
  rfl

theorem mleK_pi_surjective_of_separated {κ : Type*} [Fintype κ] [DecidableEq κ] (z : κ → Fin m → E)
    (h : Separated (fun q : κ × Fin 3 ↦ fun b ↦ (frob K E)^[q.2] (z q.1 b))) :
    Function.Surjective (fun V : (Fin m → Bool) → K ↦ fun k ↦ mleK V (z k)) :=
  mleK_pi_surjective z (linearIndependent_cubeEq h)

theorem frob_iter_ne_succ {x : E} (hx : x ∉ Set.range (algebraMap K E)) (t : ℕ) :
    (frob K E)^[t] x ≠ (frob K E)^[t + 1] x := by
  intro h
  rw [Function.iterate_succ_apply'] at h
  have := frob_iter_injective (K := K) (E := E) t
  rw [← Function.iterate_succ_apply' (frob K E), Function.iterate_succ_apply] at h
  exact frob_ne_self_of_notMem hx (this h).symm

theorem frob_iter_ne_succ_succ {x : E} (hx : x ∉ Set.range (algebraMap K E)) (t : ℕ) :
    (frob K E)^[t] x ≠ (frob K E)^[t + 2] x := by
  intro h
  rw [show t + 2 = 2 + t by omega, Function.iterate_add_apply] at h
  have h' : (frob K E)^[t] x = (frob K E)^[t] ((frob K E)^[2] x) := by
    rw [h, ← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm]
  exact frob_frob_ne_self_of_notMem hx (frob_iter_injective t h').symm

/-- **(N1), (N2): two coordinates outside `K` separate a point's three conjugates**, by
`(t_{b₁} − φ^{t+1} p_{b₁}) (t_{b₂} − φ^{t+2} p_{b₂})` for the conjugate `t`. -/
theorem separated_conj_of_two {κ : Type*} (p : Fin m → E) {b₁ b₂ : Fin m} (hb : b₁ ≠ b₂)
    (h₁ : p b₁ ∉ Set.range (algebraMap K E)) (h₂ : p b₂ ∉ Set.range (algebraMap K E))
    [Subsingleton κ] :
    Separated (fun q : κ × Fin 3 ↦ fun b ↦ (frob K E)^[q.2] (p b)) := by
  classical
  rintro ⟨k, t⟩
  refine ⟨{b₁, b₂}, fun b ↦ if b = b₁ then (frob K E)^[t + 1] (p b₁) else (frob K E)^[t + 2] (p b₂), ?_, ?_⟩
  · rw [Finset.prod_pair hb]
    simp only [hb.symm, ite_true, ite_false]
    exact mul_ne_zero (sub_ne_zero.2 (frob_iter_ne_succ h₁ t)) (sub_ne_zero.2 (frob_iter_ne_succ_succ h₂ t))
  · rintro ⟨k', s⟩ hne
    have hs : s ≠ t := fun hst ↦ hne (by rw [Subsingleton.elim k' k, hst])
    rw [Finset.prod_pair hb]
    simp only [hb.symm, ite_true, ite_false]
    have hst : (t.val + 1) % 3 = s.val ∨ (t.val + 2) % 3 = s.val := by
      have := s.isLt; have := t.isLt
      have : s.val ≠ t.val := fun h ↦ hs (Fin.ext h)
      omega
    rcases hst with h | h
    · apply mul_eq_zero_of_left
      rw [← h, frob_iter_mod_three, sub_self]
    · apply mul_eq_zero_of_right
      rw [← h, frob_iter_mod_three, sub_self]

/-- **(N1), (N2)**: for a point with two coordinates outside `K`, `V ↦ V(p)` maps `K^{2^m}` onto `E`. -/
theorem mleK_surjective_of_two (p : Fin m → E) {b₁ b₂ : Fin m} (hb : b₁ ≠ b₂)
    (h₁ : p b₁ ∉ Set.range (algebraMap K E)) (h₂ : p b₂ ∉ Set.range (algebraMap K E)) :
    Function.Surjective (fun V : (Fin m → Bool) → K ↦ mleK V p) := by
  have := mleK_pi_surjective_of_separated (κ := Unit) (fun _ ↦ p)
    (separated_conj_of_two p hb h₁ h₂)
  intro e
  obtain ⟨V, hV⟩ := this (fun _ ↦ e)
  exact ⟨V, congrFun hV ()⟩

end ZkAlg
