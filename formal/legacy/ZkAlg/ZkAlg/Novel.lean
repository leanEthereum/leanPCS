-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-A; `docs/ZK_PLAIN_WHIR.md` §1, §2, Lemma 3 stage 3, (N4)).
import ZkAlg.Separation

/-!
# Lane evaluation in the novel basis, `G_Q`, and the `U ⊗ V` construction of (N4)

A lane of `d` in-lane bits is the polynomial `L(Y) = Σ_x f(x) X_x(Y)` in the novel basis
`X_x = Π_{b ∈ x} Ŵ_b` (`ZK_PLAIN_WHIR.md` §1). At a point `y` only the digits `Ŵ_b(y)` matter:
`novel Wd g = Σ_x g(x) Π_{b ∈ x} Wd_b` (`prodW Wd 1`).

* `novel_append`, `novel_top` (the bit `h` of §2: `X_{x + 2^{d−1}} = Ŵ_{d−1} X_x`, so `L = A + Ŵ_{d−1} B`),
  `novel_tensor` (`X_{j_lo + 2^r j_hi} = X_{j_lo} X_{2^r j_hi}`, so `(U ⊗ V)(Y) = U(Y) · V'(Y)`).
* `laneEval Wh g y = novel (Ŵ(y)) g` with digit functions `Wh b : K → K`; `GQ Wh Q`, the coefficient vectors over `K`
  whose lane vanishes on `Q` (a `K`-submodule); `tensor_mem_GQ`: `U ∈ G_Q` (on the low bits) gives `U ⊗ V ∈ G_Q`.
* `mleK_tensor`, `exists_tensor_values` and `exists_GQ_values` ((N4)'s algebra): given `U ∈ G_Q` with
  `U(z_{k,lo}) ≠ 0` for every `k` and `V ↦ (V(z_{k,hi}))_k` onto `E^κ` (by Lemma 4 (a), (b):
  `mleK_pi_surjective_of_separated`), every `e ∈ E^κ` is `(G(z_k))_k` for some `G ∈ G_Q`.
-/

set_option linter.unusedSectionVars false

namespace ZkAlg

open V5zCore

/-! ## The novel basis at a point -/

section Ring

variable {R : Type*} [CommRing R]

/-- **A lane at a point, in the novel basis**: `Σ_x g(x) Π_{b ∈ x} Wd_b`, `Wd_b = Ŵ_b(y)`. -/
def novel {m : ℕ} (Wd : Fin m → R) (g : (Fin m → Bool) → R) : R := ∑ x, g x * prodW Wd 1 x

theorem novel_add {m : ℕ} (Wd : Fin m → R) (g h : (Fin m → Bool) → R) :
    novel Wd (g + h) = novel Wd g + novel Wd h := by
  simp [novel, add_mul, Finset.sum_add_distrib]

theorem one_append {r s : ℕ} : (1 : Fin (r + s) → R) = Fin.append (1 : Fin r → R) (1 : Fin s → R) := by
  funext b
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) b <;> simp

/-- **The split of a lane**: the last `s` bits outside. -/
theorem novel_append {r s : ℕ} (Wd : Fin r → R) (Wd' : Fin s → R) (G : (Fin (r + s) → Bool) → R) :
    novel (Fin.append Wd Wd') G = ∑ y, prodW Wd' 1 y * novel Wd (fun x ↦ G (Fin.append x y)) := by
  unfold novel
  rw [one_append]
  exact sum_prodW_append G Wd 1 Wd' 1

/-- **The top bit (`h` of §2)**: `L = A + Ŵ_top · B`, `A` the half at bit `0`, `B` at bit `1`. -/
theorem novel_top {r : ℕ} (Wd : Fin r → R) (w : R) (G : (Fin (r + 1) → Bool) → R) :
    novel (Fin.append Wd (fun _ ↦ w)) G =
      novel Wd (fun x ↦ G (Fin.append x (fun _ ↦ false))) +
        w * novel Wd (fun x ↦ G (Fin.append x (fun _ ↦ true))) := by
  rw [novel_append]
  have hcube : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ ↦ false, fun _ ↦ true} := by
    ext y
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases h : y 0
    · left; funext i; rw [Subsingleton.elim i 0, h]
    · right; funext i; rw [Subsingleton.elim i 0, h]
  rw [hcube, Finset.sum_pair (by intro h; simpa using congrFun h 0)]
  simp [prodW]

/-- **A tensor's lane is the product of the lanes**: `(U ⊗ V)(y) = U(y) · V'(y)`. -/
theorem novel_tensor {r s : ℕ} (Wd : Fin r → R) (Wd' : Fin s → R) (U : (Fin r → Bool) → R)
    (V : (Fin s → Bool) → R) : novel (Fin.append Wd Wd') (tensor U V) = novel Wd U * novel Wd' V := by
  unfold novel
  rw [one_append]
  exact sum_prodW_tensor U V Wd 1 Wd' 1

end Ring

/-! ## `G_Q` over `K` -/

variable {K E : Type*} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E] [CubicOver K E]

/-- **A lane of `K`-coefficients at `y ∈ K`**, the digits `Ŵ_b` given as functions `Wh b : K → K`. -/
def laneEval {m : ℕ} (Wh : Fin m → K → K) (g : (Fin m → Bool) → K) (y : K) : K :=
  novel (fun b ↦ Wh b y) g

/-- **`G_Q`**: the coefficient vectors whose lane vanishes at every point of `Q`. -/
def GQ {m : ℕ} (Wh : Fin m → K → K) (Q : Set K) : Submodule K ((Fin m → Bool) → K) where
  carrier := {g | ∀ y ∈ Q, laneEval Wh g y = 0}
  add_mem' {g h} hg hh y hy := by
    rw [laneEval, novel_add, ← laneEval, ← laneEval, hg y hy, hh y hy, add_zero]
  zero_mem' y _ := by simp [laneEval, novel]
  smul_mem' a g hg y hy := by
    have := hg y hy
    simp only [laneEval, novel, Pi.smul_apply, smul_eq_mul] at this ⊢
    calc ∑ x, a * g x * prodW (fun b ↦ Wh b y) 1 x = a * ∑ x, g x * prodW (fun b ↦ Wh b y) 1 x := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
      _ = 0 := by rw [this, mul_zero]

theorem mem_GQ {m : ℕ} {Wh : Fin m → K → K} {Q : Set K} {g : (Fin m → Bool) → K} :
    g ∈ GQ Wh Q ↔ ∀ y ∈ Q, laneEval Wh g y = 0 := Iff.rfl

theorem append_apply_fun {r s : ℕ} {α β : Type*} (u : Fin r → α → β) (v : Fin s → α → β) (y : α) :
    (fun b ↦ Fin.append u v b y) = Fin.append (fun b ↦ u b y) (fun b ↦ v b y) := by
  funext b
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) b <;> simp

/-- **`U ⊗ V ∈ G_Q` when `U ∈ G_Q`** (on the low bits): its lane is `U(Y) V'(Y)`. -/
theorem tensor_mem_GQ {r s : ℕ} {Wlo : Fin r → K → K} {Whi : Fin s → K → K} {Q : Set K}
    {U : (Fin r → Bool) → K} (hU : U ∈ GQ Wlo Q) (V : (Fin s → Bool) → K) :
    tensor U V ∈ GQ (Fin.append Wlo Whi) Q := by
  intro y hy
  simp only [laneEval]
  rw [append_apply_fun, novel_tensor]
  have := hU y hy
  simp only [laneEval] at this
  rw [this, zero_mul]

/-! ## (N4)'s algebra -/

theorem mleK_tensor {r s : ℕ} (U : (Fin r → Bool) → K) (V : (Fin s → Bool) → K) (p : Fin r → E)
    (q : Fin s → E) : mleK (tensor U V) (Fin.append p q) = mleK U p * mleK V q := by
  unfold mleK
  rw [show (fun x ↦ algebraMap K E (tensor U V x)) =
      tensor (fun x ↦ algebraMap K E (U x)) (fun y ↦ algebraMap K E (V y)) from
    tensor_map (algebraMap K E : K →ₙ* E) U V]
  exact mle_tensor _ _ p q

/-- **(N4), the tensor step**: with `U(z_{k,lo}) ≠ 0` and `V ↦ (V(z_{k,hi}))_k` onto, `U ⊗ V` takes any values at
the points `z_k = (z_{k,lo}, z_{k,hi})`. -/
theorem exists_tensor_values {r s : ℕ} {κ : Type*} (U : (Fin r → Bool) → K) (zlo : κ → Fin r → E)
    (zhi : κ → Fin s → E) (hU : ∀ k, mleK U (zlo k) ≠ 0)
    (hV : Function.Surjective (fun V : (Fin s → Bool) → K ↦ fun k ↦ mleK V (zhi k))) (e : κ → E) :
    ∃ V : (Fin s → Bool) → K, ∀ k, mleK (tensor U V) (Fin.append (zlo k) (zhi k)) = e k := by
  obtain ⟨V, hV⟩ := hV (fun k ↦ e k / mleK U (zlo k))
  refine ⟨V, fun k ↦ ?_⟩
  have h := congrFun hV k
  simp only at h
  rw [mleK_tensor, h, mul_div_cancel₀ _ (hU k)]

/-- **(N4)**: `G ↦ (G(z_k))_k` maps `G_Q` onto `E^κ`, given `U ∈ G_Q` (low bits) nonzero at every `z_{k,lo}` and the
high parts' map onto. -/
theorem exists_GQ_values {r s : ℕ} {κ : Type*} {Wlo : Fin r → K → K} (Whi : Fin s → K → K) {Q : Set K}
    {U : (Fin r → Bool) → K} (hUQ : U ∈ GQ Wlo Q) (zlo : κ → Fin r → E) (zhi : κ → Fin s → E)
    (hU : ∀ k, mleK U (zlo k) ≠ 0)
    (hV : Function.Surjective (fun V : (Fin s → Bool) → K ↦ fun k ↦ mleK V (zhi k))) (e : κ → E) :
    ∃ G ∈ GQ (Fin.append Wlo Whi) Q, ∀ k, mleK G (Fin.append (zlo k) (zhi k)) = e k := by
  obtain ⟨V, hV⟩ := exists_tensor_values U zlo zhi hU hV e
  exact ⟨tensor U V, tensor_mem_GQ hUQ V, hV⟩

/-- The same with the high parts' surjectivity from separated conjugates (Lemma 4 (a), (b)). -/
theorem exists_GQ_values_of_separated {r s : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Wlo : Fin r → K → K} (Whi : Fin s → K → K) {Q : Set K} {U : (Fin r → Bool) → K} (hUQ : U ∈ GQ Wlo Q)
    (zlo : κ → Fin r → E) (zhi : κ → Fin s → E) (hU : ∀ k, mleK U (zlo k) ≠ 0)
    (hsep : Separated (fun q : κ × Fin 3 ↦ fun b ↦ (frob K E)^[q.2] (zhi q.1 b))) (e : κ → E) :
    ∃ G ∈ GQ (Fin.append Wlo Whi) Q, ∀ k, mleK G (Fin.append (zlo k) (zhi k)) = e k :=
  exists_GQ_values Whi hUQ zlo zhi hU (mleK_pi_surjective_of_separated zhi hsep) e

end ZkAlg
